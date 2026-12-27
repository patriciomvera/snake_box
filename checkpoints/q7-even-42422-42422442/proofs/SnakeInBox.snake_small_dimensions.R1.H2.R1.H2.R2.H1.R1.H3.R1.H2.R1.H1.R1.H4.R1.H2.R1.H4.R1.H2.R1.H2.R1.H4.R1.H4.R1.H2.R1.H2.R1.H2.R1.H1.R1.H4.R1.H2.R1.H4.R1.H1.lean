import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s39485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525345) (lf 9002803818478277361676) (lf 57349)) (node (lf 12416508069) (lf 918841538044854318) (lf 9076680890955053170744) (lf 12416508069)) (node (lf 1630403) (lf 105564659515436) (lf 1630403) (lf 1630403)) (node (lf 6510338137) (lf 1130537656955863062) (lf 6510338137) (lf 6510338137))) (node (node (lf 13490004103) (lf 3408175) (lf 8560117990604973473806) (lf 13490004103)) (node (lf 61026049777679) (lf 15033720928) (lf 9003056061838852423768) (lf 61026049777679)) (node (lf 1663051) (lf 9298077846437966217268) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1130534360702631992) (lf 15638257831) (lf 15638257831))) (node (node (lf 14295474329) (lf 3228009) (lf 7305793441184017317910) (lf 14295474329)) (node (lf 9002857885867424759972) (lf 123155503644696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 9372026963314640552008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058031) (lf 6789032397843495747592) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478164998020038606860) (lf 774708756574732316) (lf 7969822193439333613606) (lf 10478164998020038606860)) (node (lf 2056371) (lf 819754091852234782) (lf 2056371) (lf 2056371)) (node (lf 119311441764505) (lf 1130537656016338952) (lf 119311441764505) (lf 119311441764505)) (node (lf 1135041812513849524) (lf 8560117987306438590472) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1335443) (lf 1157564759124345024) (lf 8707754992490189996044) (lf 1335443)) (node (lf 15637881009) (lf 12214362166) (lf 9003074058645175894072) (lf 15637881009)) (node (lf 1630279) (lf 131952938975276) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1062939682415673380) (lf 1925349) (lf 1925349))) (node (node (lf 5167620109) (lf 3350935) (lf 9002902898769591320590) (lf 5167620109)) (node (lf 1450033) (lf 1144052852273938499) (lf 9076897092324469669996) (lf 1450033)) (node (lf 13758980237) (lf 109963377180726) (lf 13758980237) (lf 13758980237)) (node (lf 15638257865) (lf 1130538759554515012) (lf 15638257865) (lf 15638257865))) (node (node (lf 47830433718291) (lf 3457393) (lf 9445705825730765193238) (lf 47830433718291)) (node (lf 135802505322663) (lf 7527046286976412385308) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443416773) (lf 123159530176596) (lf 16443416773) (lf 16443416773)) (node (lf 62129856913457) (lf 8781289765007005958152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 794655) (lf 1080953531236483100) (lf 9445705834526858215462) (lf 794655)) (node (lf 16980123837) (lf 1080969471201902622) (lf 16980123837) (lf 16980123837)) (node (lf 680011) (lf 891797947766325260) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 8781541966586139164680) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 6124994650483552600078) (lf 13221601413)) (node (lf 15771984011) (lf 1080973874818842696) (lf 9445705851019532632132) (lf 15771984011)) (node (lf 48933166964805) (lf 8855301942174068244526) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 1130533259983028262) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497675) (lf 3375437) (lf 9076861011850404134926) (lf 2080497675)) (node (lf 16174686383) (lf 6420241640352802766872) (lf 16174686383) (lf 16174686383)) (node (lf 1958087) (lf 7822320312737077985344) (lf 1958087) (lf 1958087)) (node (lf 68727060930605) (lf 1130531064315183192) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963853893275631750) (lf 3506557) (lf 8707655926492527198244) (lf 963853893275631750)) (node (lf 1405158271937331224) (lf 8265006121918684200988) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 122610110881943) (lf 9372081019704308629600) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419347177) (lf 9445408580458776805384) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1400995) (lf 109955995164702) (lf 8781532981377116962864) (lf 1400995)) (node (lf 8523341871) (lf 1080981565829988382) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956932425629850) (lf 1130493675953225742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889558077) (lf 9003074032256896827400) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 8560036925811680657422) (lf 10134560903)) (node (lf 97318390243469) (lf 963886881576763476) (lf 9076770970644182138950) (lf 97318390243469)) (node (lf 15638012103) (lf 9371954891426951331886) (lf 15638012103) (lf 15638012103)) (node (lf 16443547813) (lf 1062946279485440048) (lf 16443547813) (lf 16443547813))) (node (node (lf 401417) (lf 3277145) (lf 6789194535126662774806) (lf 401417)) (node (lf 1482805) (lf 7379517368183718068248) (lf 1482805) (lf 1482805)) (node (lf 15101173961) (lf 123158187999296) (lf 15101173961) (lf 15101173961)) (node (lf 9298240007368016167116) (lf 1130534364192292972) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893321) (lf 774708756306296856) (lf 9076689887159191650340) (lf 10268893321)) (node (lf 1007677) (lf 819749693805658142) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 1130500272620437512) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880243) (lf 8707610875103090622472) (lf 16577880243) (lf 16577880243))) (node (node (lf 10846928735012479320070) (lf 783720897659125804) (lf 9445705840024416354352) (lf 10846928735012479320070)) (node (lf 141300197744817) (lf 7527055302971760164908) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832803997) (lf 1130537656418992142) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634616894) (lf 7305586270103599759372) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1106053) (lf 116061638510497148122693696) (lf 7969822179145682452492) (lf 1106053)) (node (lf 11879637129) (lf 13087653934) (lf 8707755016679445807160) (lf 11879637129)) (node (lf 46734412161093) (lf 109962706092076) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821471) (lf 1130494776941264932) (lf 17248821471) (lf 17248821471))) (node (node (lf 13490135177) (lf 3211569) (lf 9445561706144642564110) (lf 13490135177)) (node (lf 91277957943850287122169870) (lf 16107462768) (lf 9003074076237361938520) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 9298167918430513791028) (lf 1663115) (lf 1663115)) (node (lf 16577781959) (lf 1153059505665212472) (lf 16577781959) (lf 16577781959))) (node (node (lf 12147990661) (lf 3178861) (lf 9076680872263355498518) (lf 12147990661)) (node (lf 65424767508503) (lf 138548666662936) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 116561923440716) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485231) (lf 8781280757807751200776) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080563215) (lf 878297595318222876) (lf 7969876236634862157862) (lf 2080563215)) (node (lf 9224227824150015983770) (lf 12080021534) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622493385) (lf 1153059502443986952) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023543) (lf 9445561702846107680776) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 1157563658807279808) (lf 8781623033578455236620) (lf 872488965)) (node (lf 1044936280432230564) (lf 954870336271843392) (lf 7969885260326791331908) (lf 1044936280432230564)) (node (lf 12027736542807803314182) (lf 139649520484396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925351) (lf 1130537657895387172) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 3178821) (lf 8707836058382994440206) (lf 112710479093899)) (node (lf 4362477615) (lf 8855139800492854706200) (lf 4362477615) (lf 4362477615)) (node (lf 15906480325) (lf 8265096208204882935862) (lf 15906480325) (lf 15906480325)) (node (lf 1080992019110461640) (lf 972886381565771846) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 47830836371475) (lf 3162487) (lf 9076861016248450646038) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 7527055294175667142684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 9298239993616737894484) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084186161) (lf 6051207670890045292552) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 532509) (lf 13087506460) (lf 9445804913718660546598) (lf 532509)) (node (lf 12684992669) (lf 963880277192015902) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 8560262102494514708488) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1105927) (lf 3408145) (lf 7305586271203111387150) (lf 1105927)) (node (lf 59926672416805) (lf 1135017070347386952) (lf 9445777908613570691140) (lf 59926672416805)) (node (lf 48933166964745) (lf 109962840309806) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 1130538757541249062) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222795) (lf 3490125) (lf 9076897040647423164430) (lf 11745222795)) (node (lf 132504104607917) (lf 8264916047727113371672) (lf 132504104607917) (lf 132504104607917)) (node (lf 1958031) (lf 8265060184905422045248) (lf 1958031) (lf 1958031)) (node (lf 110016382146554406048989228) (lf 1130537661385048152) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870385950048390) (lf 3408255) (lf 9445525689442251440164) (lf 963870385950048390)) (node (lf 101717107974297) (lf 9298059818845317169180) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 139654889193596) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177905) (lf 7231862342004387381256) (lf 16175177905) (lf 16175177905))) (node (node (lf 10773348923200854310916) (lf 123156241842206) (lf 7969885249331675054128) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 1080987063388209182) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 1130500273023090702) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719085) (lf 9076870015751124008968) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 7231916388498450808846) (lf 11208351879)) (node (lf 130304812884133) (lf 14228676692) (lf 9003056051943247773766) (lf 130304812884133)) (node (lf 128106595147913) (lf 9372080992216517935150) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 1130537658700693552) (lf 7449944167) (lf 7449944167))) (node (node (lf 1466515) (lf 3473755) (lf 8560081966206000955414) (lf 1466515)) (node (lf 11363716799950966136882) (lf 100065759117336) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 131956429390024) (lf 9298239982621621616704) (lf 131956429390024) (lf 131956429390024)) (node (lf 9298226494919463764140) (lf 1130538762238869612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119307280507017) (lf 900827138058944536) (lf 9076770951952484466724) (lf 119307280507017)) (node (lf 94905178124558540946620442) (lf 11543085086) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106505241) (lf 1130511267736879112) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329415253) (lf 7231916385199915925512) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88859811120685952352403462) (lf 918828892922937388) (lf 9003074054247129382960) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 7379508371979579588652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338135) (lf 1130493676490096662) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887647) (lf 6789140486433576091660) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1597573) (lf 141304358904033) (lf 7969876222341210996748) (lf 1597573)) (node (lf 15637733513) (lf 13087703092) (lf 8560262128882793775160) (lf 15637733513)) (node (lf 97926681115941660810297348) (lf 9371864818334892130348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821465) (lf 1130504672546062372) (lf 17248821465) (lf 17248821465))) (node (node (lf 11476770955) (lf 3424567) (lf 8707745986390446866446) (lf 11476770955)) (node (lf 105015105872015) (lf 1135039060579942512) (lf 9445804941206451241048) (lf 105015105872015)) (node (lf 59928551661581) (lf 138550545711156) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 1130522266879852612) (lf 1908841) (lf 1908841))) (node (node (lf 810733705035399300) (lf 3162479) (lf 8707754997987748134934) (lf 810733705035399300)) (node (lf 93696104730988573316399126) (lf 864776894657314844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416787) (lf 123158993305676) (lf 16443416787) (lf 16443416787)) (node (lf 16040911023) (lf 6051171642093026263048) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080612377) (lf 900827138327379996) (lf 9445615762534310641702) (lf 2080612377)) (node (lf 4094074925) (lf 1080963973643681822) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 747682759690207244) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 69826975031351) (lf 8707745983091911983112) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 8707908114877520871436) (lf 4630618117)) (node (lf 1044936280432214152) (lf 12886237248) (lf 9002902928456405270596) (lf 1044936280432214152)) (node (lf 127008023060679) (lf 7084369475098456277038) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1130500274633703462) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3342661) (lf 9445705821332718682126) (lf 112711552835717)) (node (lf 62126769446957) (lf 864774695634059288) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480269) (lf 9371909859828724056118) (lf 15906480269) (lf 15906480269)) (node (lf 15906726091) (lf 1062958374113345606) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546404981246148614) (lf 3449251) (lf 6494001601647080685604) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 7527082315773431414812) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 123159664394326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577380161132323209264) (lf 7231799291609604079624) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 794649) (lf 1144000075715338268) (lf 8707691961886615994416) (lf 794649)) (node (lf 4362592311) (lf 1008918473160097822) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 1071941932861472780) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 9076770936559321677832) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 6789140487533087719438) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 1080976071694614604) (lf 9003083072441500418116) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 112161863598126) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 882802294390292528) (lf 15906709733) (lf 15906709733))) (node (node (lf 122893) (lf 3424597) (lf 7305649325995941199894) (lf 122893)) (node (lf 3691421747) (lf 6641611576436974796824) (lf 3691421747) (lf 3691421747)) (node (lf 16040648847) (lf 8265096213702441074752) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639725) (lf 1062977065811017832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5972893719) (lf 3539327) (lf 8707691955289546227748) (lf 5972893719)) (node (lf 12953526453) (lf 116558702215196) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 1130481580922486792) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248952497) (lf 8781388844198808289288) (lf 17248952497) (lf 17248952497))) (node (node (lf 11611185285) (lf 131954482479134) (lf 9002902917461288992816) (lf 11611185285)) (node (lf 1144019871287656622) (lf 16107044894) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6241755165) (lf 1130512367651176462) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 6124958620587021942796) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 8707655914397899292686) (lf 13356032135)) (node (lf 8707655931444491223180) (lf 1080981565829988419) (lf 9076861042636729712710) (lf 8707655931444491223180)) (node (lf 128107668906181) (lf 8855256909476329340980) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 882806692436803640) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161436819) (lf 3408225) (lf 9445525681745670045718) (lf 14161436819)) (node (lf 16443154611) (lf 109961363914776) (lf 16443154611) (lf 16443154611)) (node (lf 16309199059) (lf 7896125307828606435400) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 1153059509289091182) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14564139161) (lf 1008913529116033048) (lf 6789194543922755797030) (lf 14564139161)) (node (lf 1548443) (lf 918829986595848222) (lf 1548443) (lf 1548443)) (node (lf 53332287234073) (lf 1130522262853320712) (lf 53332287234073) (lf 53332287234073)) (node (lf 13724904574675183108148) (lf 8707655911099364409352) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282290311) (lf 1080958479508570156) (lf 9076897059339120836656) (lf 12282290311)) (node (lf 1153027620231119024) (lf 98967589650476) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8523603999) (lf 1130504671606538262) (lf 8523603999) (lf 8523603999)) (node (lf 9408965512754617893054) (lf 7231871351402665394188) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597575) (lf 141304224686273) (lf 9002893890470824935436) (lf 1597575)) (node (lf 12416491657) (lf 963877534855512118) (lf 9076770962947600744504) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 117659287601196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827427) (lf 1130512369127571492) (lf 827427) (lf 827427))) (node (node (lf 1155085) (lf 3359035) (lf 9445615749340171108366) (lf 1155085)) (node (lf 8781442908838841073806) (lf 16913031292) (lf 9076861061328427384936) (lf 8781442908838841073806)) (node (lf 12249124504285601153036) (lf 9371810780636921724982) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1621353597059760200) (lf 1130533261996294212) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 954862087519223940) (lf 3309935) (lf 8560262110191096102934) (lf 954862087519223940)) (node (lf 135802102669479) (lf 1080949679992324124) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368581) (lf 138552156323916) (lf 14564368581) (lf 14564368581)) (node (lf 62129856946281) (lf 7231763262812585050120) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 253977) (lf 954870333855924252) (lf 8707836071577133973542) (lf 253977)) (node (lf 8389107741) (lf 900825483422728222) (lf 8389107741) (lf 8389107741)) (node (lf 761883) (lf 828747552983023628) (lf 761883) (lf 761883)) (node (lf 140204310421687) (lf 9445615746041636225032) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 9003074034455920082956) (lf 11074084997)) (node (lf 11611234443) (lf 918844288233209928) (lf 8707836088069808390212) (lf 11611234443)) (node (lf 15503777927) (lf 8855256906177794457646) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 1130512369261789222) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 3293511) (lf 9076842997451894620174) (lf 918828891447050372)) (node (lf 11879702701) (lf 1080947480969068568) (lf 11879702701) (lf 11879702701)) (node (lf 1663175) (lf 131953610063926) (lf 1663175) (lf 1663175)) (node (lf 1941613) (lf 1130538759688732742) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879239) (lf 3391869) (lf 7231916400593078714404) (lf 118207768879239)) (node (lf 35737953542169) (lf 8264961085922410414108) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441748167) (lf 131956428636256) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194345) (lf 8707538817509052563464) (lf 16175194345) (lf 16175194345))) (node (node (lf 319523) (lf 100060054863902) (lf 7305793455477668479024) (lf 319523)) (node (lf 4228309039) (lf 1080980466318344222) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 1130538755796418572) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 9003056017858387312648) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 6494001589552452780046) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 1135019267223158860) (lf 8560262136579375169606) (lf 90673421238059478307602444)) (node (lf 119310502125765) (lf 117659421818926) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 972874286937866288) (lf 16443613413) (lf 16443613413))) (node (node (lf 401423) (lf 3424599) (lf 7305658333195195957270) (lf 401423)) (node (lf 12282388627) (lf 8855220865286147522584) (lf 12282388627) (lf 12282388627)) (node (lf 1974477) (lf 9371900858127027437632) (lf 1974477) (lf 1974477)) (node (lf 139104127590605) (lf 1130538761970434152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825410057) (lf 702645109250031640) (lf 8707745998485074772004) (lf 3825410057)) (node (lf 864792845495992472) (lf 9298239962830412316700) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076770979996205891734) (lf 1130493675550572552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896691) (lf 6789149491433807593480) (lf 16577896691) (lf 16577896691))) (node (node (lf 15369281669) (lf 138546787147806) (lf 8707836077074692112432) (lf 15369281669)) (node (lf 8657575993) (lf 17046683678) (lf 8657575993) (lf 8657575993)) (node (lf 16980386013) (lf 1130533258372415502) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 8559928838321111941132) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4899151881) (lf 3440941) (lf 9445525677347623534606) (lf 4899151881)) (node (lf 1433647) (lf 1135024762163740739) (lf 9076897071433748742214) (lf 1433647)) (node (lf 14564270217) (lf 7896107282434980642868) (lf 14564270217) (lf 14564270217)) (node (lf 6912794663) (lf 1130522266074546232) (lf 6912794663) (lf 6912794663))) (node (node (lf 12147990675) (lf 3195235) (lf 8560117995003019984918) (lf 12147990675)) (node (lf 16443187381) (lf 116558433779736) (lf 16443187381) (lf 16443187381)) (node (lf 16309182611) (lf 8855401035659521736776) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 1153059509825962102) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 253979) (lf 1134990677303123992) (lf 8707655927592038826022) (lf 253979)) (node (lf 1564827) (lf 1080959575597105182) (lf 1564827) (lf 1564827)) (node (lf 12691792317210438467608) (lf 1130533257969762312) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139104664461525) (lf 9445525674049088651272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127005875364007) (lf 1135014320024813612) (lf 8560172056890246201400) (lf 127005875364007)) (node (lf 581699) (lf 100067101294636) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 1130531059885998102) (lf 1827031) (lf 1827031)) (node (lf 70927023841345) (lf 7305703363693911605260) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 155653) (lf 70926889525313) (lf 9076590794773249785868) (lf 155653)) (node (lf 11208532105) (lf 1008901984982138926) (lf 9445615772429915291704) (lf 11208532105)) (node (lf 1663171) (lf 9298023798844391161900) (lf 1663171) (lf 1663171)) (node (lf 8657838169) (lf 1130538756467507222) (lf 8657838169) (lf 8657838169))) (node (node (lf 10268778629) (lf 3457327) (lf 8707691943194918322190) (lf 10268778629)) (node (lf 91276186993368266130636814) (lf 15033172035) (lf 9076843038133824847960) (lf 91276186993368266130636814)) (node (lf 1679563) (lf 8265096207105371308084) (lf 1679563) (lf 1679563)) (node (lf 16577847527) (lf 1130537659237564472) (lf 16577847527) (lf 16577847527))) (node (node (lf 12147957893) (lf 3260777) (lf 7969876227838769135638) (lf 12147957893)) (node (lf 1499191) (lf 9298167903037351002136) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731908) (lf 138551887888456) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114734831) (lf 7231754255613330292744) (lf 17114734831) (lf 17114734831))) (node (node (lf 12684861581) (lf 774704902311346204) (lf 8707691956389057855526) (lf 12684861581)) (node (lf 1400987) (lf 864790088797028382) (lf 1400987) (lf 1400987)) (node (lf 123709622509769) (lf 1107970729612066824) (lf 123709622509769) (lf 123709622509769)) (node (lf 1103514964915290292) (lf 8707691939896383438856) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597587) (lf 1157564759124213952) (lf 9076689873965052117004) (lf 1597587)) (node (lf 15637815433) (lf 13087719478) (lf 9076861034940148318264) (lf 15637815433)) (node (lf 56630687899719) (lf 9298239971626505338924) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990885) (lf 1130533259848810532) (lf 1990885) (lf 1990885))) (node (node (lf 5167751181) (lf 3408193) (lf 9076689875064563744782) (lf 5167751181)) (node (lf 35737416622125) (lf 702645106767003672) (lf 9445831973799331790956) (lf 35737416622125)) (node (lf 130305886871749) (lf 9298059833138968330294) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 1153029267149291588) (lf 16175145189) (lf 16175145189))) (node (node (lf 30238650343447) (lf 3482023) (lf 8781695096670051434518) (lf 30238650343447)) (node (lf 135801968320663) (lf 8264916049926136627228) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406084) (lf 9298167936022699835476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084202545) (lf 9002650693891923230728) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6510092319) (lf 1080949679992627228) (lf 9003074048749571244070) (lf 6510092319)) (node (lf 12685058221) (lf 12885426206) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 1130512367516958732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 9002902895471056437256) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1351813) (lf 3326217) (lf 6493929531958414721038) (lf 1351813)) (node (lf 8633859947400709554314) (lf 13423108168) (lf 8707908145663846449220) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 105564793733166) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1071947981182058534) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080497671) (lf 3391821) (lf 9445795893325266255886) (lf 2080497671)) (node (lf 132504104607919) (lf 6641602569237720039448) (lf 132504104607919) (lf 132504104607919)) (node (lf 1630351) (lf 109964048269376) (lf 1630351) (lf 1630351)) (node (lf 62129722466349) (lf 1062968269717995608) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386017198226) (lf 3539325) (lf 8781442902787499622436) (lf 963870386017198226)) (node (lf 1405158271937314840) (lf 105563585773596) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804250415303) (lf 138554572243056) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177961) (lf 6125057697579801018376) (lf 16175177961) (lf 16175177961))) (node (node (lf 1466531) (lf 112155286855710) (lf 9002893910262034235440) (lf 1466531)) (node (lf 8523341855) (lf 14362001438) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 747682759824424974) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658288700) (lf 9076861008551869251592) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 9076545759876487626766) (lf 11208302727)) (node (lf 130304007577765) (lf 1008922877850550356) (lf 9445705852119044259910) (lf 130304007577765)) (node (lf 13490512009) (lf 131953073193006) (lf 13490512009) (lf 13490512009)) (node (lf 15369543845) (lf 1130533260654116912) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225005487863463944) (lf 3359067) (lf 7231916392896497319958) (lf 1225005487863463944)) (node (lf 31339638579237) (lf 7822239225953552613400) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174915785) (lf 9298167925027583557696) (lf 16174915785) (lf 16174915785)) (node (lf 9298240007368016167084) (lf 1099008061853302892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12416393367) (lf 819744752580083736) (lf 8560262117887677497380) (lf 12416393367)) (node (lf 516147) (lf 918828887084204062) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 828747552714588168) (lf 48934106603593) (lf 48934106603593)) (node (lf 16309182643) (lf 9002758780282980319240) (lf 16309182643) (lf 16309182643))) (node (node (lf 10847144912193109418018) (lf 878297596391964716) (lf 8707908134668730171440) (lf 10847144912193109418018)) (node (lf 141300197728441) (lf 8264925065921484406828) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980353229) (lf 1130538755930636302) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186097745982) (lf 7969669056758351577100) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138821) (lf 141304359002353) (lf 8707691942095406694412) (lf 1138821)) (node (lf 15637815463) (lf 1080962874132160564) (lf 9002902921859335503928) (lf 15637815463)) (node (lf 42336097181701) (lf 7822338316140471222316) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305049) (lf 792723704772952100) (lf 15101305049) (lf 15101305049))) (node (node (lf 900803497552822404) (lf 3244337) (lf 7305793436785970806798) (lf 900803497552822404)) (node (lf 91277957943850287122137102) (lf 16107044931) (lf 9076861052532334362712) (lf 91277957943850287122137102)) (node (lf 15772246155) (lf 9371954894725486215220) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 891820488761327684) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295474309) (lf 3195245) (lf 9445615753738217619478) (lf 14295474309)) (node (lf 65424633258023) (lf 139648178307096) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368595) (lf 9298113888429124780108) (lf 14564368595) (lf 14564368595)) (node (lf 16040943791) (lf 9002641686692668473352) (lf 16040943791) (lf 16040943791))) (node (node (lf 6375596055) (lf 878307490923020316) (lf 8707745999584586399782) (lf 6375596055)) (node (lf 4362575925) (lf 1144013269854748702) (lf 4362575925) (lf 4362575925)) (node (lf 123709622493337) (lf 698136016963354636) (lf 123709622493337) (lf 123709622493337)) (node (lf 69826975260759) (lf 7305793433487435923464) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 9002983962463372509196) (lf 2483101701)) (node (lf 1044931881714614408) (lf 1008911880586788928) (lf 8560181070686570725444) (lf 1044931881714614408)) (node (lf 98531217821732469624815622) (lf 9372080991117006307372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1130538757407031332) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 3195205) (lf 8781623034677966864398) (lf 112711552835723)) (node (lf 62126769446959) (lf 85772107743256) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758931085) (lf 8265105215404137693238) (lf 13758931085) (lf 13758931085)) (node (lf 1925227) (lf 1130522267014070342) (lf 1925227) (lf 1925227))) (node (node (lf 47830836371463) (lf 3252619) (lf 9445804904922567524374) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 8264925057125391384604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254295) (lf 138552693194836) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084153393) (lf 6124994647185017716744) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 794653) (lf 1134992876326379548) (lf 7231952435987167510576) (lf 794653)) (node (lf 16980091053) (lf 13422362654) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 1130531059214909452) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 8707836055084459556872) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 7969669057857863204878) (lf 1006706695)) (node (lf 59926672416781) (lf 1144024264971190339) (lf 9003074065242245660740) (lf 59926672416781)) (node (lf 57729259986953) (lf 9298059828740921819182) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 1153059504457252902) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222791) (lf 3539277) (lf 9445831922122285285390) (lf 11745222791)) (node (lf 16174817457) (lf 8855211858086892765208) (lf 16174817457) (lf 16174817457)) (node (lf 13624729743) (lf 112163071557696) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091627) (lf 1130538760896692312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1253401) (lf 3441023) (lf 7231952429390097743908) (lf 1253401)) (node (lf 12953526455) (lf 8855355975473992138780) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 698134917183275016) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248952553) (lf 7305649318299359805448) (lf 17248952553) (lf 17248952553))) (node (node (lf 10773348927598900822020) (lf 123158389325854) (lf 8560181059691454447664) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 15033171998) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 1130504671069667342) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719037) (lf 9445804897225986129928) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 7305703364793423233038) (lf 13355835527)) (node (lf 130303739076749) (lf 1135023662652096579) (lf 9076843028238220197958) (lf 130303739076749)) (node (lf 14564270277) (lf 7379517383576880857140) (lf 14564270277) (lf 14564270277)) (node (lf 7986815079) (lf 1107982275759226928) (lf 7986815079) (lf 7986815079))) (node (node (lf 1728659) (lf 3490139) (lf 8781442895090918227990) (lf 1728659)) (node (lf 101716973740197) (lf 8855301930079440338968) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9372026958916594040896) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 1153059509154873452) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 119309428007063) (lf 918817891968114712) (lf 9445705833427346587684) (lf 119309428007063)) (node (lf 1564861) (lf 1135001672419213342) (lf 1564861) (lf 1564861)) (node (lf 53332287332425) (lf 891797947497889800) (lf 53332287332425) (lf 53332287332425)) (node (lf 64329148440629) (lf 7305703361494888349704) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12282355879) (lf 918841537910636588) (lf 9076861030542101807152) (lf 12282355879)) (node (lf 9445602264933595545776) (lf 7527082324569524437036) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523620447) (lf 1130494776001740822) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106334) (lf 7305649320498383061004) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138823) (lf 141304358904001) (lf 8560172032700990390284) (lf 1138823)) (node (lf 12416589989) (lf 864791194952532022) (lf 8707836081472738623544) (lf 12416589989)) (node (lf 97926681115943859833552900) (lf 8265096202707324796972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942040) (lf 882795697320525860) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624254603) (lf 3178809) (lf 8781532962685419290638) (lf 13624254603)) (node (lf 131403384938639) (lf 1144046255204073539) (lf 9076897081329353392216) (lf 131403384938639)) (node (lf 12249124504285601153092) (lf 139650057355316) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13282160193960349040712) (lf 1044942876092203076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954848893111255172) (lf 3211631) (lf 9002902903167637831702) (lf 954848893111255172)) (node (lf 135802102669491) (lf 918820090991067164) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510599237829) (lf 9298167931624653324364) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718383) (lf 6124958618387998687240) (lf 17114718383) (lf 17114718383))) (node (node (lf 253981) (lf 918820090991370268) (lf 7969885243834116915238) (lf 253981)) (node (lf 4094074909) (lf 12214255646) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627771322520) (lf 1130494775330652172) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 13798732086116386390070) (lf 8781532959386884407304) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 8781695091172493295628) (lf 4630814725)) (node (lf 3154485291) (lf 12885450816) (lf 9076689904751377694788) (lf 3154485291)) (node (lf 118210990497927) (lf 7379517380278345973806) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 1130504672680280102) (lf 1925315) (lf 1925315))) (node (node (lf 112711552966797) (lf 3162439) (lf 8707908115977032499214) (lf 112711552966797)) (node (lf 7583703085) (lf 918817891967811608) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 123157516910646) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834835) (lf 3187075) (lf 7231871364596804927524) (lf 100615582834835)) (node (lf 35737953558581) (lf 8264952078723155656732) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 131955757547606) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13577380161132188991536) (lf 7305586267904576503816) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 6510092313) (lf 94568939094046) (lf 9002839867066505691184) (lf 6510092313)) (node (lf 4362592303) (lf 1080976068271767582) (lf 4362592303) (lf 4362592303)) (node (lf 2056415) (lf 1130534357749841932) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 9445705818034183798792) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 7231862345302922264590) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 1080976073842098252) (lf 9076870048736472842308) (lf 90673421184014633310388236)) (node (lf 57730333745161) (lf 8855392014166615818286) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 1130511270421233712) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288457229) (lf 3473749) (lf 7969732112650693017622) (lf 3288457229)) (node (lf 12282405043) (lf 6715398552731947221016) (lf 12282405043) (lf 12282405043)) (node (lf 1071978770662473870) (lf 8855392024062220468288) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057823917) (lf 1130533264412213352) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759301641) (lf 3178881) (lf 9445561718239270469668) (lf 31337759301641)) (node (lf 106115288703129) (lf 117658213859356) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571270) (lf 698140414741495816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445818464107210014896) (lf 9002749773083725561864) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15369347237) (lf 1335326) (lf 9076689893756261417008) (lf 15369347237)) (node (lf 1581121) (lf 1135039055815114782) (lf 1581121) (lf 1581121)) (node (lf 8389369885) (lf 1130522263255973902) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 6789041407241773760524) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 8781442890692871716878) (lf 7305658333200028598407)) (node (lf 8707709976289488486540) (lf 14362632278) (lf 9445795924111591833670) (lf 8707709976289488486540)) (node (lf 119310502109321) (lf 100067638165556) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 1130511270958104632) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537345171) (lf 3490145) (lf 7231952421693516349462) (lf 10537345171)) (node (lf 12685090997) (lf 9298059816646293913624) (lf 12685090997) (lf 12685090997)) (node (lf 14295916691) (lf 112163608428616) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 1130538762775740532) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 119309428007049) (lf 10939990040) (lf 7231916401692590342182) (lf 119309428007049)) (node (lf 2056381) (lf 954858784151683102) (lf 2056381) (lf 2056381)) (node (lf 103971162662587912732344344) (lf 1044920334828765192) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13724936101521842143284) (lf 8781442887394336833544) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 15503646887) (lf 1080971124496269356) (lf 9445831940813982957616) (lf 15503646887)) (node (lf 1153027620096901296) (lf 9297969755648862617644) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321431) (lf 1130511268676403222) (lf 15101321431) (lf 15101321431)) (node (lf 2105473) (lf 7969741114352389636108) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204363) (lf 141304224555201) (lf 9076680866765797359628) (lf 1204363)) (node (lf 15637880997) (lf 1080963973643788342) (lf 9445705844422462865464) (lf 15637880997)) (node (lf 8412634141899923931268) (lf 8855446056262632734764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 1130522264732368932) (lf 942183) (lf 942183))) (node (node (lf 3020005387) (lf 3391803) (lf 7969885230639977381902) (lf 3020005387)) (node (lf 8781505959783715651726) (lf 17046986878) (lf 9003083094431732973676) (lf 8781505959783715651726)) (node (lf 12249124504285601103884) (lf 7822320307239519846454) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1621357445551800392) (lf 1071964473856475204) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 954862087519273092) (lf 3342703) (lf 8707836062781040951318) (lf 954862087519273092)) (node (lf 135802102669463) (lf 10469228572) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443449557) (lf 139651667968076) (lf 16443449557) (lf 16443449557)) (node (lf 70926084202605) (lf 7305550239107557474312) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4362330137) (lf 963856087936163868) (lf 8781623047872106397734) (lf 4362330137)) (node (lf 12953559221) (lf 918839882200645662) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 1130504670935449612) (lf 778323) (lf 778323)) (node (lf 135805995245751) (lf 7969885227341442498568) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 9076861010750892507148) (lf 13221568645)) (node (lf 15772000427) (lf 963880277192015939) (lf 8781623064364780814404) (lf 15772000427)) (node (lf 127008023044231) (lf 100067235512366) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 1130522264866586662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828892453707914) (lf 3342663) (lf 9445777878926756741134) (lf 918828892453707914)) (node (lf 106114751783085) (lf 10200793112) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958091) (lf 9372026953419035902006) (lf 1958091) (lf 1958091)) (node (lf 68726792478797) (lf 1153030366660919366) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782161559) (lf 3416479) (lf 7305703376888051138596) (lf 118209782161559)) (node (lf 11511056563710617616408) (lf 100066027552796) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804250415315) (lf 9298240000213807661152) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248952559) (lf 8781325793804024987656) (lf 17248952559) (lf 17248952559))) (node (node (lf 352291) (lf 105564055535646) (lf 7969876242132420296752) (lf 352291)) (node (lf 4228309023) (lf 14227767326) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 1153059502712422412) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 9076842994153359736840) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764917767) (lf 3408159) (lf 6789149494732342476814) (lf 4764917767)) (node (lf 97318390292621) (lf 1135019264605519939) (lf 8707836089169320017990) (lf 97318390292621)) (node (lf 128106595147973) (lf 8855446057362144362542) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 1130522265537675312) (lf 15906676933) (lf 15906676933))) (node (node (lf 106505) (lf 3490135) (lf 7969741119849947774998) (lf 106505)) (node (lf 16308953267) (lf 95667712540696) (lf 16308953267) (lf 16308953267)) (node (lf 1843401) (lf 117660629778496) (lf 1843401) (lf 1843401)) (node (lf 139104127590573) (lf 1153049058358591592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972893705) (lf 878287699444989976) (lf 7969885242734605287460) (lf 5972893705)) (node (lf 516157) (lf 138548935098396) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 747682759421771784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662547) (lf 7231871349203642138632) (lf 16443662547) (lf 16443662547))) (node (node (lf 125906229502117) (lf 138551552344094) (lf 8781623053369664536624) (lf 125906229502117)) (node (lf 8657575985) (lf 1144052852273938462) (lf 8657575985) (lf 8657575985)) (node (lf 15101304989) (lf 1071941932995690510) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 8707502790911056789516) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205143286557491204) (lf 3457325) (lf 7231952417295469838350) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 1144031961552699459) (lf 9445840960107865620550) (lf 26941189316623)) (node (lf 15638012041) (lf 109963242962996) (lf 15638012041) (lf 15638012041)) (node (lf 16040927463) (lf 1130531062167699512) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295474323) (lf 3342691) (lf 8781478923887937257494) (lf 14295474323)) (node (lf 12685058213) (lf 8265105198911463276568) (lf 12685058213) (lf 12685058213)) (node (lf 8929188018558074372242) (lf 117661166649416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 5239505895649074839560) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286299) (lf 1143997876692082712) (lf 9002803832771928522790) (lf 1286299)) (node (lf 2056383) (lf 11677319198) (lf 2056383) (lf 2056383)) (node (lf 12691792317210304249880) (lf 1071941932593037320) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 139104664461493) (lf 7231952413996934955016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 127005338427527) (lf 1144008874291871788) (lf 8707746009480191049784) (lf 127005338427527)) (node (lf 614467) (lf 9297978762848117375020) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 1062934734277804054) (lf 17114587351) (lf 17114587351)) (node (lf 70927023743073) (lf 7969786150348663422988) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 548871) (lf 70926889394241) (lf 7231952416195958210572) (lf 548871)) (node (lf 15637733541) (lf 1080971124630487086) (lf 7969885253729721565240) (lf 15637733541)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695256) (lf 1153006726825377814) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 110511187370117) (lf 3506479) (lf 8781478919489890746382) (lf 110511187370117)) (node (lf 91277957943850287122169894) (lf 15033983072) (lf 9445777919608686968920) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 116560312827956) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1130538758749208632) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295441541) (lf 3309929) (lf 8560172038198548529174) (lf 14295441541)) (node (lf 31339772698647) (lf 9371954879332323426328) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262711230546) (lf 139651399532616) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140203907735727) (lf 7969624018563054534664) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14832345229) (lf 878296495806578716) (lf 9445561719338782097446) (lf 14832345229)) (node (lf 2056363) (lf 1008905279020367902) (lf 2056363) (lf 2056363)) (node (lf 123709622509721) (lf 1130538755527983112) (lf 123709622509721) (lf 123709622509721)) (node (lf 9298262528114529304756) (lf 8781478916191355863048) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 7158066364012550996100) (lf 9482770506746634698944) (lf 8560262104693537964044) (lf 7158066364012550996100)) (node (lf 15637880969) (lf 1144014369366499382) (lf 9445795916415010439224) (lf 15637880969)) (node (lf 12027736550504451858498) (lf 9372026947921477763116) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3522881) (lf 9445624756539425865742) (lf 42334217805837)) (node (lf 3288719405) (lf 6346382606463792283672) (lf 9445840980998586548332) (lf 3288719405)) (node (lf 130305886871693) (lf 7822338321638029361206) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241481) (lf 1153059506470518852) (lf 15638241481) (lf 15638241481))) (node (node (lf 47830836387863) (lf 3195253) (lf 9076843001849941131286) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 8855211860285916020764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 9371954912317672259668) (lf 1761367) (lf 1761367)) (node (lf 70926084186217) (lf 9076437670186895654920) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 237593) (lf 10940022812) (lf 9076861025044543668262) (lf 237593)) (node (lf 12685058205) (lf 1135012667535654942) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 972862741059141644) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 9076689871766028861448) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1613957) (lf 3244303) (lf 6789077437138304417806) (lf 1613957)) (node (lf 1417261) (lf 13422362691) (lf 9003056050843736145988) (lf 1417261)) (node (lf 40136939708425) (lf 9371810776238875213870) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1130534359494672422) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154370575) (lf 3440973) (lf 9003083042754686468110) (lf 3154370575)) (node (lf 12953460909) (lf 7084324427007554584600) (lf 12953460909) (lf 12953460909)) (node (lf 1958111) (lf 9298059838636526469184) (lf 1958111) (lf 1958111)) (node (lf 68726792233005) (lf 1130533263338471512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 3359103) (lf 9002803831672416895012) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 7896107269240841109532) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 139654083887216) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952557) (lf 6493992579054663139336) (lf 17248952557) (lf 17248952557))) (node (node (lf 1351717) (lf 116561319460894) (lf 9076680886557006659632) (lf 1351717)) (node (lf 12953575607) (lf 1135024762163740702) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 1130494775464869902) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672121417788) (lf 9445795890026731372552) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 9445480641351349747726) (lf 13355786375)) (node (lf 103915728511117) (lf 14228414548) (lf 8707908146763358076998) (lf 103915728511117)) (node (lf 128107668906183) (lf 138550143057966) (lf 128107668906183) (lf 128107668906183)) (node (lf 9003074085041038983332) (lf 1071953478740197424) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3391835) (lf 7305703369191469744150) (lf 1204243)) (node (lf 64325255864371) (lf 7896026202248525037592) (lf 64325255864371) (lf 64325255864371)) (node (lf 16175079629) (lf 9371954901322555981888) (lf 16175079629) (lf 16175079629)) (node (lf 8855504637150434525356) (lf 1130537662727225452) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14563877015) (lf 878307490654584856) (lf 8707836070477622345764) (lf 14563877015)) (node (lf 516139) (lf 1008900880973791262) (lf 516139) (lf 516139)) (node (lf 48934106603545) (lf 1130504670667014152) (lf 48934106603545) (lf 48934106603545)) (node (lf 9224480056519836713138) (lf 9445480638052814864392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10847144907794593103878) (lf 878307491996762156) (lf 9076843016143592292400) (lf 10847144907794593103878)) (node (lf 141300197728433) (lf 8855220876281263800364) (lf 141300197728433) (lf 141300197728433)) (node (lf 14832738461) (lf 1153006726288506894) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 9076473701182937939980) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 141304359002337) (lf 9445561705045130936332) (lf 1204357)) (node (lf 12416508041) (lf 1080971125033140276) (lf 9076689898154307928120) (lf 12416508041)) (node (lf 97926681115943860034904130) (lf 8265060173910305767468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345474265) (lf 1130500274499485732) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1006739467) (lf 3391797) (lf 7969876223440722624526) (lf 1006739467)) (node (lf 97318524477583) (lf 16107724912) (lf 9445795934007196483672) (lf 97318524477583)) (node (lf 1679437) (lf 131953475846196) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295670941) (lf 3244397) (lf 7969885235038023893014) (lf 14295670941)) (node (lf 65424633258007) (lf 774704900767727644) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 117661435084876) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718439) (lf 9076428662987640897544) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375596047) (lf 900809546141335580) (lf 8781532975879558823974) (lf 6375596047)) (node (lf 4362575917) (lf 864791188308672542) (lf 4362575917) (lf 4362575917)) (node (lf 123709622395033) (lf 738675560435449868) (lf 123709622395033) (lf 123709622395033)) (node (lf 69826975260727) (lf 7969876220142187741192) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 9076770938758344933388) (lf 4630585349)) (node (lf 1044936279761125512) (lf 1008913531800387648) (lf 8707755023276515573828) (lf 1044936279761125512)) (node (lf 12027736550504384708614) (lf 8855247898978539700270) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 1153059504323035172) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049477) (lf 3260741) (lf 9002983963562884136974) (lf 95118293049477)) (node (lf 7583703087) (lf 774702701744472088) (lf 7583703087) (lf 7583703087)) (node (lf 15906611405) (lf 8855401025763917086774) (lf 15906611405) (lf 15906611405)) (node (lf 7449976939) (lf 1044943975603830854) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 3277175) (lf 9076897045045469675542) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 95667980976156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 139652204838996) (lf 65426781003847) (lf 65426781003847)) (node (lf 13577312605488510992432) (lf 6493929528659879837704) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6510092317) (lf 1135014318951071772) (lf 7305739412282139934768) (lf 6510092317)) (node (lf 16980091037) (lf 954875276826345502) (lf 16980091037) (lf 16980091037)) (node (lf 1810587) (lf 1062934733606715404) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 8781623031379431981064) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543577607) (lf 3522833) (lf 9076473702282449567758) (lf 1543577607)) (node (lf 59926403915789) (lf 1144024269602144328) (lf 9076861041537218084932) (lf 59926403915789)) (node (lf 57730333745221) (lf 7822338317239982850094) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 828759098861748272) (lf 7852564517) (lf 7852564517))) (node (node (lf 95667109314694) (lf 3375445) (lf 6493992586751244533782) (lf 95667109314694)) (node (lf 1080969475564880044) (lf 94568200896536) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040681615) (lf 9298077853035035983936) (lf 16040681615) (lf 16040681615)) (node (lf 132507057873069) (lf 1153040262265569368) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1677910025) (lf 3473791) (lf 7305739405685070168100) (lf 1677910025)) (node (lf 106115288719513) (lf 112160655638556) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164759) (lf 1130480481410842632) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303419314353) (lf 7969732104954111623176) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88255274414894044026257412) (lf 131952334995486) (lf 8707755012281399296048) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 1135030259721961502) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 882790748645785614) (lf 6241820701) (lf 6241820701)) (node (lf 141304224653501) (lf 9076897037348888281096) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208417415) (lf 3227943) (lf 7969786151448175050766) (lf 11208417415)) (node (lf 6936768500368374268044) (lf 1144030862041055299) (lf 9445777909713082318918) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 7896026217641687826484) (lf 15638012101) (lf 15638012101)) (node (lf 7047274567) (lf 1130538758212337712) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013723795) (lf 3318163) (lf 9002803823975835500566) (lf 12013723795)) (node (lf 12416622771) (lf 105563317338136) (lf 12416622771) (lf 12416622771)) (node (lf 5839167571) (lf 138551351017536) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1130537662861443182) (lf 1957999) (lf 1957999))) (node (node (lf 12416393353) (lf 954846689523949592) (lf 9076861023945032040484) (lf 12416393353)) (node (lf 1548467) (lf 810743593928343582) (lf 1548467) (lf 1548467)) (node (lf 53332287332377) (lf 1130512367248523272) (lf 53332287332377) (lf 53332287332377)) (node (lf 68727329169461) (lf 7969786148149640167432) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745419399) (lf 954870334929666092) (lf 9445795912016963928112) (lf 11745419399)) (node (lf 1153027620231151800) (lf 8264952087519248678956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8523604055) (lf 792718756635082774) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 7969732107153134878732) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 8707745985290935238668) (lf 1204359)) (node (lf 11879620745) (lf 900819991971561526) (lf 8781623057767711047736) (lf 11879620745)) (node (lf 125908377182341) (lf 8855392013067104190508) (lf 125908377182341) (lf 125908377182341)) (node (lf 843877) (lf 1130511269615927332) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3211577) (lf 9002893891570336563214) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 16912769148) (lf 9445831962804215513176) (lf 7010555477762724118670)) (node (lf 12249052438445024641036) (lf 105565330604086) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1621357445551800420) (lf 1130531062973005892) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 954862087519273106) (lf 3244399) (lf 9076689879462610255894) (lf 954862087519273106)) (node (lf 135802505339063) (lf 954848888546902044) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832836821) (lf 131955086458956) (lf 14832836821) (lf 14832836821)) (node (lf 9372026984762366017710) (lf 6493893499862860808200) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 4362330141) (lf 918841536836894748) (lf 8560181054193896308774) (lf 4362330141)) (node (lf 8389107765) (lf 1135007169977434142) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 792718755963994124) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 9002893888271801679880) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9003056020057410568204) (lf 9463472261)) (node (lf 3154468875) (lf 13087801408) (lf 9445624786226239815748) (lf 3154468875)) (node (lf 15503909063) (lf 7896026214343152943150) (lf 15503909063) (lf 15503909063)) (node (lf 1925283) (lf 882796796832153638) (lf 1925283) (lf 1925283))) (node (node (lf 774704907278172292) (lf 3211591) (lf 8781695092272004923406) (lf 774704907278172292)) (node (lf 7583834161) (lf 963853888912605208) (lf 7583834161) (lf 7583834161)) (node (lf 130305886822541) (lf 9298167919530025418806) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1130534361642156102) (lf 16040943787) (lf 16040943787))) (node (node (lf 118207768879251) (lf 3219847) (lf 7969741127546529169444) (lf 118207768879251)) (node (lf 31339772813337) (lf 98966515908636) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151126) (lf 138552827412566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175194349) (lf 7969669054559328321544) (lf 16175194349) (lf 16175194349))) (node (node (lf 794689) (lf 107213926793246) (lf 9076626843361478115376) (lf 794689)) (node (lf 4362592287) (lf 13690830878) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 1098963530625744908) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 8707908112678497615880) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 7969732108252646506510) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 13691543628) (lf 9445831951809099235396) (lf 90673421238059478307651596)) (node (lf 12101460469257547055112) (lf 116559910174766) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638241477) (lf 891809493645049904) (lf 15638241477) (lf 15638241477))) (node (node (lf 122889) (lf 3359063) (lf 9076536757075279380502) (lf 122889)) (node (lf 12148170899) (lf 7084333434206809341976) (lf 12148170899) (lf 12148170899)) (node (lf 1679561) (lf 116561118134336) (lf 1679561) (lf 1679561)) (node (lf 139104396091597) (lf 1130534363923857512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48929945346057) (lf 109962102112323) (lf 7969876235535350530084) (lf 48929945346057)) (node (lf 12416622745) (lf 123155772080156) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 1130485978969063432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1990771) (lf 9445471630853560107016) (lf 1990771) (lf 1990771))) (node (node (lf 12148056197) (lf 548894) (lf 9445624775231123537968) (lf 12148056197)) (node (lf 4362543153) (lf 1144046255204073502) (lf 4362543153) (lf 4362543153)) (node (lf 15101305045) (lf 1130531059349127182) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345000124) (lf 7231763265011608305676) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122313) (lf 3375405) (lf 9002803819577788989454) (lf 1122313)) (node (lf 8707709974640019669132) (lf 14362001475) (lf 9076870049835984470086) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 9371765743541136310324) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 1130512370469748792) (lf 7986798663) (lf 7986798663))) (node (node (lf 12147957907) (lf 3514795) (lf 7305739397988488773654) (lf 12147957907)) (node (lf 12416622757) (lf 8265060162915189489688) (lf 12416622757) (lf 12416622757)) (node (lf 16309215443) (lf 9298077857433082495048) (lf 16309215443) (lf 16309215443)) (node (lf 13503521126143666995246) (lf 1153055655428358260) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 972878684850667656) (lf 10201096216) (lf 7969786164642314584102) (lf 972878684850667656)) (node (lf 1564851) (lf 963865983540641822) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565912) (lf 1130531058946473992) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 139104664576213) (lf 9002803816279254106120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15503515783) (lf 11544059948) (lf 7305793459875714990136) (lf 15503515783)) (node (lf 1597507) (lf 7896026213243641315372) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 1130512368188047382) (lf 1843423) (lf 1843423)) (node (lf 70927023841393) (lf 8560036924712169029644) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1335435) (lf 141303419248833) (lf 7969885229540465754124) (lf 1335435)) (node (lf 15637717129) (lf 1080971125167358006) (lf 9076843020541638803512) (lf 15637717129)) (node (lf 8412670170696942895236) (lf 123156845821996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1130531060825522212) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 3473723) (lf 8560181040999756775438) (lf 24740957888523)) (node (lf 8781505959783715618958) (lf 17046683715) (lf 9076870070726705397868) (lf 8781505959783715618958)) (node (lf 13758980293) (lf 7896107283534492270646) (lf 13758980293) (lf 13758980293)) (node (lf 1621357445551784008) (lf 1130534361507938372) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1237015) (lf 3375473) (lf 9002983967960930648086) (lf 1237015)) (node (lf 135801968418983) (lf 1134992876326076444) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 9372081008709192351820) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946225) (lf 7969633025762309292040) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6509813785) (lf 1008895937198424092) (lf 9002983976757023670310) (lf 6509813785)) (node (lf 12953559213) (lf 954868679756480542) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 882790748511567884) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 8560181037701221892104) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1155205) (lf 3211529) (lf 9445795892225754628108) (lf 1155205)) (node (lf 11745452171) (lf 963880284506996808) (lf 9002983993249698086980) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 7379562416274619760686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1130531060959739942) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 3408201) (lf 8781713106670514438158) (lf 918828892453707908)) (node (lf 132503030849709) (lf 1134990677302820888) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663119) (lf 138550679928886) (lf 1663119) (lf 1663119)) (node (lf 68726792478765) (lf 1153059506604736582) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782145159) (lf 3441021) (lf 7969786163542802956324) (lf 118209782145159)) (node (lf 1405158271937331252) (lf 7527136358968959959068) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441748119) (lf 138553498501216) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363505) (lf 9002686722688942260232) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1351843) (lf 107215269134366) (lf 8560172052492199690288) (lf 1351843)) (node (lf 8523341879) (lf 1135023662652096542) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 1130485979371716622) (lf 2056395) (lf 2056395)) (node (lf 70926889558125) (lf 9445777875628221857800) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 7231871352502177021966) (lf 4765048839)) (node (lf 130303739125925) (lf 1135019269370642508) (lf 8781623065464292442182) (lf 130303739125925)) (node (lf 110514274869385) (lf 123156980039726) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1044931880975925296) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288440841) (lf 3178841) (lf 9076545764274534137878) (lf 3288440841)) (node (lf 16308920467) (lf 6715425574329711493144) (lf 16308920467) (lf 16308920467)) (node (lf 1974473) (lf 9371909865326282195008) (lf 1974473) (lf 1974473)) (node (lf 130307497500845) (lf 1153059508886437992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5973155865) (lf 89620398456856) (lf 8560181053094384680996) (lf 5973155865)) (node (lf 499755) (lf 139648446742556) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 1130494775062216712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 7305658325498614562824) (lf 16443662515) (lf 16443662515))) (node (node (lf 8412526040113556504708) (lf 139648916504606) (lf 9002983982254581809200) (lf 8412526040113556504708)) (node (lf 96718788228421268288241712) (lf 6641611587432091074604) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14832804045) (lf 1130534357884059662) (lf 14832804045) (lf 14832804045)) (node (lf 70927023792239) (lf 8781289767206029213708) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 10268778631) (lf 3522861) (lf 7305739393590442262542) (lf 10268778631)) (node (lf 61026184060967) (lf 1080987066810892384) (lf 8707908156658962727000) (lf 61026184060967)) (node (lf 128107668906121) (lf 8855355988668131672116) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 1062950677531951160) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537345157) (lf 3178857) (lf 9076626829067826954262) (lf 10537345157)) (node (lf 16443220149) (lf 117657945423896) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 123158724870216) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 6051162634893771505672) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269907) (lf 85766403506204) (lf 9076590809066900946982) (lf 1269907)) (node (lf 1466539) (lf 1135002771930857502) (lf 1466539) (lf 1466539)) (node (lf 123709622509781) (lf 1130534357481406472) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513980628) (lf 7305739390291907379208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8486322024707295297670) (lf 819750794189783086) (lf 8781532985775163473976) (lf 8486322024707295297670)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 2089183) (lf 1130533258909286422) (lf 2089183) (lf 2089183)) (node (lf 70927023743041) (lf 8560081960708442816524) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 70926084087873) (lf 7305739392490930634764) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 11678277678) (lf 8560181064089500958776) (lf 12416589991)) (node (lf 1613893) (lf 7896107278036934131756) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 1153059503383511062) (lf 15101321433) (lf 15101321433))) (node (node (lf 13490004101) (lf 3178801) (lf 9076626824669780443150) (lf 13490004101)) (node (lf 91277957880799342247591950) (lf 1144037461594194016) (lf 8781713147352444665944) (lf 91277957880799342247591950)) (node (lf 1925323) (lf 123157382692916) (lf 1925323) (lf 1925323)) (node (lf 16040911015) (lf 1153022670079524920) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295670937) (lf 3342697) (lf 8707745990788493377558) (lf 14295670937)) (node (lf 65424767508519) (lf 131951596797976) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 8855392030659290234956) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114718443) (lf 8707493781512778776584) (lf 17114718443) (lf 17114718443))) (node (node (lf 990895282651873420) (lf 783715955829489692) (lf 7305793449980110340134) (lf 990895282651873420)) (node (lf 2056347) (lf 1080962874132037662) (lf 2056347) (lf 2056347)) (node (lf 119311441666201) (lf 1153006725885853704) (lf 119311441666201) (lf 119311441666201)) (node (lf 1135041811574325428) (lf 9002839845076273135624) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1089541) (lf 1157564758318907584) (lf 8707836057283482812428) (lf 1089541)) (node (lf 828759099600830600) (lf 918841539252813888) (lf 9445804923614265196600) (lf 828759099600830600)) (node (lf 12027664485213765386246) (lf 138550008840236) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876131) (lf 1130534359360454692) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3547567) (lf 8560262105793049591822) (lf 95118293049483)) (node (lf 62125695688749) (lf 7084252369413516525592) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832738501) (lf 112162400469046) (lf 14832738501) (lf 14832738501)) (node (lf 16175145161) (lf 972886377069330459) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832447000599) (lf 3277173) (lf 9445777883324803252246) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 94568469331996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254343) (lf 131955623329876) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695729) (lf 9445372551661757775880) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6509797401) (lf 10469531676) (lf 9445795906519405789222) (lf 6509797401)) (node (lf 16980091061) (lf 1144019866924613662) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 1130522263121756172) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 9445624753240890982408) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13221798021) (lf 3375377) (lf 7231799294908138962958) (lf 13221798021)) (node (lf 26941055082509) (lf 13423370312) (lf 9076843027138708570180) (lf 26941055082509)) (node (lf 57730333745223) (lf 7822320302841473335342) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 1130537658029604902) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448981879698046982) (lf 3457357) (lf 9445804900524521013262) (lf 9961448981879698046982)) (node (lf 16174686381) (lf 7379472332187444281368) (lf 16174686381) (lf 16174686381)) (node (lf 1826959) (lf 9371846814931498893376) (lf 1826959) (lf 1826959)) (node (lf 110016824881924623630630956) (lf 1130534362850115672) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 963870386017198214) (lf 3383707) (lf 9076590807967389319204) (lf 963870386017198214)) (node (lf 12416639157) (lf 109961632350236) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 9372081028500401651824) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419347121) (lf 6789140484234552836104) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10773348927599370608674) (lf 117653516083230) (lf 9445615768031868780592) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 1144031961552699422) (lf 12953575599) (lf 12953575599)) (node (lf 8389402717) (lf 792718756098211854) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 9003083039456151584776) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 6789194530728616263694) (lf 10134610055)) (node (lf 130304007577741) (lf 14227767363) (lf 8781695123058330501190) (lf 130304007577741)) (node (lf 119310502125705) (lf 139649654702126) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 1130534360165761072) (lf 1892455) (lf 1892455))) (node (node (lf 1237139) (lf 3440987) (lf 7969786155846221561878) (lf 1237139)) (node (lf 64325255864357) (lf 8264961083723387158552) (lf 64325255864357) (lf 64325255864357)) (node (lf 16175079625) (lf 131954281152576) (lf 16175079625) (lf 16175079625)) (node (lf 9298240007368015970476) (lf 1108015261108060268) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715094462601) (lf 900809545872900120) (lf 8781623046772594769956) (lf 101715094462601)) (node (lf 417835) (lf 1080958476085461022) (lf 417835) (lf 417835)) (node (lf 53332287348809) (lf 882790748243132424) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 6789194527430081380360) (lf 2007157) (lf 2007157))) (node (node (lf 10847144912192639614982) (lf 900814494413422636) (lf 9445777897618454413360) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 95669054717996) (lf 141300197695665) (lf 141300197695665)) (node (lf 16980353181) (lf 1153059502846640142) (lf 16980353181) (lf 16980353181)) (node (lf 141304358953199) (lf 6493992581253686394892) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335429) (lf 141304359002305) (lf 7305793435686459179020) (lf 1335429)) (node (lf 15637880999) (lf 12080930868) (lf 9445624779629170049080) (lf 15637880999)) (node (lf 97926681079912863791333380) (lf 112161729380396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821469) (lf 828752501791981604) (lf 17248821469) (lf 17248821469))) (node (node (lf 9597722763) (lf 3424565) (lf 8560172033800502018062) (lf 9597722763)) (node (lf 131403519221927) (lf 1135039058432458864) (lf 9076870059731589120088) (lf 131403519221927)) (node (lf 59928551710789) (lf 9298239976024551850036) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 972885282054144068) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295670917) (lf 3309933) (lf 8560181045397803286550) (lf 14295670917)) (node (lf 65424633159703) (lf 783712100156686364) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916741) (lf 8855446073854818779212) (lf 14295916741) (lf 14295916741)) (node (lf 140203773452463) (lf 5534662808028219293704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86441664369572064459407374) (lf 900805692213452828) (lf 9002893904764476096550) (lf 86441664369572064459407374)) (node (lf 8389140541) (lf 1008906378532012062) (lf 8389140541) (lf 8389140541)) (node (lf 977398781112287384) (lf 1130493675819008012) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 69826975162423) (lf 8560172030501967134728) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 9445705820233207054348) (lf 2483134469)) (node (lf 1044936280432230536) (lf 1080971125838446656) (lf 8781541999571487998020) (lf 1044936280432230536)) (node (lf 14430052551) (lf 98967723868206) (lf 14430052551) (lf 14430052551)) (node (lf 1892515) (lf 792724804284579878) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093893) (lf 3293509) (lf 9076770939857856561166) (lf 112710479093893)) (node (lf 4362477613) (lf 783709901133430808) (lf 4362477613) (lf 4362477613)) (node (lf 14832738445) (lf 117659958689846) (lf 14832738445) (lf 14832738445)) (node (lf 16040960235) (lf 1130531063107223622) (lf 16040960235) (lf 16040960235))) (node (node (lf 84022336846697872777953286) (lf 3342711) (lf 9445840933719586553878) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 9371729701549977747484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 9372081013107238862932) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577380161132323242032) (lf 6789077433839769534472) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 532505) (lf 1144003926019784732) (lf 7969822198936891752496) (lf 532505)) (node (lf 1564735) (lf 963882476215304222) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 1130533258238197772) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 9002983960264349253640) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 6493992582353198022670) (lf 2617319431)) (node (lf 90671650296583557193433100) (lf 963882476215304259) (lf 9445795923012080205892) (lf 90671650296583557193433100)) (node (lf 48933166948361) (lf 7896125293534955274286) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 1130504673351368752) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739465) (lf 3391829) (lf 6789140491931134230550) (lf 1006739465)) (node (lf 1466419) (lf 9297933715856727310360) (lf 1466419) (lf 1466419)) (node (lf 14966907023) (lf 9371864829330008408128) (lf 14966907023) (lf 14966907023)) (node (lf 139104127639757) (lf 1153059507812696152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825410071) (lf 3506559) (lf 7969822192339821985828) (lf 3825410071)) (node (lf 12416639129) (lf 9298077833243826683932) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 698136016694919176) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175145137) (lf 8707601867903835865096) (lf 16175145137) (lf 16175145137))) (node (node (lf 12148121765) (lf 131948912074782) (lf 8781541988576371720240) (lf 12148121765)) (node (lf 17114325167) (lf 1144037459110920222) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 1130511268139532302) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527037) (lf 9445840926023005159432) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 8560081961807954444302) (lf 13355901063)) (node (lf 8707709976289488486564) (lf 1008923977362178134) (lf 9003074066341757288518) (lf 8707709976289488486564)) (node (lf 13490495625) (lf 8264961099116549947444) (lf 13490495625) (lf 13490495625)) (node (lf 7047274535) (lf 1153059505128341552) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161207443) (lf 3375457) (lf 9076590800270807924758) (lf 14161207443)) (node (lf 12148170917) (lf 7527172385566955733016) (lf 12148170917) (lf 12148170917)) (node (lf 14430150867) (lf 139650862661696) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574827) (lf 1130538762373087342) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14563877001) (lf 963853888912908312) (lf 9445795905419894161444) (lf 14563877001)) (node (lf 1548459) (lf 819750793317302302) (lf 1548459) (lf 1548459)) (node (lf 48933972287513) (lf 972862740790706184) (lf 48933972287513) (lf 48933972287513)) (node (lf 13724936101522781667380) (lf 8560081958509419560968) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15503581351) (lf 1008913530458210348) (lf 9445804919216218685488) (lf 15503581351)) (node (lf 1153027620231151792) (lf 8855247897879028072492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6376054815) (lf 1130500273559961622) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099197104318) (lf 8707601870102859120652) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335431) (lf 141304224686305) (lf 8781532961585907662860) (lf 1335431)) (node (lf 15637815461) (lf 900827140072210486) (lf 9002983986652628320312) (lf 15637815461)) (node (lf 8412670172896167502018) (lf 9298113870836938735660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 9076680867865308987406) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 16912449603) (lf 9445840970003470270552) (lf 8781505959783715651750)) (node (lf 12249124496039062568972) (lf 9298023804341949300790) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282160193960349040712) (lf 1062957274601717828) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087250788484) (lf 3285391) (lf 9445624760937472376854) (lf 954862087250788484)) (node (lf 101717107859607) (lf 1008892084880654364) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 9372026965513663807564) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 6789041405042750504968) (lf 1974385) (lf 1974385))) (node (node (lf 6509813789) (lf 954848888547205148) (lf 8560262118987189125158) (lf 6509813789)) (node (lf 8389107757) (lf 1144014369366392862) (lf 8389107757) (lf 8389107757)) (node (lf 761931) (lf 1130500272888872972) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 9076680864566774104072) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1122437) (lf 3514795) (lf 8781713105571002810380) (lf 1122437)) (node (lf 11745468587) (lf 918844280247222339) (lf 8560262135479863541828) (lf 11745468587)) (node (lf 14430036103) (lf 8264961095818015064110) (lf 14430036103) (lf 14430036103)) (node (lf 1990851) (lf 1130511269750145062) (lf 1990851) (lf 1990851))) (node (node (lf 918820095354028164) (lf 3260743) (lf 9003056021156922195982) (lf 918820095354028164)) (node (lf 11216124835161333678124) (lf 1008889885857398808) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854107422429315212) (lf 9371954895824997842998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 1130537660177088582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834823) (lf 3375485) (lf 6789194542823244169252) (lf 100615582834823)) (node (lf 35737953558553) (lf 7379517370382741323804) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038389123694614) (lf 139652339056726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303419363561) (lf 8559964864919107715080) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 303139) (lf 95668450738206) (lf 9445561724836340236336) (lf 303139)) (node (lf 8523358271) (lf 1135019264605519902) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 1130537656284774412) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 8781695088973470040072) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 8707601871202370748430) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 13690830915) (lf 9445840959008353992772) (lf 90673421238057828838834188)) (node (lf 13490512069) (lf 8265105211006091182126) (lf 13490512069) (lf 13490512069)) (node (lf 15638241445) (lf 1130512369932877872) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288457225) (lf 3408215) (lf 6494001593950499291158) (lf 3288457225)) (node (lf 16308936883) (lf 8264925054926368129048) (lf 16308936883) (lf 16308936883)) (node (lf 1843405) (lf 9298113881832055013440) (lf 1843405) (lf 1843405)) (node (lf 139104396091565) (lf 1130537662458789992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 48932092846103) (lf 734172511369134104) (lf 8560172045895129923620) (lf 48932092846103)) (node (lf 12953526425) (lf 131951865233436) (lf 12953526425) (lf 12953526425)) (node (lf 9076798002144061571222) (lf 738675560167014408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 6494001586253917896712) (lf 7986913395) (lf 7986913395))) (node (node (lf 15369412773) (lf 1597470) (lf 8560262124484747264048) (lf 15369412773)) (node (lf 70922862534705) (lf 16912449566) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101305037) (lf 1062934733740933134) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 7969633027961332547596) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4899020805) (lf 3391789) (lf 9076590795872761413646) (lf 4899020805)) (node (lf 8707709976289488437388) (lf 14362894422) (lf 9445804931310846591046) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 105565196386356) (lf 15638143177) (lf 15638143177)) (node (lf 7986798631) (lf 972878684984377400) (lf 7986798631) (lf 7986798631))) (node (node (lf 14295441555) (lf 3162467) (lf 7969822184643240591382) (lf 14295441555)) (node (lf 134702591025317) (lf 112160387203096) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 116561655005256) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182190) (lf 1153059509691744372) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 237595) (lf 13087473688) (lf 8560081975002093977638) (lf 237595)) (node (lf 1564843) (lf 1008901980485435422) (lf 1564843) (lf 1564843)) (node (lf 12691760790363645214744) (lf 1062934733338279944) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104664576181) (lf 9076590792574226530312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100617059360903) (lf 13087637548) (lf 7969876246530466807864) (lf 100617059360903)) (node (lf 565315) (lf 8264961094718503436332) (lf 565315) (lf 565315)) (node (lf 17114603743) (lf 1130522263792844822) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841377) (lf 6789194529629104635916) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597579) (lf 1157564759124345056) (lf 8560181039900245147660) (lf 1597579)) (node (lf 12416589961) (lf 12215148598) (lf 9445777902016500924472) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 9298167914032467279916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1062939679260966939) (lf 1892581) (lf 1892581))) (node (node (lf 3020136461) (lf 3522875) (lf 8707754993589701623822) (lf 3020136461)) (node (lf 8781505959233624260750) (lf 17047249022) (lf 9445804952201567518828) (lf 8781505959233624260750)) (node (lf 15906480331) (lf 8855337975369133785142) (lf 15906480331) (lf 15906480331)) (node (lf 16175145191) (lf 1130537660042870852) (lf 16175145191) (lf 16175145191))) (node (node (lf 17044108140563) (lf 3408241) (lf 9076770944255903072278) (lf 17044108140563)) (node (lf 135801968418967) (lf 6420241642551826022428) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832804037) (lf 117661971955796) (lf 14832804037) (lf 14832804037)) (node (lf 70926084202601) (lf 8707502788712033533960) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 532511) (lf 1008913529384468508) (lf 9076770953051996094502) (lf 532511)) (node (lf 12953559197) (lf 1008911876090232862) (lf 12953559197) (lf 12953559197)) (node (lf 778267) (lf 1130511268005314572) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 8707754990291166740488) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 9076897039547911536652) (lf 11074117765)) (node (lf 15772016811) (lf 1080973869248479267) (lf 9076770969544670511172) (lf 15772016811)) (node (lf 1646665) (lf 8265006131814288850990) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1062940781927301158) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3457353) (lf 9003074035555431710734) (lf 1171471)) (node (lf 12953460911) (lf 1143997876691779608) (lf 12953460911) (lf 12953460911)) (node (lf 1827015) (lf 139650191573046) (lf 1827015) (lf 1827015)) (node (lf 68727060930637) (lf 1044953871208480856) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 819738705199775878) (lf 3473789) (lf 8560081973902582349860) (lf 819738705199775878)) (node (lf 1405154423445291032) (lf 7822284264148849655836) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 122610110881991) (lf 139653010145376) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194289) (lf 9076473698983914684424) (lf 16175194289) (lf 16175194289))) (node (node (lf 1368227) (lf 109962102112286) (lf 8707746005082144538672) (lf 1368227)) (node (lf 4228243487) (lf 1008923970718318622) (lf 4228243487) (lf 4228243487)) (node (lf 1663131) (lf 738675560569667598) (lf 1663131) (lf 1663131)) (node (lf 70926889558109) (lf 8781713103371979554824) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 7969741115451901263886) (lf 9597689991)) (node (lf 130303739125901) (lf 1144026463994478659) (lf 9002983994349209714758) (lf 130303739125901)) (node (lf 14564270279) (lf 9298167915131978907694) (lf 14564270279) (lf 14564270279)) (node (lf 16443547845) (lf 1130531061630828592) (lf 16443547845) (lf 16443547845))) (node (node (lf 401421) (lf 3211609) (lf 9445480645749396258838) (lf 401421)) (node (lf 8929043885775664726162) (lf 98966247473176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1974497) (lf 8855446067257749012544) (lf 1974497) (lf 1974497)) (node (lf 139104127393965) (lf 1071986464089030764) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48932092846089) (lf 107212584501272) (lf 8707755005684329529380) (lf 48932092846089)) (node (lf 499739) (lf 783720896249823262) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 792718755695558664) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 7969741112153366380552) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368103) (lf 783720904101576748) (lf 9076770958549554233392) (lf 1368103)) (node (lf 141300197744825) (lf 7084333445201925619756) (lf 141300197744825) (lf 141300197744825)) (node (lf 16980353237) (lf 1098963530759962638) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634747966) (lf 9076437672385918910476) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 110511187370119) (lf 3359023) (lf 7969822180245194080270) (lf 110511187370119)) (node (lf 61026184060943) (lf 1080987068958376032) (lf 8781695132953935151192) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 112162266251316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1130533261190987832) (lf 15638257863) (lf 15638257863))) (node (node (lf 12147990681) (lf 3211625) (lf 9445561710542689075222) (lf 12147990681)) (node (lf 16443154597) (lf 8855446045267516456984) (lf 16443154597) (lf 16443154597)) (node (lf 64327403610181) (lf 131954818023496) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194343) (lf 6493884492663606050824) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269899) (lf 107212852936732) (lf 9445525690541763067942) (lf 1269899)) (node (lf 1466523) (lf 1144009971319816222) (lf 1466523) (lf 1466523)) (node (lf 119311441764553) (lf 1098963530357309448) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980596) (lf 7969822176946659196936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11879637157) (lf 900827139535339566) (lf 9002893914660080746552) (lf 11879637157)) (node (lf 1614019) (lf 8855301941074556616748) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 8707655913298387664908) (lf 70927023611969) (lf 70927023611969)))))))
set_option maxRecDepth 524288 in
private def p39485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eaa06c30f27ed241e45089070d29502e33a852f085550269f58051280f2414a02c07b108323b4420432d8d12019421e432b86560dd41965403806a4f0a9fbc1b927ed50060a2800d01154ffe0dc830703ce4e5c34d4845925621129fec6370c564fee2a2843ca7f300240a053f78cde01640f353f590de213e48b884ea7e717e42178552a7e317f438187eaa6370f3c98d414788da19543544143828e00540a1478781ce04423c0c76d16a11bae3c386230f011b9e37586210dcd4fbe3d785cf01464dbc362825527db24fc43dc92310f521f6453887ca7d719b434c53e98cc607729f3c323063608a2287c50f0b8124e611986f1051224e449d8880a7cb1abc38a53e3811e02d29f0c7590efd2e865d08aeb033e2ae29efc3ff0cc6077407c810d004a02a420f4ba1833206bc5d053dd87960c929edc0e702814f6630f86210e292abe0d08aaea5930a243d892c8a6974d2c1a14bc99142241a43bcbc910ed4f5e337805d27ab1a64415c82b11f907260db802f049a07229e9c75927894f460738116a79f023c06653cd8bf217029e1c08f0171208e0da81b115d91eae3da87b310451e9e3d3862b0f552f2649d894895ff2f2457f81a115712f260cc81b1179107f60df868b03f94dae9e181b115612aa69b581a51552064c55c449b878e126a555d3cb1556064c55d53cb8332069458d53c986de0ddc16283eea78f254444fc369114e227a448c94b126222429e2c6830fce1e929e1cab103322f2a9e0c7a50f460c8c2aa53bf863615529decab1162306640d78ba295632aec0d08b00830f05ec0c34aa7878e1c52551caa7035e067c0d48aa2954f2c44553819315612c460cc81a516214eee0da81ab16854ee69b48b55034a2c029dbc08f016d4ed60bf817b016d249649a8924a767070411c8024a7634ad41ab8110a75f0c1c0f3482b905622cc21453ad802e18ea9d5c67908530fe421453a987f2017421553a790ca249e48b8926a74b0b4c1c453a3808a044a9d0c1bf0d0e18ea9cfc0ef0a7a13ea9cec05f01794e6e49a883c911724ac44553998d2e07949cbd2cd11f94e564998886a72722cc499883aa72308dc14a48d192622342960c7af25814e3e1ff8473271b00ec20e538b8c761edc3af85c0a7130ecc1ee440f87ee103a9c3c3f908494e1649988b2a70706dc0e4538180c2022a9bfc7b70eb617029bec643089a1a629bdc1b900b20c140f29379867e4dde4348933112502f611b8095019902ee05d800b01794dd63da85fb0f3e1fb29b7c3970d8a1f123ebc7b5079217dc40a87ed0d060e842ec87d70d5e046a2cbc5f726dd126e11b82bb0535125e24b859709354dce2e1856b0c094dc62e786bf25814dbe3da881526db0f243f7536b9552066458c536983624d9e0d581a115450fce2f187d682371ecc3ea87d70eb2196431d4115822a003408d43f187e60dac1f8482f808a1062416c007105e20b29b2c093094202e29b1d2b911dd4bce15d92f2a6c30f3c3f8535f8caa105a9aec7210cd21a6a99bc64503914cc620093368a3b150c21e450d8a1a14742e04005800a0004998535b85b60e229acc2d3064d4d5e0228116a6ab218444a5353874e0eac0ee5351926623f29a7d2ab169a028c593534d81ce05123f8c7b50fe14d2e4818897922e225a9a4c3ff037a011c012534789de17029a2c5dd0b8124464998910a68712e49a0c4bf0a96170299fcddd1bb6170299ec86111fd4cee3318047083522be47688ae90c324d443053398eb21ea299bc54508be10f299ac0e907114cce073804305fe045a04bc17f012d4cc63218699260a1042997c90311c3245c470532d8986130414d532b87422d22994c1bf03f94c9e076813ea64b039c09f48578bb6215a991c10b264303ec01240f781ee0414012531f846e0a6a98ec357073a0b141f4530d82f64c3298dc7b50bfa1c4c3f75319837e1a340fe531787420fba985c17b26152436495890ca62b17642ed8b4ea6271d643be53118f661f5a987c935115523564a388d491b724ec43b48d991ea236a419c83311b14c0e0bd9302a61b1794985c39f030d4c262f184b6a55b179495653038bce4c0a983c0050002190c2078699260b22ac49a88fea6070eb40c353018d5e1b8a978c2bf25e14bfe490872ea5fb223c498893ca5f708dc14b52f98cfa1aa236ec2370dba074c13752f78c3e1e9241bc8371281251634187a4924325144a3891c906b20d449052f5a57224da979c39d07d14bc61ab83e8a5df0d4c95952ed86fa0a7a975c0af030d4ba60e081c307114b9e11b8272a5cb0dbc14b52e38f660eac36f87d890a724ec42952e1a5aa0f7296fc1cf074609b296ec8a3111b24ec44652db880610142e052d989da14d295fd2bf0e654b5e3608254a5ab4af445143a5830e0e9408b52d3869e05d2968c65f08394b3e42f92cd926621a2452c95107ba20e641c88a491ef20ac47b861ca5934b243f152cb826e05d2964c94d1107248c44152c7879e0f1c41052c58512247443fc94710fd4b0e0738024a5831cbc3e292bf923e4af649d893890b3251c42c52bb929e217647a885ca573251c4a252b786da0c9a95ac35125670e6c1f452b1874609ba957c61d11fa24cc47b52ad82f602cc42bc3a9030d20de41b8856a557027c0508c0ea55318c431083ad0bce04043ec80ff0f054a9e35b83830b81) (ReplayFast.packedGroup 6 0x4eac33c827b281550c640e83f0a81722ec43981e4a8131a3421e54018cfe10f29ffc05d28694b7e32c92dea7831a2c9e0412f8cde04ba9fac06728014fbe33793fea7bf112ca045399837a4f7a9b8c7af26e10e960bd83a4a6df19bc9cc53378c7e5152975c66f29754b5e33894309257013c49552a9872e4fba953c7b9254d251e3dc92a892770e5c96b493187fe532a496c17127e9248e2239498922f1c74a4348fb809e50da30cc0590c3123d602e945891e70fe4a0548ed80ba51da475c1b7266d23a63d7936e8faf1f5c2cb48a78bca4baa3e3c7af0f8d071e0db81c6839b06dc0e641cb836e072a0c0c177030110361fb840c88270fdc209418f82f2063a0f4c1b903d107860dc81e088570fe421541e5837207920f1c1b903c51f7e3d887de8fcb1ec43f247e18f621f8236ec2b90db91f0e3d787c2885b0fe421647c58f5e1f123f1c7b10fc52136453884c913b23d444e48c991ea23ca450c8f51191210e4508842800f23b400348b991da22e2463c923118d22fe49188be9097248c425488f9262223a44dc93b113520c649d8830918724ec46148e3928e238a473c9171259187647d861c8b47239c2d148e591d2168a471c8e30b45227647585a2913723942d14369913a0da2418c89b06d1001e4188006a8a3015ca28542782e2509a9fec06f27f950ee02e943a8643112419053e9837a4fa20e4c64903914e7e202939ea7e31ed49f853ab80ba4eaa1f9c7b307e520be1ff882ea5e70f1c979536d8f6a4db29a9c1bd26a54d7e1ff935ea66301bc998485782f6215a98ac5d726291d963db87648487070412147eb8f6a1faa3f6c7b50fd91fbe3da87ee83bb06f40ee441987fe106220fc3ff083d1ade3dc86b68fab1ecc3ea47d38f661f4a3e8c7b30fa110f6200843c85bf070c16f44fb880a13ea3ecc7b30fb1106e1ff841a882f0ffc20b548f8bfa523aa45c68929154dd61e69374a63301c498c533b87fe4cea971c5e325c5532e255841aa9930df41bb8326884b19b41fc941f0849530e2778552a9730b843c3547b8bc2045a0f3c66f037252e40f3427789121702138c27106de09daa2bc7210d294d4600d80b4865b119c2008543065924ce33694c326a24faa459c65b28ad21a60dc866d07f24fac47e893310d222cca3d81e6a98f0b8408b4873914221caa62c5a70aa5530e0dc83f910d222cc0f3842b29830c0c2928144a94f1a0ca535399837209f43909398a97f4e5c34b538d8cda4e32a5ec66d10554d2e9a58694a9774ebca5cd3970d3152dea0e8696a96b16dc2ae54b383d64f3aa58c5f90aad233e49d88cea95f149c67d54a187f2528299cc68b06324ce228fc0eb0b81143e28f850ea95b06e414081e488230fdc20854ab8c821a62a54c1b903cd51a60dc866f28d150c60dc9451050250c2a53c7e70f4552963368428a947032401254a18a5210aaa0dc1b92835527e28c81710b1d52763379436a937190c33487210d2d526632093eaa92f1ac42e054958fba3512a49c7bd1a85524698293ea97932f24421548f8e264d82a2ac7270d2d4e6e9cd807a8a9f153ca2a548d90e6187445088faa7f701bc9fd450b8a161702a45c40100de154421e5377a6ee0d0249ac56b15f1242e49a890aa913120c2e0492b860e4de49d7491592562452a43c24b0c8e124418a546582d65192a42c67900ba06e413e86ad03ca520e37a948190e6228448d54398caa50e2a3fc8691266224ca22c14f288950e628c94389133251c44c8368a88f19fca23547d8792204c1f75437837250daa3dc127085551e63ac87a2884f0fe42135477860a50eaa3ac16f28e700dc045542d80ba50b4a1d4ae1829e2b82a30c05d28c150b6a168872883b0ffc20e54718b6e16c42a9546f8bf203ac2aa546d83122aea9cad39510d151ae1b782948c33186430a9469860a079aa33c5b70aa5515e1ff804128ad51962a3831b0285518e17c851b0f050bce17982ed07115186a159423275d50bea17807aa75f06e49d743158d5a1b22189c313062a096aa2fc5250f4d4fee33f840108ca4feaa2ec4f30b81516e316862f004951661fc830f281650eca11d4231171515e25a841aa88f1954a2354558a92170228ec4010cfa119428e54538ce21bd2a28c671085122ae49a88ab2829513e09d8174a89b0144214432180a250aa18ec31d06420e2247cc93511f21872494c9331251512e0dc804f275f19dc9d754498d5e1b92a23c45b0d5150661fb802d08214d360b1934ca5bf50643e4823725be1baaa22c3d5068150e61ff9438a82f505c3705443847e0e229cdd39b115551060c18118a87f00b4a0a543d837219dc18781e6a8730114a1c543b837219e40f3543988e21072a1bc27b03c950d61fc81b90cf2079c2158303286714943d454319172508c0f2542f908650b645088bb275550ae1fc86750a4e10aa483c90710e550a600480190cbe145c20e42658a32044a12dc26504b60e229c6d38d10e5509e004801527eb146c17c8116825f06e40a78305025e4fd40f354258f4e1ea43418596a84723b443854218c7e1a622a0c5410a7a1702a0fc699283b4e1447e541b84fa0792a0cc7c90dc6505e318877ca82b0fdc32584ff08214e3645088bb0851156e200845d271915662ac85af0ab5504e2c0941189de155a9c7c65f0a2e4e3a968c3ff25a1503e02681310006)) (q (ReplayFast.packedGroup 6 0x546c34a88fd259a5274a6a90c100b21344894929d02d2151413e81e306064fd2a8dc0e50c861904a8ad24d271e4a82a6ac66f293a0794860827d2a354c86a6091a50cde014c8f580e500ba5354926938f08e64a8432094752642017c96690c111fa1a5438b872b254a184427484ab01a640eaa6ad4c1234a4f5602e866f0c86110c9ea54c181ca11e4a6045a391a2168aa60c0e500c651d28b0c033088645840e54ba9975223faa34c47901c9517643088ff0d2d458643088ff27d5156e27793cc81cb00dc94580e50ab649c4a2e94692532014c8f594c1087e11048b0924ca9834a2c072855b24e25174a34929922da5304327864d249a4a8423a92d0a98351a494c916d29aa039ca6054d5a8d24a648b682e102c25352a74c05d0cf2506aa6ac0610116084423a91a5249a00cc0e594f110bd530603094d510d622d40b08211234a017433c943b298210aa8b0c65522c15356030930f29d2535492654e98066104427e8161022d535623a94b382c2022aa34d16d0cda111c322803728d2488c34c88ff11fa4c3c430938502c2039ca8c924d29660b8417381170a424a82a59c1cb000210a2a34c1670c8a08348d2805d088e01840738932a8bb156c93880e52516087494c945d04064692a2ec039088e018402e816101ce022c499846f0c8649328b0c93101be40ea2adc55b09864302774c89706852ad63908ae081cb0394860855b80a603648f54131a49a195449840e5aa4a40ec894928b01ca45b4098843f0ab6469410892990c8a118c938805b0a5219b4a74842a8ab7022421f952700b2077c072916d00a647ac55a8225253219149b784cf89924a72098d28b2a4a40ec02f8035011604c40b69222899719ec8b0413180be00d4045912901ca45b402991eb0262224c44b92cd1206133c26592990422469402c81e1287609f4a8d927089970cc48b6805f00a647ac3488645045252cca6c84cb2539133e02f805323d60c0c18291a50422536494c929d0c8a132e39086690d2904c6098830309960c1494c82112349132e198814b22da017c01a805323d61a4411494d9253a1c8433483d506860b9c95092d1249a5354a90413180a654548f540e5811e017c7748ee70432080c10e9223234a4a640ab80590cde51a4182886f259a213c47e937d249a198c9a480e5026214a4938845d0ab6132c267933b0bba5172a8ac3d52a29549602980df23d5547e1ce83e929e70ddc1395321a8ea51a4030912895c3130494e405380a64a2c570927100ca119ca3a4ae180a64a2c0b78037041246949909475043e0184111821524460cac894929922da23b4322886b10c22b84221924d25a21464950841905ce12ac0e5802f20752b861828ae0a643014c23c928a80a700dc99090c100a644a4030816101ce53cc9388057011610fc1118209042a4a648d2916d0c8a24caa8ec5f90aa553ce0308ae4975321840e54ae588c6022a55ac55f023a10842ac8529234a488c1958157060a2b92029d52900a649c4294855f023a156499090c1031205442238ba901122ad2029d32121820624029803708c6088c104821f042a4a648d2922322da51a4182812f0c8a21ac00181e710c211340e5924d05ce4b4495054d58882548a990c22325324c8492695252642493401b94d4a643088c94c951f04124694990843f08ba49c4a79951ca64300ec10a916d04464a64990903b005e191410f92230412469402f808b25a20584950912905ce01640e592cf28d15356a6a952984464a62a8fc66f2a3d549e2319270a9d7146c08b54d58412087c8d2922300be535423194eb24e15356a6a808aa9cf184495254d582c244a402c830529c94c86047805f09924a74334803529ce0854a6a916d2a4e49341ff89310956189c9db93210831549ea9095258886548e2619270aa4300cc322869711fe4c3c430840f270612341229402a9cf10fc231846f24e24934a7394f12a3f08248d254e78c86539aa6ac209234a19bc10f922329aa10fc231846f24e24934a7888fd29dd5356264929d0e3e4a9438b803500be022c261927129aa111c221928b249a184425584e8a9ab53540b09128aa3b08548b686450d31546e268929caa3300cc20881cb09fa531aa8bc67900ba09f4a3b54d985261a1c99450d5a1aa14a4a6c551582ae0d02a89c5150a15528602d94a0aa230d341f4550f84be5436359950284af095c43d8368aa1709fc37a47cb8f961baaa84c521083d541e31486e0aa0b1ad4a81c091048543461cf839b0f0d1a6e34d90d0aa030f241f754ff8a46045aa6bd42b0a4e535aa7ec5d90fa153ee02c9468a9f30be429154e3a9c6450aa7bd4f30c29536e33694daa9eb055c184852b15c953ce47e94f1a70a4eaaa0fc66d0852190ca0f54ef8c861a62a76c3030f5153ae9d5864329d34e14a73c8fd27d5539632181e6a9c71d64a5354e1a952508c21554df8a321072a6ec03b0caa106aa6dc429283a1852a6cc52f22d14356869852721a9535e45b88e10af15356182942ca8f3024c05b51618e6e1aa234ec67d28f11a6e294852b22c1185634e86150d351a4e47e8692a5a3148496854d380ca5002242c485012d385e70b8e190b815346a54800710e1527602a949ca99f19bc0f254cd8c861a5aa65c685087952eea11943aa90f015ca1a5477a8164eaaa2cc6410d39515632d841aa86b) (q (ReplayFast.packedGroup 6 0x952ad1c3ad262156862e788e8ab3f20e4465488d871a223445183dd06ca0d8c12a82e9111e21e2446c8db111a09541b382e8ab3b234428246d383ee4f72366c6d30d9a18eaa88c3c52a211f0e1ca876d0f85096e12d8baaaac35594397859d2ac2247aacdc34b07d15666164947cab0f17641d585f7101a0f3498887ed0fde1b44ac342ed87560bb2acbc6f10fc556562ec8b48ab2717643ea489191221f82ac8c5db2add563e2fb880d0c25563642b803d014e03cc012558b82e2184a97ec39525fa1f0a176c5d905d9096e12d9589833e330aac3c68302350bb640b956a84b755ec1769577073a55540bd825b2a810bb61768d04ab0b0d5c03e8174ab070f241ce880f07de560698185e704ce4c42abfc1cf0601554e1ce82bb2aa555f6277855485db0bb4abdc1a119f955e62f985850c250bb6176957783262d1a176d56d05da33ce1ab92f285db0bb440e881b0fe64ab42f883c319fe33cc6818c490d7e0ab4abac6f12ac955ce03e8230aae3161421b81390ab1551e311954685db55b417685db06270fc40b8956e85db176c1ce9541255a0a8416482bb04ce0c4c9888cff1a061fd4176556f8bea184a189c2a119fe206c3f98d0305db17c41e18c49018a1bc43f1894d11060a241ae937119e5096e1ce87b5079217dc40a825b0fda0fb43b080e905da0c4c16f556d83322bc2ab5c6d7262155a64a088c90c09559e0379324aacb4bfc3f155639b020534700556191861262aafd37f0f0555763c88d32a5fb4bf4174555b86fa09baaacc3e92aaf0ddc1375555879220541f74b598d8a2d62aa9c3c707dd55461e3829aaa9f1e443f0554d8be65532a90d521092555362be861291b323644a748a191422502aa5c5232a930114a2a55478c621b82959c3c5068a4acaaa2c51b0dd5550e0f58294aa83176c985553f8bb6061a86cc3c5069a0fb2795d0d92a7e017402d8f2aaa7f43647ae80591e654366026804f00a243629c9c04f089219e403d9393085554f63279514a9a705849ed446988d2534a55ad1a505ce2ad2a9dc6530caa492aa75c0e702ca00f4a755539807a04640bd81850b814b0e03392c2aa6f19e40f254d981d20b7a860c06929b10da6144888306d1014e02984c9218154d62fb87eca7374e6ca0a54e18a4a0c0ca7055338cc611ac498553190822414a97c66f0d3154b6337937caa5718c43c15529960e2c243fa8b0aaa4712ac41752a1913221d412a50c1a5424302267c663099d546639c8146a9cf193ca8c54df88ee1aa2a34c43f0d5151063ae82de86870f5c1a15399807a510294cc8d70a614a2e020841888b31164a6f524d8c8a5452121c243071144a6016807aa0771c5c30a4fc38c6218843c144cf808e107204dc3f9036e013401488ff11fa24144309385108223ac215807b0242026c416405380a6133c81d453f8972039629f85390b81014e072929900a63f0c894843f08a61144945924d254b0104a345129a54243048949522a543014c06a8fc2a53b0a04a675223a73202d28f5c457126144a601e80531f86539c94e80531f86014407292990cd244a4214516d8a3220ba894c08f00a63f0c028929d01ca4a6433488bb1172210c482916d00f603840ac814d035e06c40ad91eb244644a4945806701ce24b495086410d2e1c7c952861107ce28ac5168024a2db039494c80531f8600ac016916d249a198c2558931083e11ac290928b12464a82a93c4c70b8103960298fc301ca03848f555258caa11b449852d1808a4b42498c0411261548646388e4aa371934a8a41318caa04c2a0dc6732835469617391a4a6ab194c35440e580a63f0c07280db207549c6327840ea34b19340e54ab5a6aa0cfa072c22124462ad494e820b234a19cc0298fc3009e085c8b6802b2a36079414090c1098649c4072942eaa37014c7e1802b10e2210403d80e52a3649c2072c0531f86039422280412499546e0298fc30986539e06a90c0956b014c0ac8fc2899f014c06d8fc28263116c20d40e580a63f0c21f84450261014e07284cf00a649c40328035156a488c0b984670115014e55a922300a619b4a734053956a488c02994e7844a4a62029c4cf006a039423c805308864934a34c4ab0a321062029c0e500a647aca8d946900c6469402f90c1293a4b3447e847910e222e40248ab5244605cc21586970a4a1caca738590a8d3133c01a80e5156a488c0b994690115133e55a9223041a469402991eb2a4244a402c8225253219bc10c916d207600bc12388eb10be4b34a1b90c103ca09f42675521a0762ad4911805323d60864112820d22da4a648d286450cde545442f92cd293a430407284792a42548aa60c169270152de0c48b8c95c352dc2144ab5a982469455a86790ce62b849384ab5956a5492a8ac02f048e4e0a55ac0e5156a45b4326864f2a292ad655a821d25315496a6083312a4a44a419594c1234a0c14072816f029e2ba2a92cab52532014c8f594c1234a03940b493fb24e20174a9290c1286e21ac4309527249a08748b68033039600dc07382e105ce045c28d92a0aa4f2ad494c943901c9549655a929901ca4fec938847d29824694a90c05d00c203940b4805323d6022c0138039006a45b481d82472706217c966938528760c0c9fa94d58a4a10b2990c059060a52a255ac05323d653048d280e50cde4c849388467156a) (ReplayFast.packedGroup 6 0x2c7c0c98b5e936b16b42df80a5007612dc1b8838304e626144ca8e4302fe26d40e48863121a245c06980cd1b9926d601d817f1c2612445f0827f019a36fa4cacdb101ba262601b8d7a930b010c0524981a9060792052c371070609cc2df817d06f216b40bf898113d206f40e29349132a009425b8401130a029412595db1b6236746d08d912bb20a5c38e827d1b52281410e86a71a9611144ff40a58b5a16fc25b838302f60de46d68edf2bba0a5c71f827d140202944c4498586e20e0c13989e902fe05f40de80250c4a07740bd8379136a261495a819513c927a64c08371070609cc0be837902fe27a47218dc3052e06fc4fb80249b87390caeb8e350b7e05f42da817f1b8606fc012840109a5390e72195d51b59390e123824b1c41370e6e1827f04f6390a6e1c5bf0b6a16b42dd8dc304fa4cfa71ac17f019927a64c08371070609cc2df817d06f216b40bf8e611b2a399470589e9049a12dc1ff8025037e0a5c71795d7050203346e3498186e20e0c13985bf02fa16b40bf89811cc236544ca8e0b049a27a425b83ff004a06fc71784c10392395442f867900ba4b340f289b3099203146e349e99c1609340be817f13d2124472883ff004a06fc313841b08de11b411549959b2a39841b8838304e616fc0be817b0b5a05fc0de9349004a12dc728849113d6027c4ca498186e20e0c13985bf02fa0de42d6817f280a51742648295130206f49a48025096e100471a8d911b1636746d08055286a110c2228da9043a352a71ac24b1c6a575a4c0c37906e20e0c139940509920a54a2e85bf02fa16b40bf95e104962604aeb802507fe12dc71ac9e9092238d413d8dccabc336446c58d8d04f60924aeb498186f20dc41c18273280a132414a945d0496575c4c084d92bc126060bd824b130202844f455e1855a27c24f4c17d02fe27a44f58024a8bb36b426480d31bad50162df817d0b5a05fc0df802507fe12dca028dad28ba3884aeec20301ba35daa2ec17b048e5772a02c5ad0b7e0ffc25b84012bb6092432489eb2bc236746d08033280a36a4393866d0886517447554058b5a16fc1ff84b7049227acaf08d9d006610046d086490d0e0dc439c89f30d7e27e43ec820f26aa3664108843f08ee4e0c6a58da510ce01440af9404abc30ffc01784912bc23a4c10880dd1acd5786124840107fe3a2c32487270cda23acaefc86111fe1a52aedc40107fe05ecaed824b2bbb27ac0508984abb705f40bd8d9d1b4236343238203040a352c6d4802d08a20144393866d0d2e23fc482930f1082104403d84fd0296044aaeccdb11b5a18fc1b8838304e636540be837902fe364414b827d2bae09246c681bd269200946ce84011b420174221936eabaf05f40bf89e313be0092aeac2491b1957362618da0ab8710142008554ab6b196c32c8522ab4700f4981559585fe4aa2ac4c23d05351dee3bb877b0c7555ee315861f0f0509662db85b10aad094e12c835d04a552d62fc94b509a555de24184b6a8931cd4a24556d875a1f52a64c53b0b814cae2f395a2a5e317f43f652a98cc2077267cc34f03e2089a67ac5f9086e134a14ec71305330a741bb829891d31714ab488e898d7137c410481183d60caa382c8110e0a31aa678c79f2b99328e0f594c9052d326e09c817498f3195c0ee4c6b879e1fba604cc0719f21b0c6784b49875a4c0c25883f284b7096cac48baa968f0f2440a95d2968b1764ae1425b9756096cada957a927b08cc15292a8910b0b2ca18425b9756096cabd430d878e4bc212dd56d1756096cac5957684b7341412d8bab2ada302418688850fea24f41cf81012a82544404c83970d8233dc2e587c5127e21ecad282bf189124f6abb8baa910b2cdc442893c966f0e8440d90d8927b064c5a44885873e31e486c430d9756096cab68c090e2e0c340c982b3166e0e7c08085db2a82326c04c80ff18d6221449e8ca285130314ad2828910fe21d249ec81b189612c4ae2488587221b043fa85cb0eda1f1449e893f111e21ec49d95a506ce30cc17483c706622212186cbab061a1bc40c9956d18922d1c440c3c716890c3612d8bab2ada0c3444087f30fea064c67a8d03074255bc62483c7262b05c41f64cf58bb65652625c3a12621220660482b30be20f0c0c995650d721b04361931511020e7c9954881ab86312c2fa8881078e05c41f68c799036340a5a2c39f25e1221615f83e8910317c41e186130fe6206cae59565129a1b0441a8cf4861b2eac2f883c30f62096cab68c0902f20a9c11995d52bae4aec1448881110a220c0c9885d129a2d140c787e5061a03fc418839118f1575e0628baaabab08cc1538585018a17cc2f883c305122214441885d129a063cae587e5023a1fcc3c486130b4e155a95dc5f107861e4495d558b8bb60e7c1e488150bee562c1f655d387360d4c1f655d1a9165024193559dab3a24f2ae7c6f12b95573609d8328ab970f0c2f887e299eb1fcc26b872f0d8633d2ae4c5f70c25571e2448096ab8b206c3ea93112a571964a9586e4aadb55b45d555c390364c42ae0c0e509a556fe2e787c4ab7b03acaddc75f09f556e63b094d8ab6f0e6c1f652bb825a1f9495d818eab6b137c67f55b38bfa4db2aa6c5d52a9956c60f58296ab5f0e7c1f655ad90320b2c1f855ab8cc219743ec55a9857e0fbaad3c3c705860fbaad2c233054e)))) (q (q (ReplayFast.packedGroup 6 0x192c01883f706e20dfc6ab8301036e091c173951517e6217c43388f7115e1da42094bdd9afe0dc41bf8205041e355c6b18301048e0b9c5ee4e2f87060de4712c297131338d44c44ded9ace35ec1c183791bda081414b82051ab609f40de80430e8605f40bf80252bae0acc5024ded9af61d0c3288d571c4a37b471787431aae091c1078e5d1233358c1b883791b0e0fac39189189cbb358c6ab837106fe1f246bf830105ce2fc2717cd57048e35ec1c1817b06f2356c14b827d01422c7a712cd570cce1a0433f8d5b1ad609f402e953d1c274b3c0f24dedaa7a193c0188867115e51a42074dc39b8611242228e8e9b873a2c2278ea89b7f02746d480dd1ae536c6021959494031c544ffc4c9052926564ca8dbf0139265604e89951a95259e0e8802492cb02941c1817d06e205fc4ff8a0112ce4d24136896492cf13046c684510896259a6c6cd6b0886359a500c9ff013a363422580dd140136366c6809d1a9635ec6ab87210cd21914aef924c9b1b27fc04e817d02fe4d246c68d4b1ace110c6b584c3131136360bf817d2692027422880dd1b3927fe04e89ff1b1a037404e8db102fe05f49a48d9d013a19a4a4d8dc311fa36849c2944c9b1b02744ff8d8d0e4237b46d8cdbf1b61259632d89649b7f13246df4ded813a03744ff4d8d813a27fc06e8d8d0c8a370c6d0866d00a22b826e6c6310dd1370e261809d1b7f035c06e8d8a9b33137412d49ff813a037c6a549bf80ba4dba4b3c4c11d152596254944892c30144215495782fa05ec021811290d30bfc08c409d9b2a27fc6df809d10d225560de81bf045121a66cc809d12aa39341b8837907d221a24aacdbf1cba3664052825b089a370c74d486982ba05f40bf808910d2021c012486982f6256c4af819512c902766cc8dbf1cba029404e8e131d36096c04480a51b7e39746cc8e131d36096c2af817d02fe21a41ff840108fd21a601281bd037e08aa04ecd991b7e3974052817d013a050409f8303062e0c6c71788691b9a50d40f3804f1c4921a62dd855f1d364fcc12d409d9b3205f40bf8e1310d20ffc04e8025037e38ba434c55f023f05f40bd85ad0b76044ca7c8110813b37b402c8dbf1cba19bc0528d991c263a6c6ca838302fa0dc40bd817f07fe4d24012826d1c1600bc322809d023e05546af845d10d2395208fc961013e255a04ec059037205ec4b38955131a279c4df809d023e048ca684e9b887e11347288e598cb639926e6c453089a357c6e1c03b1ca136666df8e5d1b8636546e680371abe112c6cc4dcd9cb23a6c6e654358c86191472880471c154ffe33586989b8739646df8e5d014a39ac728817f02fa370c0128d950802395472c84431d3627fa6e1c0a51cd639446df8e5d1b2a4ffc2218e550986370a9ffc1bd037e08ac74dc47904b539ae32d846b1ccb12a420d4dbf9b2a05fc0be8e131d3600941ff8e510062100472a86330c6e3994052865107060dc43a18dbf1cb21104a1a826d1c161b94327848d081e22a445892cd270a210ca2e8d5f0642516c7358e4d041e4ffc717545d88f6096aa2dc051280950d62008e5507fe394472c8441006218dc354847b1abe014410d82051c9a38bca029461107639ac966938527fd50160af807a9d37384c73280a51d3636fc72c4e9b9b2a06f4705802f06e20e0c13686351c2639940528651267e1a9c372848d087e06f4705846d08c2394472a864f1d3622a4207533f8ca24a9e3a186a89d3706fc717805d0cf205f49669385294210ac6f6852502920c0ca1d4e6582fa05fca2d4e438c521ba2712c0371abd384e01b8dcd9abe036c6ca4dc381a2371a6dfc6510e86537a6c8d43b13d321c445c842c8eab149c9c940a5814a1d546ca89e91b2239426dac7190d29366672a84c3019e371a6c8c03b13fd27a63aa8d951cc202944f4824d1c1600e44ffc0db1abd27a62d685bf080e12dc3aa8d951cc212441b8838304e6303a3aac0a50eaa27a401b8d7693d31d5406e8dac936b130c6eb4995899226260698d4e8eab02943aa80df006e352a3aac0dd0eaa13244ff49858cf6546248cc3d717fd243e48788af081d1d563aa80a5004e24644c48985049219249c1885f122226546bd803b1d35265613c838306f21ab438e86f50ce2265401d932d1d1526561c18379265a35aa4c4c38304f20de414d8989132a1ab438e89b51a96245c484932d1222514c6b549b58072037c6c649959af600e471249898c8e009c124938310be218c488890d13121ab438e86f5122e19c4ae6488990c222224c2c985008e00ec6ab49859ace00e470949198eaa029401389191c862614324938310be24441c1837904f203746d8932d0d5a1c7437a86711b4124661c183790eaa0a6c13c817d02fe4d2406e8db1132a4cb4356871d1b4219c402886f5085222e448c49959b3a1114ae6498581ba36323aac755136a05fc0698985019a353a4c2c0dd0eab26d41b8838304e602944c289951c8616b42da85bf0b764a9c0138d8d1a9619249c1885f259a1d546c8804f28351d56356871d1b1a1924013938310c223fc42f81b7001e00441b8837f13d236a4340820f1b3201146ce83f71b7e23dc3aa863b0ca61a8c6da830105ce2fba6dfc6711403368426189ff81ae362a4f4c6690d2e11440228d9c936b0dc41c18273014a26144ca8e43136a05ec71a8d8b04fe) (q (ReplayFast.packedGroup 6 0x262a4abc4b1276921a60bd899d032627221c1ca81051b26940cb89d2814b05f40bf8e5c813726341468d7708c63ac423d8ed101363a5c0528e210c9e10fca48898d051a35dc2318eb108f63b4404d8e97014a38843278033087e05f40bd841109fa00dc08c82e122c10a361468eb100a2026c74b80a51c4200cc4c6843f070601ec0a5817b15550e0e4c683831d8611dc768828d1d6219b4028809b10d23a5a1c1c28d1d62014404d8e97014a3884019898d087e16d42dd855f070637ec2aa815500f6263403a828d0136157c23f8eb11d2e0294710864f006610fc1b885ad107a20ec9879385287e104419094a11dc613f477386710ca61d6434e8edf0efa1f9c9884383931a01d4146809b0abe11fc06a8dd700ce0e0c1468eb100a2263421f820b1c7e19e496f4383814a26341c1837102f609bc04384d501750a3604d8e97014a3884019898d087e117c761828d12ae26d60ad807a92af0294710898d08c23b4404d8e970c9e00cc21f83870b7e05f42da85bb107a4c3c4308411081e072c47584fd05c254e40518dac851b012c4da40a5931a0a347588461014921a64f3883a851b26344ab8ec308ee02967688869007235dc004803f014a36b404d8e97019e0a346eb495790d2002401f80a5131a00e4210809b0abe085c23f4869837a026c74b898d02fa16d42d685bb02fe21a46bb847908c63b0c7588d4b1dc6148c27f895700fe05840128dfb2b8636fa6a5c98d10d235dc0be817b05fe0224088486981b621a24f3d3851c2521a64c6817b02fe36b426a80b68137352c04d8e21008e26342378d770052115c758805108d63b0c2368ed1087e05f40bd89e700f6210448289231dc6148443449e7808e26342378d7708d63b0c0be817b0296057c08882f51cf9026e022898d08de35dc014846d1da2191422b8eb10cda11ac761843f02f6279c771892311fe026c9ef88611bf6052ca5c81ca93cf26342378d7708da3b4432284571d6205f40bd85210226052c9ef498d931a279c74b825b1b2a375c035805f1d6235dc22584491da250e47614d9593ce3a5c6e380d11b59352e6e38dac93cf096c4c680090032279c6bb8451088a00b47688eb10cfe362c0378e3f1bf636547108d4b0e9e08849aa8e7d1dc6054c1828ab49a9726340358d4b1bad36564c6806b1bae085c6a5c0d71cc1279e4c6800900be01946eb8eb108863b4410e838306e205ec0bf80d11b5a02d4111826e931b36547688d4b1b5a02944c68e97051a03446eb428d82fe130c0668eb1051a19b42218e3f00ba4b7a4c6cd4b1b5a3654768838302fa0dc40bd817f07fe4d2413a8ead004a502c9b78ec3285e13047588447131a027c4f3542f9bae06fc71f838302f60de476f829f0502261c04f89dea6df4dbca3a8d76a8174dbc6bb8d4b014a3ab410f8e7d1b2a3b440bf817d269238841ff8025037e38fc3378dad005e130c71a8eb104f2017496f81e5088e21ac7618861271e4694771536f9b2a3b440bf817d07fe3ab401281bf1c7e19bc6a580a5009e4dbc6eb84c31d62112c96f536f9a96033c6d652df82fe4b7a756c17f1b2a3b4401d8d771a9602946d68ead1d6219b42258051019e375c96fc0cd04f20a34214940b1c7d3ab601d8d771a9636b426180cf1bad352e6ca8ed11b8e3a5c6a580351aee3996228825a9a9736547688e651d62130476f86690802371c74b864302fa05ec0bf80b51b16009426182451c7e06f46eb8e2100aa0a040198d4a9d374b3c9c14e659b2a3b44732825a9b8f01046e34e658896110c6bb8e97006a371e25593b49b3b0e0c1b8817b02fe02dc05d803f04dd36566ce8d951aed36766e38d9c9c2711142144dc79b8e549474b802d070605f41b8817b02fe00f4709826f037a08140e780251c7e0444200804f02963ac4222942e9c2705ec0bf80b49b8f371c15c93cf01aa375a6e3c17b02fe36a601e80b49b3b36b46ca80db1aed36561c1837102f605fc10e8223010e09bc01a80b49b1705f40bf81bf00e200926a5ce1327052f8631f869684cb05f40bd82648d5712445f0411f82aa14a49c9409d810e02746ca80db01a2357c02f8dc6813b038406f80d91a96017c6c540878d560274044837102f60de404383e91545021e05286ab1c5e027423c8089010e047a04ec09d01be027412d8d9d1c6a36a26cec0a50d5638bc1c183791cca0a6c14b84c31b39399605286ab1c5e0e0c1bc84c909820a546cec2111b3936a606c8d8a9b4305ec5514d9d9b3a36a42218da092e339944b88443089a3aa2732ce8b1d26111c747497192e23ab272ec6250c4e0092717c65b007611bc7324e2589920a5a6dfc52914c1265627f8a6892e3110475f496782fa05fc1ff803b004925964b8899f0322272a48cc26d0dc91aae4b28dbf1c4a0e0c4ca83710d5609b448c81bd02fa05fc20089669c4b0dc41c186ab04da26541bc8e35040a0a5a6f6c37106f20fa248cc5bf0b6a134a355c0a512321aac070809c97bb1d0c4c4c6510dca18a435449198e86194425486e50c52051a355c9951a9602741c183791c4a02744ca80a50ca21d0c6a58ded0dce1b8c3558bdd1af62624107817f02fa029432886e30c6a18cc01286311a9602741028d57048e246496f810f0efd2f766b38d7b07060de47178e5d1a9e0a6c13f8bdc9cbb12342618d6b0ce2083c1028d631afe) (ReplayFast.packedGroup 6 0xccc64356878eb21e92ad4c3c72b5157ce1e695f2ad0b114434c53998cfe18ea9a8c03d26a24e62127c391049d31863ac957b0f490ee61dc8c37077a3182b40d68128d15a0e05d8ff6ad030df4a48485585b25242428c4f309e20b7a127c85110aa226443d824eacff0a5c1b783e8849f0d9c171824e85171fd43789226850f0a2c1b28286acfb195c1385413827617e4a0955e18ca61dfa19dc89706751dce6598d3f0f2234c23b7c7132bc11c3e3b986170edd1c26384870eacf719140e5567989a610bc2745677871a0952b3ac6b109a559ce0048112ace3004c00480b8acdf007c00880b48f1b1e34580566d892e2284ad0566b92221bd2b34c5f925b5343e3628d0eaccf12c43734bbf824e048c5df56658c6218a43d4563f8d8258fab31c6590dc5598634587a8acbf08f4ae3565d8bf61fc2b2dd1b1226e09347fb56598cba1b8ab2bc1ef053159563c887e4a8871ee4a2156538e161c4431d56518c521b8ab27d6310531593605d95c6abc357842695581ab0233829a3c5dd268d592e17c94dcac931d6497b877cac8f13dc2e0564581461b0c2e49560ac87077c192563dab424fb4b1e56419186233c24a85a10a0158fe1cb825527da1f1ab1ec0a30d8a094ab1dc2290462018c994550daa1a0e22b1cc03702250c2e1e0887f061558de033813eac5b0f24b1656358d024ca2b19d3cf00124f8a65bc6890f490ee61dc83c1196d1b561e486d4ac631a2c3d2562f877e0f045e7562d90261b52af3c0a704ce579c012562b846e0ae41375561855a0f043789560ac534f3c00493b6ac4f179c98182670fb1589602f806305291b4e09b86d2ac47555c1f556218d0e1c52820d05b06124102b0fc2290e820fc2b0ec6cd2bc618eab0dc791024e3cfab0cc2d30649585e7ba8f790f7a3dc2b0ac5a50b52134a0edc3a303b5584e030813eac2300d404541db83b6194c180560f8cfa1e92b06c00b0199582e27d85c0ac130bbc1c456079e461ef478f5605806a09b2b01c3c907d9580603380bca89b076ca2655ff8cf61c52afec2c5256957ee16283f0abf3476c8eb871923b157de21f8698abeb08c4114806303f94b662f6954299fb02b4136478f8aca4b623c6ccfd0ade3482349c78d0f1e23dc3495581ab0234f2af9c79f0fe108fe11f95e2abe34b6c08d470386ee09d236ac7032bd10fce36a83f2abdf04e42198558abdb102424b430b86160a12128c6c104660942af5c1cf045157a62fe87eea947032ca5155e78452018c1184c5ba79e00249e140f981f204240124afb85520ad462d4ab795f604b455b4cab86fa0dbc1804ae795ce32ac0928b8eabcb172c3e34a7f85ae1d9253eca7d14fe18ea606c6c11819578e24386b6abc31ed49b085c10d121d7c2a487a8abbb061c01e80b8abb7061caecc03d2785575e0e7822aa63f0f3c98f55d598ba03145e555cd8c46187c3d455c3921a218a175c3a305d556fe020841eab2f4b3c0e555958ebe18eaac7c5fd0fd50bae13782eb071156064018d38aaff172c36087c48e1f1c3c31d54b98bc252e2ab6c4f10a45556e376872eaa9f0ea40598272a57f1afc95f93498d7e56fa37dc6fb0dfe18ea37ec6fd0e0218ea911c04724454b961e392e485571ff4155436188860d826a5c67926911d1e3a38d4a97c319bc5f05405809e5012a2dc44928b545863279160a9cb1134a72541f8886507a097c059025d550e1e095969dbf19049ff4e1380a2384a678c3cd19e133e603e8cf89b1b3b7c6c6553b87565602a9bc3a32afd4a76027929ca86f0154a1b54df8572537aa4dc5f1293551de1de9476a4e300cc938550980ba54daa7cc6512a751f0e2e587c2a87f113ca1f54d380c2534aa73c5d92b1d1166022845891e7016c479542f8e3a19c413f86ad0de9229e0bd88a68967197425942f185e250ba9dac65f2769362e2008d8a968b0e845a254dd8bce55b2a04c47529b94fa603894088db3011c9f446cf8f6605ec1d687d90db21b3c2e084f50c75537e1e7870f29a307bc97d54cfa67622cc13654bf830e568c05c54b9830e023c991549b87861f82a48c1eb27b951de2f6954e9b4f1a242a4843c9b4b369c6d285c086174ae43f187df0b3e0c2c44c52e585864b941f554698796550a155c3b70de20aacab2545d86fa0db40e7826ea89b0e8caad8300a883149c82548e580d207f2259c03f04d60772251c4a3096617021b0c02d0c864f7c336864327d600b447f88fd261e4e14208856512c10d7e1b0835f11c950d6015864527bd50be0749440a82f013ca67540ba61e2184a7353b5808a54229d6c5dd0906156a9b7c06101ce05840a25349a942508c990533f824a049c5c94dc782fa05fc6e352df8a861e9a96bc659282d3b9e3e48ee38c22207a76fc44b08a23a2a768d4bf03c93b0e27f8cf69d630c140f34ead89521b8274bc18916dd39f604581730451398619493189bf701746fd4e5d80ba4b5a72cc0330c9e4e0a710c0192759255e04d8e2112ad38fe2368e589c43002401e80869bf719e4a3b4dd78cfe4cfa6e3c1bd007e00926dfc643081d36b622b8e589b2b115c6bbc4a92675352e3e48a2d87ce20824f3c30f139714ac6574927924e1dc2132c04504c9255e4ab809c933f272c0ca81a3133d272e4c58197145926760bd899c835b26f44bf81ad139526764c689bd035225fa4c6c193033e))) (q (ReplayFast.packedGroup 6 0x2d72aead0f724320c3c8c055bf8bfe4daaadbc1a105af06ac58d42d585aa0b5a6e6c6231b990b5e1c082d72c1554060de9500ab4b106c007863aab2b0b4c1e68324ab03189c31a86e89c87187c721550d801600240665501837e089aa21c65b082d4bc632d95be8f330f343cc96ac980b124460252d592021a52950cd9d010d476e02c8eb099ef10f431584fa8adb15b42b88cf6a01b24f45da4cfd89de156c25c855499530d54af54c6f84fe09ec8cd4c378502476a5fbc62b0c3e1df25dfcbc30ac22eea5d8cffb049a44f25c7c0ff0b252e168ba830521cd2dde2e385c50b86342a5b2c5b709a52cae2f7812d031d2bee31b86250f0521dead288772a852b9e5b28191159122ee21a855c8f3b550c97a93488e1b4bd43e24707826e07dc195425182f62dda127c251054224e4127931b15f60e7ca804251970a24e49de80ff11762e143ce93bd12720944a6e932b0cb205ec12785fd0bce4c6cb448ae70fd61c1c3868b2b171e5754a6e932b0cb241dc080816302e21e0c821906d0eb614ac2ab8d30971f57548334b2b899a4dfc2cf4ae7a77a19643ac81010f05094645d8b852b024ef43ce824f263624e407f8b2b23e604046908ce1190e317469e825119511e7612785fd127205ec3da83cd0fda1fbc3ce870715ce0eb42f392e92be12b9e127931b170a22ecac08ae72baa41e2573c24f0bfa0f34b4a4ab7956e2b9a5c2c8bb12720e7ca80824e96ef179caf848bb96ee24e445d824f2a764c6c1664b77927222eca6e932b075a093c3da83c907da0afc16283ad02f60d2c98182f12a1923961e4830a9177093c98d88bb16ee0b3412785fd12724ab412787eb0dda23925bbc8bb049e0f2497848bb91764c6c1274b418cc21dfa45dd36b11760d5c59cc59919c12cae08086ea91774dac49c80ff2baa093c49c8b2b059a22ec59c824f12722cacac090892d120f34af448bb9272093c59582cd11762ce637692ad11cb560469c8ce11a7a5b1c68848bb849e17f449c936b16565604166814b0fde0f344729689230a4ab426184e9241e10fc044805d27563e2445d80db1086403403d82610056454a599c5e1030d2cae1cf96028b3f0b3c2cf863a962f18ec00881dc95eb017cb06808a81db03b41c44ad790ea58da55bcbbf156d223e38f871b21650c7e0e88cfc81db0c7c076487987925a2a43ac01b002a03323f2d2db2b2a17022cfce21003e03321dcc5fd09824db21c9c229044e022435440ed81da0da63b082de849f34fc2cc824e85d3032c14c428987260a22127c24f19c10a262e68180849f4dac127828586ae57ea127c24f07424dac86c893902f6537499593030cb20bc414283c7288612c43724285a6d60d5c12783a126d643641dc89392606026499586b929ba1d9c07f8d3907e20a841448c87183a31741c882d10f621bc411995a506d221d443c859f257221fc44787e5050a0c1c174428997ee30dc6378b8f0de208cc1c8828892732d540c98bca86d308cc168839106d2034495048a586ae0fb2127c599049e338242ac6590f0916660cf8bca826704cc42a42e385c606a40cf8b1685c72d040c98b9e85172294a3b4251871e0ccc3e192d52711093e69e8251049e554c69c834b07720b8c95683570fea2b5c14586f1055a173c35f956126e21cbc068835d25890b8e1ab93b885172ec40cc8af484a357ec127d36b06ae34f49b58d390fea093c5b281930be22c8c1cf810107da304c1e38be32a86252495e87c301fe2fb2127d36b1a72094412782e3078e574c1f68b85073e0a2a171c3970fea0fc415082e3127203fc63742e3872e1fd459582e31672064c5c7424f84a234e41cb87f507e20a849b582bf0772093c080859912730b8c62e4599971e30dcb4f80c51271093e1cb87f5049e0b8c5954251a6d60f1486c95d3073e09445c2828b83262cca128d36b21b20e7c69c86c10fea0fc415082bf16560f041458251123e1662595cb7703262caa127c6c107721ec459c8c37013e174c119824f05152b5e5bb819915ad0c2e1a895b685c71bc43d886c104660c2c48e872e85171fd414582e324495b3609c805f02e9093e0bb824f030159561de9654a2ff0a048bf56cb87160ba2a46c1b9291a078ab64c26705995b1e1c79370ad8b3db47b784471ed55b0e2f0855aad8359c4b08538b8d124e2ab5fc4b926fd5af61ab95ac906308cc1c88830995332d43b68ca8ad7711e4a3a47c7872a1f1ab5cc61f0cba58eab5bc6612c755ad61198c1cacf317e4b3c568f8016006c08b5301ab46045a687c3c506960fb22ccc6f10e5d09463608397257a09442cc87c485c74c04357968e84a308cc1cb87af11b620c41718250981b30346898c1f0d8634ea606cd0f0d7e3032687cd0f183502c60e880b0ad670eac1c4569589921fba57dcafb2d2a30fab58c65f0f05590e13686af0cba1b82167c01d002e0332141c367059e590c14140b1816209b2b57c76309ee0b7ab44cce12d1232cab56c2db064d5aae15c81eb07964bea27cc4f90ec95aa625792daad4f1edc16e8388ad4b006c00680b6ad47006c05b52fd8eda172c97e56a1903e554ab4fccb50f8632a2acdc3c52b3559562f69654ad3b1bc495d569b8c9221849c1569989921d4ab4bc39526915a5657d82ad19bd5a4e01a80b6ad231afcab0568f8c3e1c52b46c66f29515a2e1ce83eead13) (q (ReplayFast.packedGroup 6 0x36b6623820315a64e146d684291c7136b6101821900720dec1c08dad064e3894030936f02c210c40454e2587020dec10182191b5a0c9c20080390f721edc2d585b9037a30cc31d866103ae4dbc0b080e70a8a53fa623cc471b5a311c0008203042a0864569845d08e623fc98792cd1c4a0174b87933327ea09f4a77c4c91d694fd602e93f506e60dec0f1830307d20f54a77815d1d56151c9b75333870a1edc1bd87b504f20a5c0f18683060630cc3d68e8d0a8e190c2088eab09fa505475b816126653896101821515a64e141c2837b1c72015c6e28e251c725c4c02b8dc500c221d4b868140ae27022412d54ef987a022456a4c478406085410c8ad308ba4e1462394eeae1f527402e8dd0a9df4fd41c0837b064e0dcc1f483d529de38e49b7970d8a4a4e1aa77c05d1d720c1c64a53f59cea01747194c4788c6096a22ed2cd06f60e047188e4f0cde53ec6f78c4711fe4c3ca7783271cda0c1c9d7943b00aa395c6e4845d08ce15140b493f488bb396cb868e5308ba3282b86c00100720014a0a84fd1cd20bfc0b093d0a9df4b3472794fb1bde4e149d58e571b5b118ca454ad3842a080c10e88fd15a6397c7188c478cde1a64a1086431cc638bc7294ad391fa22a410c8215040608741bd838108e639ec71e8ad31d5e0174623878911ea4ebc1938df910e222e49d4852526dd311e10e8203042a086447e847311522b4c7578c471bf638f2623c21d1db22b4c75782031c7a1edc3da827d1daa50b4181894498671ee43db81bd07fe198c31d4ad3843a080c71e8219042a1ee41c285bd070e16cc1bd85ab0b7206f42008dad1d2a2b4c76c938b065a18f433081d31d82148c76b84ff282a1034018848d1b56500c23182951baa09ec6234ad3843a080c10a82191b5a3a541fb84011c7a39ec3dc87b706f60e040de87890cee0c1c1938c330c7618f432e86611da63b5c3ab94591daa2b4ca43c27b09a23752569ce3d060e19dc032838506f6078c43788e70f2a1494a65936f09a202242338df9052a2b4c0ab8ec0a8b309f4356948c986738f4183838506f61a1414b8ed504fa30cc2188467186a3b04295936f1bf136b62008e3d1cf61ee41c285bd0f6e0e1c2d9837b0b560e040de866308ba4e2c31d8ed9064e1a1418382971daa09f4619447380721ee43db81bd08e61004a2c86630c76199c342933726ba36b4770545988021ee43db81bd28b218ec333868529de4d7474e54598cba1984a43866f1c82391c3939458a90f4cdca558ee488e70e141bd970d08e627fcb88970f1cea38cc26494871b955c46336866f1c715c3e3dc87b52e1e1a0c81d8714ae1f52ac99b87b52e1e5c4475080531de65334a96872b1d962cac77c5711860e54bc321942d1d195c3e71c96f11c6d11ce01c87b90f6e06f41ff86630c76199c3418473266e38bc720447388e65c3c99b971128c238bc75957119c5e014ab87ce8527fe18fcb844473a66e52acb838473271e106c2548ee4ae1b5c349ae8eb4ae1b19b49ae93371dc25bc4b85ce2f1d395c267178e7eae0f38bc76257059d5e3a542228d74ae07190c3208e9eae0319e4a1b96ffa59e3962adac3a12b69222644482b6adfb09249c156fbadf6110c2239010adf7403c226901cadf309247f656f78c160392b78c64308864faa3b8c4ff0c961dc2177c2ef29b15bbe02d852f08593b463378ed0a68b4fa425c855a924b0e7416483ee912b120c9a2461badde5bc47d34619860a0cfc449861b259a186230dc89511262494966861aadeb0dfc1bc8324ade713249485379a6f250ea8f0d1e123aa11048e356f1a46a113c93156efadde3ecc2229240addf11042248f98a72b017413e941b272a0adab76d2cf11d95bae02f808aa75319e49d4490f892200c44878916add3483c22092028c371dc430d93208e1f00cc27f82e70e1e46929d3d3a703955b9e9c2842c90a73dfc0a88f2e8303214c0c056e59ed211047b54f53a91605d2683cf550f7a3d4a60acc150d8a341ab71c5f32af959ce00a9672ac470e74b1156e187365a7c1f6470fa74e1c3a3e9c3a10fa556d640d87d4a92f56d437087b9292d5b7e1d0881b07dd5a9e162839d2a210ac615883dcacbf0e8440c83f2ac4f0ccc1ee561d901e4dd29e3c7b104664f1caa155d18f861db4ace545bac3a114422591b89dcf0eacb134b2b8e8a3b9a27cc02b28b50eee1dd8b2a82670d3c09940c98192597a16ec2dd09f108fe385823e9267017449946cf8bce1b3aae2c5d92b89513603795d0a15705f4b53495b92b625fc0d3895e92b7065c0ce895aa0bf194ca264c6f8a8a5b5261bcc3720be42ac13e906c986f31bc61b9174adbb0dac1944a618ace15ac53056db80da4f6ab6cc0ff2b6d5b5e1e8838896cb17e42aa45af8b5e2d92b6ac06f08792f16346863a977b2f142b08bbca5e312d497856d384821adab0ed1bd088a472a11dc63b04765872b68d60b2c1b3e34b068fa8ad9f3dbc7b484431ed55b1e30f843cad5b0e9c3ec569f86ea0dac1805467a8ce134ab4ac01b001a02e2b45c0eb02255a260de9688ab87179c3ec44258a4e1092363d5c30d8d582eb059237088a4962b44c1c104dd58deb058f8d2c1b110c7cd560b8896114491455fb82765862af8c5e72606023ca5f55eb8ca6195c18043bd8caa1072188c3bd062122463c88cda8623224418852aba556) (ReplayFast.packedGroup 6 0x38e49fa8eb499630e141bd82970f6a5c546f58e45061214bc61d8cb10de232b2b8ad3af060e21c445c96ef1bfe30ec13e8deea9df0e141bd829707020c947278e331be239d4740830f0a5e53bab89c30714795c3675284451b1128f63d987b5192a32f43fc8cbe823f06f41c0837b064a1174117865708e61ee43db8c330c7608bc08f840107020dec1928477147a53d4b86970f9b0a3ae42228ea0ae1b288c183830f1be153d66ae8e39088a38daa5bc307144530e61b9837b0f661ed41f48820943338cc6f88e7511ea3a1208fc40107020dec1928a191aca38cc6f88e791cea047c7394a198b6616e4200855d187237ac71c8e3b1c92149c1848a18987310044e58c391c0637dca308df498730c14511411f805a047a51ec5b30b7210042ae838106f60c943da8a17147a29343c88e851c920c1470149cb904a35c475584451d2120964128d6908923a32412c441089e35b2239c7b70f6a583a22ec7b706f61ed41c08203042a086422e847318720c944128cb713960e041bd83250b661ed42dc85550f4d51fe73c84471ce9272e21f832d1b7a0e041bd83251396110c6f98e371ce60c147298e37070a1edc1bd87b5128a0a5c9998e9c93975c441c0837b064a39d472b8e391bea3a34a7d8643259a23f44e586949c4b146c3be49cb8f6e1cac3908ebd278a3ad2412cc3908e6117421f8219042a080c1b9837b0f661ed47129711139636f4a3f8e751cae38e46fa8e8d29f6190c96688fd0d2a1c5c3958ebd0c220fa4412547f888651fa6dec519099d272e2d985b90aba5c441c0837b064a30c46de8eab1cea38e46fa8eb9060a272a712c203043230e4239845d087e085401c85b30b7201947128557087a187c1c0837b064a10fc1b983e9098653d4a3f844d1c76396c73c8ecb1bee374c1ea8307296d53d61b985ab083624c426b818705c553be13e8c34a8ff37cc71b8e731ca653ec182947ea90f198c22c4e2580ca117421f9474988f067c0c98b4285c74eec1714c3988ba10fc01c94c108ba10fc712948b08e6086410a8203290e30e438b8c471c7619bc26094ee988f0e041bd832706e611347508e371ce6394c1838c46987353d422684c1187153d61c0837b064e38ec72d8e791d960c1c65c872109823b1a61cc38506f60a5c1c083271d4238dc7398e531d3a0c1c390827d187153be71d8e5b1cf23b2c7638e91060e09f4321890703c5521e1c2821504060dec7128c330d0a0a5c22e843f0072198c20d821908e608741b984c31c5e24c41f48273288a15dc6cb80d11b9115de3d987b5104215dc151cc2118c60a8c673544589ca1eac3a953f5860e4cce13e8c3a9c4b08541bd8039043211742398e25087e198c20d83730b561ecc3da893107d2061c9dd84d909ae20841274e25887e53046184dbd888e38ec72d8e791d965c1c02e93af0c7e1c9c4834c319862110c2238e9098633aac2268e8c95a71ed43d345778e561c84778447388ba086410a8203043a1ed473d8e3d1cbe11cc757805d0cf215dc6188303060e3b6456986831daa506c43888b929aa1e9a569c7b70f6a30cc56987ac9863397c73d837306f630c4623c3e907aa3252618ce3d1d5e0e141bd8381064e30c434182971daa397c13e8e7b06e60dec1f483d5188530c63db87b518661e8c569ce950a8e11047604577843a080c71e84731d5e085410c8e7b1bf223b4182886f112e397ca228e7a88e7085410e8e5f040638f410c857708e638f473d8df9060a0e041bd8325070a30c4268829715a530c671e8e7b1bf20c141c0837b064a0e146234577843a080c71e82191cf6117421f8215070a0dec1c0948b1db20c9c18385771862311e14a8ad39cbe39ec1b9837b15a530c62bb821d040638f410c8e7b08ba10fca458ed9060e0e041bd8327042a397c1c2837309a20a5c569c3e907aa30c22bbc215043a397c1018e3d08e709f4239445d843a117456985771d5d2b4e22e821d15a6080ca788e3c8aef117410e8ad3259a086473d82031c7a085472f85771bf21edc3da84c31baa09ec02a943703c24ebc333830329de3b622bbc05911da0c14a0d8eaf03c211cea438ed488bb2b4c9c292cd04320854101837b07021174623832508e619bca4e85771b7a0164990941b1b963a0473c94a109a239d26dec7b70b661ed42dc8df11b7a389470184c31bea155402e87ad28361a0c6ff4e259bee0c1ca3093328aef527433785771be236f47128e03060e50ec999c1e31bea09f42688dfe9c4b0cb49d58df48aef19bc990940d1d0a0cb49d58e7488e7080c6238ad3270a37ac23997111c72016c2144473988e080c6f582191c660e041bd8325042a2b4c22e84731206238449485b30b7215dc3448e491c4a38ec2ab852b061253d40448c9c9c4b119c12d45779c4a019420087b90f6e06f4619863b1c6e198472385771c920c243ab87950a4a14ac21e84671c7515de3db87b50f5a0cb429285769c4b1edc3da86670cd636b63d28e488aef38ec27f81570aed311e1018c470cce3894b884c478406085410c8ad308ba4b343db87b5188e36b4a4e94a906064ccc9fa94ff8d1253be2a887aca7eb4e14966941b29520c0ca4e87b70f6a4fd43d6868327563ad29fac525085653bc6e8533395a64b34a0d82192666372c74084d129e239d2999cad3259a506c9c293af1bc63bbc26893ab1d71))))) (q (q (q (ReplayFast.packedGroup 6 0x39ec32b9398909f38cc08f845d1aca213c742867708021a44228822f14321a147408dad299a1c5c38c8e031cfd36b647e92cd253a130c6e54a198c8619dc22e8d6507ee013c0dc87b90f6e1ed40de863b0cba19840eb8e7f1d0628643ab88ff11fa23e496686ad03ca3a0413c8a3d8e7e1c52427c7b70f6a1cf62a886178d121e8a08fc45d0f6e0dec3da8381064a047c10b86171aca38cc73d8df1009e19bc4278e85147a36b4739873d120a4aa44208e7522521a240aa87ad0a8639e239ec7b70f6a533438b8e03128a1cf473f52a98cde013c47e8905259a4e14420943b0856049c8944dad88ba359410b8e7b147a013c3dc85bd070e16cc2d581bd07fe198c9c58e75297a30cc3418e810b6606f41ff85ab0f7216f41c38663271639d4023845d1aca085c73d8a3d0f6e1ecc6d68e831b62073c5a04dad8cde190449186971cf21c647358e7e947b11442258e731cea1a24619484f88ba185c6b28e331be2047c10b8e7b281a4b3447e884f147a114c228844b1cf239cca438e74947b3b7c6d88e8294331edc3d984511dbe2d04741484f823e085c30b8e7b1c6637c4a0692cd11fa19bc22e8d6504c639fc427844b1cea13046da8e80909f18fc7198df1281a4b3447e87890cde286434b84c10e7b1c647404617823e085c22e87b90f6e06f442787891b5a185c71e8df9009e512c0a9886b10e2210451e8e9507ee00b403d9705080224ac17097172552074c39e863aa55319dc0dc92a903ba3b5c31e865d0eae3b4c47c86ad09823b52b8bc03f1b56033ca77c4c31ba928f610b8e3d02a61e24619873d0db20b8449545178a2e1df239ec21704c236ac0678dd5098613243474617823e213c1c0837b064a1cf430b8e03147a37ac72083090e3232e251ec6171c0619ac6d6804f289621c4966884111fa36d46fe815312560b8451e91291d3128f670186d904c2036c6d746178cd636b438b82c7147a185434a843f08a2112c30b863f162e0c1ca25886f11ce1e4c3ee94ef0ea23a92a77c4cf0db20b8449581532e312c5e71b8e391b2a390251ec8fd1206241496688971082512c6f5804d0612054c19f912905c21b6471b473d909e047c6d6838106f60c94a7782c705962c5c6f58e4506121cf451e8e4a962f53bcb8d866b009e512c9f792cd087e114c228844b11fa4ccc34a863d162e0b8449581530e7e37fa58bc7b90f6e06f4b8b86d9162e1a1474e54efae36380cb8e863f1bfa53bc720571d8cd61a5447e92cd2e3a512cb8f8e44ae3b5c7402792eaae3b37ac1848cb8ae3719ac38b8e032e3639046f58e450c7e5c7c34c88fd270a23ccb8e571f88965c762608e38ae371c5c701866b009e4ebc96688fd29de37fc6fe9421089613046fa4e038f721ecc70154ef809e4ebc96688fd10e22104335815312560b84a7792eb00f6036ca10863d004e077413182611b5d53be0a9804f275e21c44209129087e114c22593332e2e1304a438e9ca6673aac7488ec70d0a30ca6d6c21708ba35d46ae8d551b5a53bca078d7d0d0a35b447a9333088e35c2a77d40d259a23f443788e700b20c1c337845d27de1a5421f86170c8619043ca8d691b0214ac26785171ae1503e3dc87b30e2e1c646bc8e0384c659626d6d40d259a23f4337845d0f721edc0de8c331ad2190cb7886951ada100431d865d1af21c64569c4c11af9213e08f821707020dec192845d0f6e1ed44278ad3196e3612569c4010f7216f43db83870b6616ac3da81bd15a638f46f58e49009a054c344938b18661eb43308e370a86391c8948e3b1b5a20f2569c04f15a6199c3448ed91c0653ec0a98871259a210447e91291d4253bc21f8453099e1464765512988a244a2569c04f08021ee43db87b5037a30cc31d863d0cc22b4ca07971d0f5a150cb8d571d9d62380ab8dc7b70b661ed42dc87a50aad503e56987b70f6a37e476c8e951dae054c3d6802d00f6150c41e8ec11b5b4c3ca1f4ad38f6e1ed45698ed91d2a1eb422785431d812b4e3db87b508a611447508e910a861eb2427c11f042e0e041bd832508ba2b4c619884f2e0a272c6d68f2b889611447464dad88ba4ccc6b6484f9e561edc3da884f0f4a3612427d40f109e36b2a07c7b70f6a1e94701484f860a054c42788ed29f63aba427c7b70f6a21bc438884f1082503c03d8525005a1eb47504dad8f6e1ed46d64ad388ba3cac08f821707020dec19287b50cce2b4c71e8d5d1bd638e4724844b2e3620ec9c2945f08555c6e0a9844b01b601ec6c9802d04c238dc6d88e47295623f49c29533294238ea569c66708ba047c10b8ad30d063b646c28e031d72112ca7d92cd11fa53be06d94ab1b723bcc1308db095a71174795811f042e0e041bd83250f6a1a3c56983051aaa37e4a7787a6ae33057c28c8df6a9df37d4225861f0cce1edc2d987b30b7214942aa842b116a22e49878905295638043be851709fa37cc321941895a7199c10b845d0b6616e4a54886f10e2213c42088b915a614942aa94ef1d5e37d46b68153281e10fc22897179b7a3a32a77c45d085610fc999844b1b7a5c12999c43f08ba35d42218dbd1ad136d631f8db499633b042258d70823f0e041bd832508ba0e142d985b9045e11cc08f86670d3e19ec33f82970aba32c47428e491cda380c7778305266532c6795837b07020c94a778cb12e2b0e141bd82971cae) (ReplayFast.packedGroup 6 0x187c50b86890d0603e406d8daa81f33b54757845d007e09840ee80f91baa397421f89312e0903e6130803f037a019c04780f927c5285e0f386171c7a1174117836106f60e041938ed9060e285c16597130ea23b7250bce031da61ecc3da8cb9197e32f436087f517f23b7416288208c2f1e2c1b0811f08ba0dcc2d9837b070216e40de82170cae098c30b869f0cfa1a8433d8327142e28642a98c3907d605945788ca1066e330a50ccc390f661ed46508d031a0a33fc67d87f50f223be250bc38106f60c9c0de865704c6285c50c97151d7128661c0837b064e0dcc2248c3907d62864a1c8ecb2e2638ea50cd4391d9d285e1c0837b064e0dcca7a970f18720facb89970d1d79185e0de865704c6085c3c58361023e11743dc87b706f60e04619863b0c2e3a3471c802d142e272c50c8327296e3ae250cc7b70f6a288250bc7b70f6a285c3d187a50a8e04ec58b8eaa942f38e41bd8381064e3ae4a25830710e2285c420940508ee3aaa30bc617088a32ec50c838106f60c9ca5b8e830f6a2a7c3d98a99151a1fd461c8e4a943339b47248a470d4e2864a8b8eee9977185c22287b70f6a1e8c3d285250a8e04ec1818ae11c762c5e0af897695c352ec9d446178f6e1ed471b86790c2e3a843d187a50a4a151c18189cb2876508c4b046178c2e38da3c5c1e706c2047c22e81bd1aea085c32b8ae118661e2a570cd5d1ac20e141bd83810cfa19ec1938d85052e4fd46be478b84c635b46ae87b90f6e1ed431d878b1b0a286c4e58a218a8e1e8a50dc67900ba1edc3da87a329c21e923c5cd5d0c2f0dec1c08789060e0c9c51142638f721edc200939883cf0d8408f845d0d2208bc13181e71aba35a49ea8d6d0c2e01542618d508de713446be461788ba4f546b6866f0f6e1ed430b88fd259a4ebca548d85060653fa30bc45d27aa35b403786430cde54b46b885450c2e36149758695087e503ca658d7c8c2f1edc3da861683cf098c22e8691045e079c028941f089619b439e86f30c291cf622580512979079e131845d0d2208bc1b0811f037a1cf471b8e8d009e19bc0f3944b259a23f42608e9d1b6a2c5c74c46f3a8421c5c7018e9883cf3a343db87b51d421bcc2a88689291618f43d6843f0606079a39ec11f06c21e2c50d84510c86288442089052a5e1cf2510c11f06c21e2c50d873d009e0564894473d8f6e1ed471c873d1c91286e228864306f60e043c4866b064e1a6447f88fd261e4b34a258e391c8e01bca1f8e3b0a8a039c0b281448f17198422886430f721edc3d981bd0f16100431d86670d3223fc987941909fa0bfc3c2478b88a2190c3db87b31c7254bc47f930f283213f43be46f38f7216f41c385b30b563a8474684b588024e2a131c36108ba1a4411786f30f16213c50d811f01ce112c13184b50052288431f86411d923b945709404944300a422593df0296057c49980cf00ce374a50dc521144112d622e8691045e286c61987b30c7e19046db8ee504c212d47214a1b86c21174348822f0de61e2c427826308964f5a131c44b186638ec13180291b2609846d88e47124623f49c283211c921a0c72294511b8a12acaec42639c76057c50d93df04c619046d88e4695c3210470189052075288633187b70f661df250dce3b1c82057c31f93de905720aca55478b8de61174348822f06c235743c5884f88d636f23c5c45d186635c422394611b0a1a0c6be940f29ed1bce61986670cc60ffc22e8691045e0d843dc85bd070e16cc1bd85ab0f6a0e040de884f1aba35b40dc938b0d0a0c9c6c28d7d060e503c3798a211c0632ec50d8d790c7e1ab46da88ff11f21e2c21a8cac94430b1c6d846f39b0a1ed46c086410eae32e45108cbf0d2a0b0447f8c3b0de623e2427c45d0d2208bc570884f1d662c5e3a48e02909f2b841b0845d0d2208bc427866307fe1ee42de83870b6616ac0de938b290e365472080531d8a013c22993ee95c30d8422e8691045e213c08f8b17290e30cc34285b30cc606f41ff85ab0f7216f41c3938b00de18fc3338dad15c2036c8f58d929b5b18fc7248eef1d96013c2298ed10502378c06d8dad1b712c5e31f836108ba1a44117884f1866199c08f8e3915c23ae43418eb5162e23f4966929d1ba2019c06d8da31b5b09840479222962f30cc333863f15c23ae43418db51d692b86483944a909f30cc20387171c06213c71c8eb3009e18fc38c8eb50d063ae4975843f08a6133c28c9332909f30cc33183ff0f7216f41c385b30b5606f49c58685109e3bbc38c8052909f30cc3428407109e3b84722863f009e4bac22994872665213e33184070e322c5ca2591eb10e236bc4208029109e521c762484f88a650121b0c45d1aca38cc1b08e73109e39d461986851d0219fc73d8dad18661a14740867f1cf6199c6ca8db51cfd213e1b08e7318661ed44278e7b042e1a7c33e867b1c9e3a147408c391d121c8ca4a484f86c239cc619845d1aca38cc0278691089608bca6d86670e2e380c73f94bd28410d86719845d109e39d4954822f1cf6190c22e8d65088a19e40278ae108ba35941b08e790f661ed438b8e031cfe1c947718e88a55311746b2884f1cea111471981bd042e195c72792a90cf65332954ce4f1c661ee43db863b25525336a8b8e80a5532864741c6a7148d28663dc87b50e2a09e46fd484f8f721edc0de8401109e)) (q (ReplayFast.packedGroup 6 0x4e1a08fc04708ba07540028d7105ee081421085ab0b72101c23f811f0cc236040ecc5231d85047e22e81d5008e08146ba866d000a35c410080430842101c23f8643023e0bdc0ff8d6100b623f49c294a11aaa01b447f930f07f21ee43db87b5037a084c0ec8d7905ea29046808a3f274218ec6be81f30d161ab464f86931b090bd66b88d750cda358402d88fd270a52846aa80e70842101c23f86430e7635f4a28890f1aa235340478a47004907663a281d8842735946b0837306f60fac6c483d7198507663dc87b32cb21b84135848d1a9a00c46df411f88ba075402382051aea07fc6b082f700b623f49c2866d0f721ecc38b87271af2197437082f5091a35a498394a480b74facb7886150c7a0bd46b4400585ee011c102845d03aa35d433681ff1ac21ed44278d690c86001445c8905266e52ac34b8d791b021cac5958d88800b011c10081ff06e60dec1f481bd0f6e1ee408f845d008e07fc10081d5040a35d417b855f109e016c6aa82131b0a001431d8d611aca0f5451a40059ad25bc448188970cda35846b2837306f61ecc3da81f30d0e35f439083e907aa52949c38005260e14b42e481d90fba1e4464b95d10679076666384dd19d5016e17b8047040a11740ea8d7500b6529208fc047040a11740ea8d75109e35a417b861f03b2075c08f866d00b600146aa84fd02ca4f4217bc047040a11740ea8d75087e110c2238d691b7a35c20eac1d5008e07fc10281e684c30fa43d541d5808e07fc3dc87b70cda112c0ea83ff0cc64e8439e87b90f66508430a871704c24d747568ee084c31ee43d98ead1cc50756028941f03a9084e2a380f883ab075474f804703fe394c225866d00a210a445c890501b64cdc6cf8e9905fe12ca0eac44b0cda014441540f98f6e1ed434587a281bb1edc3da80dc808f011c07c82131c6211740708d5c823f1174619941f1ad1011e22e82610cde011c07c82131ac2075447e92cd293a35442908303270a23fc17b8d810c820d846b886f31ada103421f844d1ad235dc08f440d9b020c0c3c58d850eae10046b8930f03721ee43db85ab0f6616e40de8431186618ec6b485230cba0fdc27f8d7911f234ac35d840c88630c0c3c58d851ac20e141bd8685052e35f430b827d086231223c5c7b70f6a32da379c7b500ba111ca1593a928be36121b0c26108ba011c07c866f042635840ea88fd259a52746a88521270a0d846c2940d1aaa1bcc6b6805d29aa019c181934c8de7151426886179ac20e141bd87b5052e35f413e8c670f223162290c1e3287609f43798d6c86c30d84181831b27ee35521b0c7b70f6a4b7c4a28d6d29d235f217ac7b90f661c5c3938ead1af10756023845d03aa35a433182610cde1ee43d982f5284218546bc87171d590bd6023845d03aa35a407c82131ac20984337843f05ea1a5432082f71b010bd63938d771af1075622e80f90426011c6b082610cde190cb7886951ada1c8456940dd8d12150c3d1404784c20374023844b009e4e32023c0dd259a23f4435930f04c203e4109804703aa0bdc17a8e531cb650fc73442f5ae0619bca97869508a61144390933284e7190c228941883ab1edc3d981d50c2e14820eac66f04e6047c0ea84571cad09ceafb8d7683ab047c21f8457142e3aca08fc663070a0dcc498827306c1011e06e92cd11fa098433780f90436084c0de82f703aa0ffc02386630a42047c2358e6b06a24cec49182f50aef1c9c34a42f5870a0dec75984c1052e3b84a22872104fa318a0eac0f905ee037496688fd04c219bc10997032d0a5c0c7298e8d0982515c74e40dd809e098407c821b0426037421f845308a2112c17a82f70f1607540eb81cf06a215dc7298e8d28361b622bbc52126760ffca0b8279037a39ac491949d0aee130458b4577a88a15da491c66f03721ee42de83870b6616ac72b8e691cc64e2c2608e6d1cce51143ab87191b6a1ab454592ae8f171e2c08f8e528f17506c08f8e8d0db3130474e411f8db2011c1c28373023d148631f86411dca365475b42f59cb6506c99940dd81f2084c13080dd01c219bc0278e530c861a6432188ff120a4c3c4209419225213f40a5804305ea045c073814d1bdd0bde3db87b30c2d037613080f904261ee42de87b7070e16cc2d587b3037a0ffc33180dd0f160bdc9c58e6d1dbe185c73442f78f16395ca4c8e690cc61edc3d982f70a421e123c5c8fd0f16036c6cb478b8cc647aca788e5681bb013ca0d8261293a30cc3c588fd01ba248c3428a19162f13246e84a1984c2013ca5e878a9247198c6d991eb29e23ad23c5c04f283630cc331804707fe098407c821b042611743dc85bd0f6e0e1c2d985ab0f6606f450b878b0d064e2c7708eb51cd612a476386e91246575c5a08eec8f17285c027941b293a30cc33187b90f662864342878b00a61cd47564a1998661a3c6ca8ee0942f1c9c5f0478b9dbe30cc3db87b30d1e13246f0861785ee2d021b0c2f50db1098607c821b08ba35d410981e781c2397a08fd5331cd609ca07cc6170f16079c1b0811f0f721edc3da81bd01f230cc74a83f704c2100431d863d0cba19840e98ed31dae285c2a887a2942f38f40dc837b0f660e041938ed90cee0c1ca25875710e632f45fc86bd0c39098630b81e701f230cc71e845d1d5e5c1450d8a1681f31e2c0f386171c7a1174117811f0c5a) (q (ReplayFast.packedGroup 6 0x48a4150822907aa1c5c32780330e721d0c92e925b04fa092444496fc8de710041ff9229110e456c3278205087e00640088c970de61324045925d0ce634149028d552392088c92c8d038d2a23f49668d029aab077c316862505420e4a682c4011d563aa4319862d0c4a18dc10f8357239228bc1ed81b524c62f1453e4d01817212c492d46f3992e081421f80190022022c0b084010de62742675c0d92135325e2008c9715e6496264bc4011d563aa421f8ceb0992497438c871f24b6498c5e284e9098e325a675c011087e0064102840119d64724045821f240a0ffc914888722b600cc7558ea90806101400f8d011a0a21ac43088eb048a59bc05c81850962170492d87191a3f131492e4d0588020814681d4fb02c24432680c4012136034480e4ceb887e32da443c8870802081410e9259042a472410c92051d563aa421f83d5196e036451780df21360fc480e8bc509d2131cb544cb788023aac75487210e561c9c92e926324b62f1427484c5192f12b496d4887840a087410a8219087e0064008808b02961c5c20092590cde0ffc914864323924814312801107aa221c0ee82e12695221e2008717240a472492c80d921360f543378245192e498c39d874524ba496c13e86ad056e59ac4434c97880247243f980df203a09acb4c4ad3873a5662537d163049249f2484c247204d159e24889ea840b0ffc20082050ffe24243a780e10acd267e12496ff283524261ff8401040a2bcc3ff45678ace081420083ff0dab46ec22291c88c3719d4b77456787fe100410287ff087e18b431286a90ace0ffc20082050ffe1d2c30d8ad30daa2a122b3c20508020ffc3ff874b0c361d0c56989cb0acd1ffeb05844908a6113c915420594de08143a58ceb192d08165378ad307fe10044e5861b196e081467587430acd1b1e2fd85c08acf100c2028a850ace15ac53b8a690bbe4c446258371146a17043ff85fb153d081665b87bb08020ffc53787170c4a004400f8f8d1f36325c3a1874f0e724cac7d58f6d1f5a1ab43638f4d040a4d4c7af83f3133e242448b80b71e091b1e323803304921b1cb7e4ceb88020ffc6758cfb8882111c7c74cb795a62a1420083ff0c3629bc36aca99100a1fdc51a86d5153d325e20083ff2c1929be312862d087e29bc1ff84012c6e1aa47d44a6f8c4a18b421f840114de110465b4a6f87fe100421f862d0c4a3e2c7c684470d523e3a530ca6114de158c5314c338022007cab785db016d2b4e5698c97088211241ff844718663e3a675cf8b197711347ce4c9789be2b4c1ff8401087e18b43128c971f1632de22686a91f39327e3198625196d325e56983ff080210fc316862508a6113c354922a97c312c413380b895a70ffc20089cb17c2325c5698c9e996f55bc2ec86e0993f2f1426b84010022007cab785db016e036c80e4ad387fe004400f844515a6175c2ed80b701b6404264bc40107fe58dc6198fa8987313247d64c33887e18b431284df0d512f8620083ff1b8635ba5e4c5f50b812f1620184050c12183c2e04ac787fe2b1a5a0d2cf23492cae3a586a8962f017413e948328352bce21f862d0c4a1aa2577c3492bf52b4e2fa92da958f3a4474792da947f184492a4a2d8f6a17dc96d4a19a3be14bc87347718c3e18a437241e3860e09f40f1464d8c9a00cc9d38770942f013450b46978c8a1a5a50bc02b02a601ea4cfd2cd29d1249e1cf95a69247248c07080d91e39248e83680d51ed9243ea2d96ce8f8b0e5c36085c70f8922ae2589264909f2f0c2b18bba90571924b7e46f3a21a062484d41ad933e06b2208c03308211b262ec95b48d7714a470346938e4a524a345c5b30b72154c6ae8d851ada35c4183852719391a1e75a8eef0a4e3b1a342ce571cda149c72d466382be24aa330c7b30f6a19763a88a2c8c3b5054982937c8c2f1afc3608c0e8a5b4e14296445d8e7e117230ac751086114b63368e128a43068455e43198f6e1ed434583190f4911763dc87b5051e5882218c7b30f6a3b8a206c5b90b56148c2d984210aa63b9474c8ec500a613fc2938d1e86c31ee43d987430dc10bde30882f6867b1d2c41042f78f661ed43a5881e84273cac6b684431ad108063d987b5103d07fe3ab892683cf1ab438c86c880b7241ca4e404783721d5c187861d10e607a2002c38506f60e0422e8047040a07fc100805b087e001434693e91866084c17b8d75089e079c76042f7887e4fa4346838506f60e04228844d03ce35c2109c43f27d21a341c2837b070235a474a84531d22079e9968c6f0a863982002c05b000a011c102845d1ada3abc22984511d56213c746405b83ce001402381ff1cae038402d41e78426016c023820103fe08140de868d023e1974330833d03ce0bdc0708e4f1bde01340a98615179244a219ec1e7067a0bde1b082f71cc50d8606b87270986376219ec02d01c239a499886151cb622ac47f42f78e32130473342f589823b82109c21300b6011c0ff80e11ca5084e02d8005008e07fc0de8663023e038472b41d595e62bbc3628ac6823f1ee43db84011789016e002804703fe081422e87b90f6e06f46ba8d611ada1004346863b0cba35e4393861511fa24445698d611aea35e439386690d5a130ca858d50800b011c0ff820508ba07546ba8d610cda0bdc0028d7100b623f49c2811f1ad230cc3458d850a4e) (ReplayFast.packedGroup 6 0x102c21f86250032004431b8e59039246940e582451ff64774170808b2cde4cac08087848817016c1d1c43f068718b43128b2a862b092472c42b784925c0202dc3610de608141ff83a3095a1c5c02d9237214e49f432382b70e761d4493f91d70ce21ab413f942f0e6a0c5448991970816218410196fd22c50ade02d8361095a0e8c8538577232e49f44cf83ff080225c43798205087e0064008808b02960adc8eb821f042a1cfc16382c12422458c93f82811202278a15bc679250a0ffc91b87170c4a0044a1b886f112e0adc1228a6f03ba0864170834324210ade33c943710da222c13d9701056e458c1eb8219242115de102820901b2475a02dc4ad0e2e0e8c1b086f3040a10fc316801900220ffc3368443211a48e431f805b122e4624106820923ee46ec4ad89150aee50bc13c923b26521cec181924107ae1a54481808b112e052c1a0495b87fe1bcc22184ad0cda0d8491c863f0e2e4b522bbc7171116245415b942f07ae15dc91d491787fe245c06c91ba922f0ffc39f82c7058248ec14089e280b71bcc22183ff040a12b41d1908d06c248e402d91550802004400f8245049a5bec485c4d90171016e31f866d0e2e085410191bb00b646222bbc73b248112b61d186f3040a10fc3128401003200441ff808b095a110c8468577048a242c8aa821503ba46ec06996fb01fe59ba485c577048a0d841ff86f3095a110c91c83a3211a267c2008971040a00442018405003e092412691bb2df6082405c9189095e1704262923b0e321ab41409453290254222bbc6f307fe0e8c2568443211a015c1b092390cda004421f8019040a022c4859155122e23ac42f9385085a1bcc1b083ff088648e410285250aee48fc29781612205245e1ff908d000605840b6910323ee062409789d123121c9c10491ba921718fc37984430cda08141ff8215040646ec8c4872700b515de31f866d07fe218447f890b231208242bb91ba9217217c966862d0c6e53b4a1d44ad8746267c1ff840112e20d8437982050046006491b90a724fa015c32384ad23ae087c10a82092422458c8cb80330cf224049c1885f259a4e14990943b085a44641818525029124061ff92370066191c0088403080a007c122824d204a02e424684af0b82131493f82812a1221ac98788610826072c8d284fd05c22bec94044ad8746036485343a3874612b4264927e895b0ffc1d1836124fa12b4102899f080225c4379843f0c5a18dc33889010e3a1c6c8eb9285043e08541048bc52422458c8cb84e900ba131c96d84af204a072442f92cd270a50ec9d7842d060650cc9414901895a2a321d1c019003e0334379844307fe0e8c2b3c4c924750e8e13c836107fe1bcc22192390cda12b410287190d5a0e8c8c4805d13010e8e1ff9239041a082410181eb23ee46ec8aa8a1d049227ccb15839d074628bc1998a0c895b13642564315a4fa1ab439a86f5232e244c101890b14de0c52256c717003208141b086f3095a1cec3a885670886475c93f927d0ce21ab439a91970406458c5378e5910be218c488890d0dea245c13c93cf20491cd63388b168acf0ffc10286f3246e46ec91d92390cda1ab42b38203162e46222b3c3ff246e007c2b394032d260ea49ce826e8acf0ffc91c91550c7e256c80844ad8e2e0d84379820507fe1cd42568901042a159c91b901122aa48e4336864512b7577c0e445678de6110c812916324fa09342b3490186c25a62256c36109591cd61029403095b0b1cb4c4361887e004400f86b912b612b4258836112ca02e44cf87170e921cd43a2824504d62404102801f2d26100c20281852a4d2406379820507fe2b1c3368443211a46ec8aa923b248209fc322869511fa2404966888b293a0adc8c483d7041a47da563d23723ae49fc9429163214e396413f970110c6465c445820d056e0f5c90844ad958e12b43a48743193d12b62018c97095a101435c895b040a2b1c65b85c1098e2bcc81280d1214d33ae2978fe2996f18cc31287b306e60e140028ec10dc6088c1364ac7992e12b4379840107fe110cb7d8ac7098e03448464c978d72256c21f836112ca1d2464b8c9fa3ae037c8124c978de610041ff84432df6037c8dd4c3387e228d24cfc40107fe30c476049658c66189437087b3192d0d86312874306c2325a4adc20508020ffc4b8822312ad22264ad89648de7081420086f3232608248e4820322b6084492c83ff2452267c431890d1112193c7558ea9087e32dc64f925b049227cc1388ceb09d22f146194ceb88023aac7548403080a123425783151a3e170264fc43f080208143799193041247244448eab1d52325c25880df2039325e2748bc5193d267e20083ff2452193c0198011003e267a444c40107fe48a410286f32326084492c820322b6193c01982092392004400f8889133f493447596fd203a09146804889802210fc00c820508021bcc8c9820d240a08248e4820322b6084492c83ff24521c5c045814b0c9e2194430889711fe0f5434a83410cd20c0c92e90c119d5221e3348db48de71004102843f00320044443915b0de62224902808b0802087c8e483ff2452059c1ab910d00b2267c93183db1469267e39d874524ba267c92d48898de61c5c20083ff2452221c8ad864f040a10fc00c8011011622248e4822324b219bc6814889866210048ad81df07fe)))) (q (q (ReplayFast.packedGroup 6 0x1e8c45681ff1df123ce52384011d7a0ffc75284432e1a22a61128edc828b28440028e2d07fe3a9432584011d7a1ed43168023003218dc1738e89122610fc2bf84110f4622a477c938511e6381c0a283172756392a489ca4708023af41ff80190022022cb86490b80460044a63490187fe3a942028523132a3b3a455c403080a3bd477b85c091174d8c30243d79472290431986250806101452486e10d7e026c51685c107ae29323e7c7cf1e1203547ee47cf81b6034479047358e6a036c0708ffe8e6b3dc406f8f068de7034406a8f068aef3c7c06d8fda895f26b40c989da895b05ec2ed8a2c87af1fd477543a38fea2a7a1b0c36114a61b144f943618d7e1b044f5405b89b6016a102ca192391034e2f9855480b7291c00c8011087e0814045836107ae081421f862d0c4a016c11184ad0745016e1b083ff080225c402d80d30882111c74a8bc507ae006400f8357050a15dc15f84af0be64b6c06685db211e59bc0689012895f016c069844107fe111c1028a770a520584882436180b60d84542857112ed0d8639a805a86872a140d089d681a710fc316862501a64a9c1b080d3095a0814111805b0802006420183ff111608741a1808707ae1bcc72b91cd1ff212bc3e746f387ae222c0698205095a0844579874b0e724b9450482a513ed12be8e6913b049a3fe21a1c0d3095a0814111834300b610fc00c8011003e02e405a808b095e28d40bd839f02020fc41f4837b178a1bca445c0d3095a0814111888b07ae224e1ce95589117034c10e82048f9f12442bb89eb13de12dc2b585dd13d90d8606984ad08020ffc8fa8205044646e41a1843f00320044045821102960d840b0910086c310041ff9187060a01641a08893259a506c0f0922f04f6132484540d38686016c102843f0802006400883ff01a648ac045814b0f9e087c1048361230e058488094fb060a4dda3e7c343146a034c20083ff1116004421f8019040a016c4b8808b1d1a0d5c2bb82290f9e2a142b583ff080246e4008801f01be068480780b502022712445c3ff0802034c0088019087e081402d8971011608641eb840107fe3a342bb8735950a15ac0d58a69020226a22bbcbc507e10f5e1a18a3481a7081421f80190022022c200805b089a0f5c8ae805b089a0d0c10286250802004410182150aee077406989e501fe59bc4c5809f203d034e20091cb232a0e6c18684010032004400f80cd213a09ec4f182b301a62814485901e8aef100402d844d239615dc39a80d921391d261e393908e6b006400f80cd09920f1c97d45778802016c226857701be407a2bbc34311560d0c008801f12010f5e200805b089a15dc9038343040a004400f83d7232a08248e587490e6a407c44588ab1203289c05b8409020228a2455c0b3131a26f2445c4010022007c45589e48e93100402d844d040a15dc90383d7232a004410491cb07fe25c400f874911160914455c249115602e2445c011041200cc3278401089a3abc00f8e5910ce22bc1f88bc50f9e27bc05c856b10cb123420947cf8c5a006497996a726511d262008205203e1cd6200820901be472a2bbc34306ae28d21ebc05b0686081420083d710ca225c0a5844d06820c140b0910e87af0cc40ef80330c9e100402d844d068608143198e59234a072c122926905c2058488783050aee472c1eb901f039249943a496630f921f3c51a90d914450f5e008801f07ad15de0e282a104510f5e05a810115f50e8ea1886a88687016c39a844707460f5c1ff834311160d842bb8751120115de1eb83ff08020d0c4b883a300b61cd42238e950aed0d0e21f834307ad24061ea91bc8e6b0ffc1d184010e6a47d4445c205087e0064008878582da022a39ac3ff074610041eb87350ea20f548dc473587460ffc2008e8b1d1a0f5c2bbc3d3087e15da1d1c3a300b6113422083d707a6081421f840107fe088c4b88eaf0ea215da379d66914c115de5e284e90806101441388290bfa178c2e043a38aee004421f8019040a022c02d83d7074605b41b0457787ae016c220844d087e18b4312840107aa2cac8e544ad844a08121ebc05b040a10041eb821f044a12b42bb8441089a0f6c8e5457788020ffc2bb844707b646e22bbc3db237912b61ff857687af016c102840107fe0f5c25683d523c2088c2bbc5770882111c924457788020ffc91a844d24d912b620083ff2dd1102e2ed861287af016c102840107b20d8411183d707b646b21ebc36104460ffc22083db23550d861ff83610882111c8fc436188020ffc903844d23e9016e379820507fe0d8402d821d0422089425683d723ee4604909914f062a0adc02e885f20fe4b34a0d857687af12b4205820500b6089410e822306c21bcc39a878522ca45ac39483d711161ce4a42916691170fc451747858de61cd402e84ad08160d841ff878524824a3418a82b710be42c4966941b2de51e16256840b040a016c112821d04460d841eb8785049228d4b1189f68f0b12b41eb87350816081402d822504220d8421f862d0c4a1aa451a873925ca4a1c13e8a088e6b12b4205820500b608448d083d7044a088c619457789924852256c20500b6089410882230de646bc8ba805d095a217c966938528764ebc18191df22ea19e402e862d0c6e53543d444ad87fe081402d82232376087489e803306c247643238225235e) (q (ReplayFast.packedGroup 6 0x379c2608ef1053e0a044fe8b6f186a04a4060800683c73a241c285b306f60e042dc86991cde078c02f806300ca01846f382951c963af4703832504f60c144b08ef90aba14bc61a497f8f6e0dec3da8381064e0c9433e8a2092d31edc3d9896892e3001471687b70f660b8417395e11ded25a63298e2492bf0c1c639495b800a38b43d982e105ce551477b42a38d1a31ba0f1d47503c6392c10881e31c96257c4ad8ecf06e60dec34c83eb1cde00141c28edd089a3a94260932d1c5e3bc43a98eeb04de1c74151495f9d121a64737837306f60fac1ea8cc292b73b3c75e825b002206fc3dc87b7088e110476e8ea50d02195431d41e39d9e3a2434c81e31c0e256c75e88ed1a9621ac430896892b70dec1c081df064a1e2c0ef80050b6616e42ab94010451078e0ef80051d121a64737837306f60fac1c081e310de239c4ad948b1df20c9c33b8307045200443dc87b7280219fc29287950eae3bdc329863b07aa284a4adce890d3239bc76781e310d621840ef837306f60fac1c28ebd12be256c778829704fa25a41ea8c3c92d30014716844708823b7475295251c5e36ec0e48eea92c300143db87b52c1e57d24afc1df0b660dec1c085b9064e154c9b7495b8d06286c341844708823b74a8c8ea483c7078c75e867900ba50dca0d8de709923bc20f1d48b1df219dc0f194371de213446f346999d121a641048e4b04463b74337895b12be3b3c223844d1d7a3a94260803b1c5e3bc40458eeb1b6a23f496694fb02c2381a4afd47512b7088c76e8699000a0dcc1c08015001201f40328ebd0886111c7528ecf28520c0428c81168d331a641048e4a8d331a641118edc8d333a240028e2d0c8a19bc34c88fd259a53ec7038917806e0184a59490b8c3e1e8a480c683143509d67528eeb000a38b41c285bd06e616ac6dd8275096e093460248f389de15f429148ab879259723f4c43529691d2697896b10fb11cfe0088dc7010d1c3600693f8833b00443cc8708832f065c58681a71559065e0cb819d15490046008819f13ad1ba646888c48023004451a46bd8bd6222caa146378bee1faa319c3cd0fdd18b615683c12ae918961a29358895f17acaa14403a0f245fc8f74401878e0aec97d43ff901e4db21a1c2bf11110046008834287470f049e342c38b8e06b6ab487c480b70f1c16183e880470e7ca88401f9dd60924737401180b618440084019870a12ba008c05b0c16004436483a10f66016c31286370c0e4b6c1bc946307d9004626f8403003e06b42cb805b0c5a189400c80110c6e0e8c30380230efa16249aa808b07fe26440d2896887ff10041ff895f25b6363476d4403835a165c02d86250c6e162c3be83a30bea008a1d1ca8d07462a6200fc39f2b5206b420080190806007c2fa80cd09a5008e01188aa835b18cc54284df035918ce37481ad0e7e1cec35e860d86ae0fc2256cf9912163e9a1b0c70d2b9507364079316835b0734480896111e618cc0d6895b0f6a12b42fb860d0c16004400f80b506c118362ec874906e24c420d6c8f3039a24043f481ad0c1a2a1448b81b50356262a0d6c7b525b605ec30881ac8c67258431986250dca23cc26b86330c4a1b8c37284b1260606b2485c4431f7923ce4b88961039a2404319862511e6242c5a284d70dc9242e4b8890a86c318cc31286e308060ffc1b048f38c661894371966f0f6a100c1ff88f3150a17dc3058361a5b612dc04d8361152227e43618a5c92e325c40e64977a9e2217c18a4961839a25844b8c4ad0685259628d94dc92c30734480890b12ca0b144b04965933a182c5164961873a55523a4c5d9145912be002826e87af1d2410692f2839b18b431987151202189426281cd0c22136c30584d707ae1ecc96d837126225124aa9899c87af182c308862d0c4a10041ff83d7095e4b6c4b086a912bd258600c801102de022a257c6330c4a1b8404d817b133a554c1b084ae839b2a14262862d0c661c54480895b078e23cc374839f262a2a1447981cd103d257e109970492b71af454249178fd2073441446bd836a1af2489c2bb0e91242e4798a849203016c1a148f3835606844bf4889873e0fa2374c1a10362257a35ec1a113790fce2f383ad26560fcc35e46d7875655aa35ec6d7297d19d640c864b8dae312a202d3490d7e24fc463849687eb0e5497087c283ff14bc88e41cd8f6605ec2f392da83675174a9b414585a60d141e283248047051496d81cd03660ffc75184011d7605ec00c80111112008c2c4825b088a022c6c3402382f6008c0088112839b0ffc751817b080a016c2918ecd09fe27144cc819714c506ce1ff814525b63a8c2008ebb06e205ec1bc816f02e2361c1f68445035a163412d414587020dcc0028901028a06cc0028e2d02e23a241738a10836705c41804145800a0dcc1c080230022051427e8117060206cc3da86370c5a1e8c77c8a9f14ee1e441a38a22836714941b980050702051427e802300220ffc75281170602242c480864b08023af43d98913087e160c5428a9912ee1da40d98ef90cea073445a93a912c2392c1068d88839b0ffc75280051c5a00cc0db87b30c6618941fa930f10c223e493881cd0d7a123412286e91dd506ce3da862d0c6e1e941a281b3146905164808a6907fe3a940028e2d0c960dcc3da83810c5a18dc0a282e1060223cc21f857f0822) (ReplayFast.packedGroup 6 0x1a4409e87b70f6a076418c8e4b0582362419784431d4a087c7178e6f1dd61c9c20889450606241ca1d4411800a38b47378eeb04920e141b9826f1c960dec77882970ea609f45f2432f8582362409e81d90632392c0028e2d0c8a007c75e8a1b0d063bc44df821f1cdd0b0600f8ebd051f112c12d4273800a38b43dc87b3116a22e4430890511d61a5c12287170e321b8c77541d9803e3af40ec8d890896001471686450e7a4faa0ecc13d03b2083400f8ebd1c9604f4139806102e60014716864501ce24ca139c01f1d7a110c75281e7807653020eccef9003e3af409e80051c5a0e141b985b306f60e042dc8e070aba14bc0ec8e4b065e23d418784431d4a087c7178e6f04de3bac1248bf483b3083409e401f803e3b3c0ec81e728723b720f3c0051c5a19140ec801f1d9e116428c865b105e3bac24682731b7609340e48863121a079c2608ef084e7076400f92a51d9d078e32f811e83b3096c752801f1d9e04f40ec8edd08a2362403281732c2236ec10f80df1cdd076609e81d91b12130c1108de701ae39ba0ecc2250279007e0f18ef90b660dec1c085b90abe007c75281d91c0e155c29593e91c960cbc1878c9d089a113c76e84691b11076600f8ea503c63be409e82731dba076422782251b11076600881e31df2007c1398edd0cfe1ee43db81d904eb290c31d41d99d4a157c2d585b90ca6076477b4273800a38b4752864f006604f43db87b30cd6113430e937d1dee23fc17c80e702c64c3ca058411007a13f442a8274803f078c00f868d0cfe3b74139806f051e078c00f868d0cfe09cc72584f905823622147c13d08a60a8c6c442739df2392c2af85b306f60e042dc8e070aae0cbc4f3401f8abe078c77c80051c5a16cc2dc82731dba191414793ff11fa4b3400f8e070aae50349f48e4a803f078c77c82731dba00147168645051e4ffc47f8861027a0b046c4802b11d613e472581bf023e081c32d801e89f300147168ef91dba19149ff802b120a210402789b4858301bc09e82a38076059c045428f83c63be41398edd0cd604f42298d89098238bc2618ef11dd6379c6da820d11fa392c966828100aa0792139c0110f721edc32a95a509b2511a0f1c25b0022078c76e80dd1d9e1a243dc87b704e636242278ea50caa051c26c95a484e704f445481e3a916381c09e80dd1d9e078c6c4820d1c9619bc02c825b089a3a942608e2f09863bc47758de70d5a1c64140898083c7522c703813d01ba3b3c0028e2d005601340aa845300f620ec96683190f16392c181968c827b3a240f18d89027a09cc76e828f11f6001427c8e2c851f3be41398edd027a078c6c48e89000a38b415186991d7a1d540df851d023e4c64767865904620a3c16084531dd63bc438c8cfe8eab001411646998c8a00ac225943527d6328419a8ba88a3b06fc15182731dba04f40f18d891d121a3408f8c6f0cbe381c752830908a23282151c2731dba04f474480051c5a078c6c4837307023bdc18082e718f631cc2258453061208b475e8ecf0546381a139ce89000a38b40f18d8906e60e041398ecf02be147477c86991dee0c04173875718f6283c495864d0892392c7528ebd0caa047a34cc0110a3a3be40f18d891d1209cc767815f000a38b401587b90f6e194c34c863b04c61a0475e87551c951a6628e8ef903c6362474482731d9e04f40df8e4b060e285422792d11d49147609e847284e704f413984731df109ce0088e8912e204f40f180050f721edc1b9838112d20c0463d8c73141e0c1c1848e4b1c0e1a04637863b1d7a1954b86413d83c6362409e8edd04e606fc34c8ebd023e00147168e8900560c0c28e8ab51dee197c7328ea48a3b09cc34c8ebd0d1a078c6c48e8902a6057c7038c6f1d9d04f613981bf0d323af408f868d027a3a240028e2d03c63624015837b0702194c32a8ef71d4a469443388af287e3b3c28e8c6f06511a660088273037e078c74480051c5a1ee41c287b706e60e0434c8edd0d0218ec32986550ca257ac1058ef72e1a3bac737826f05ce09245f44699800a38b40f18d891d1213e60ac943484e70c0c74480051c5a078c6c4802b06f61ed41c08e4b064e0c94a458ebd287621ac43888611082469427c8ef71d9e256c2a381cb0d3a191476e413d9d12001471681e31b1200ac1bd87b5070209cc181869912c2392c192813d00de3af4a1d886b10e2218442091a509f23bdc767869d12b659ec76e496183e209ca34cc37b07020c9c036832884e73a240f18d890f721edc2d985b904e601c40368ebd1c0e1a6477c855d061214bc64e81f52e1a112c71086551db91a663db87b52c6109ce34c8ef904e623ee3c58ebc84e71a6477c8e4b1d12078c6c487b90f6a19e413988712a124c8413c8e0700ce379c47d82811cde3bc43418a3c84e7392c33c86991df23a240028e2d03c6362401587b70f6a210445784f91d9e09cc77b91a510be4b34a8493211c0e019c2a38de70f5a0a043418ef084e71ecc3da9649285211cc27e8ea504e63b7234cce4b00923a240028e2d03c636240158307275e21ac43888611172469477b869900de3af44b0942c8d333a240028e2d03c636240158e4b00924ebc4358861234a3bdc43888b910820c1c7038a1712c23af421b869892c33624190970d28523b3a34cce071c9601240028e2d005606dc1c2837b00d6))) (q (ReplayFast.packedGroup 6 0xa8c26882a1070a0dec14b80050cd61a5447f821310c20c6470442a38e421c9c7638ee1089a5c2a109c66b070a0a841b9800504da019426884c111fe23f443092cd293a503415181d50426151c92693831b660004a0d4547837200147138e2904fa1ab43ab89e111f10a8e0028e2f054654542618dc0854716f42d985ab0b7236942268d9e842700146fe8e2302ce4934b088dae834f007c28e82a104b61bfc18b8005070a0dec0d3861d088e1a1c14b82131b0a39247158ecb1dde05cc35d827d0c221c845f181b52729084e00f81a704b6147418b82a10dfe187422386870886051c3db87b504261e943d3861f0d2e151c6588c3100c20a8a34bc2a1070a0dec14b85b30b72155421886110e2e1d143d583d30d2e05cc2c986990e7a01749ca941b03aa21b4498891515ea3a64a178dce8e7b146471b46998a323a72109c01f034e096c28e831705421bfc30e84470d0e051c109861106961eaa34bcd5d1afa10949ca421385420e141bd8297088e32c471d86611d8e09f410946878f6e16cc3da85b90e7610c47658945277e529a30ec7b70b661ed42dc8eb90c3a1cec4a294a708624efa30ec6871c720a841c2837b0d31084e1a5834f17be2b040cd8b5e834f007c28e82a104b61bfc18b838506f6084c30e81a70d0e1a5c39d8699852e3ad413e8be68d2f1a1c2188c311c5e30843938eb28d0f001470c87b30492091c7598da30e8a599a0d3c7890a3a007c2d985b9088e069c33084310c2205cc34c4661800a386c1248696834f111c00f851d062e187415086ff2e2200140d38e1b0d0e19143b38660834f007c28e83170c3a0a8437f8005086218440b987170e761eac0d383d3272a389a37fc373003210343a2843118611aee2d985b904921a5c21886110d331d142c881d50aba0184b084697ae0e30c20d3c645034d1a1e2de85b30b5616e46188ec90cbe24c406f8da4834f0044223801f0a3a0c5c30e87892e22051c3dc87b713ea069c61886612e0e197c393863b18421bfc34746618f6a30a422383f90f1216cc2dc85531d9230c460c87572e0e1e44a2c87271d8e1cec61041a7959a007c2d985ab0b7218443d58591183a15740d38061164e5844985461d9c72111c2218e3b1c6e18440b985190b25145e002822a863349346c943178a3a0a8400f8319041a0c5c30e8d8504b6084e6b683f90cd600146ac8645036e084c2238d710862145c39d87451b0235f46bc87571b6a1ab4957431786320e142d9837b0b724fa49969319062e0d2c2ab86110f551876070851d828e007c330861d1c6214741068d608a3b0c6428e838506f61a1c30887ab04b6112c72b932d06964c62343ce6d070a16cc1bd85b91cb6114c9ff88fd270a0c8472b93e90aae4cb418b93188c3b00140ef861d04551a163d987b518d61eaa30ec61d0d0e1a1412d46878c3a19bc28e843102e61c5c39d87450d2a399c73188ff11fa218496681c91b2e5844024805f03ca0a046e446858cde396c223844d1cae394c03284c11c5e399c7318db511fe21840e481d91b2d1986330801e8c93130c6e9461d800a1ecc3da865d1c19147600287b50c8a18fc2688e0d0e8e388a28bc7b70f66197c28b44d1800a19143208e28884b00146ac82491af10756002842503aa388a212c249048e36ba206c005070a0dcc13688b300310cbe27e886483b300d43c24147841e051a0eac24b1b1d051e00f80050f720e141b9837b0f661ed40ea867f03b21d2c17b84c3028e2084354829f07ce0894328826f065e109412d840d089e248a206c0051c6e385474e840d1d3110960028d5d1ab235f46bc840d84fa1c741248be4865f396c7298d610583113c12d41d98cfe134439b871510420afc14a41d5803e0bdc00f87b9070a0dec3da822103aa1cdc33d8a0083ab00141c2801f03b20cbc11083730f6a1ecc2d987b9058209bc11285b90aa61edc212874b103e208426b835106ae578427c89cb081a075428e8c092a2e1a1228ece3b02b6357227cc65508b3011420d4425800a0e141b9826f0b7216cc2a98e671afa3b1c34384250892301a212c0051c4e0924770432f83b238e475c8677000a38643dc838506e61ecc3da8225044235b472b802b009e0b04759864904924e0c42f92cd03ca506c13c8eb50e6e57fa160c6510e821b8c139c6e1096209b20ecc5b30b7211cc160831b05ee155209ec67900ba364200fc1d91dba007c09e85b30b720cbc23982c1063609cc2aa432f803e16cc2dc832f0aa609ce00f8ebd04e6076476e813d044a50e4b864411adce217a197c27303b23b7400f8ebd027a08946c4970d0892527c76742c18f6e1ed413ac67d0f4509ce0ec8edd027a09cc1078e4a84e7004409e801f1d7a076476e87b90f6e09cc778867b044239bc13a80051c5a19543288ea512ee3baa139c1d91dba007c75e813d0442545c73741d9803e3af40028e2d0c8a0764767844704e6109477c4273803e3af40ec8ecf088e04f43da83191c96286c30f82730f4e0c0c18d86bb15c109ce00f8ebd05823bc40ec8ecf088e00147168645137e39bc336813d0a4a4ea410f827300563622160c01f1d7a076476787b70b661ed42dc82c11c964f0400f8ebd03b23b3c22385b30b723be42a994ae8583111c0028e2d0c8a01741608ef927fe5074a1542c1888e24020ecc01f1d7a19b40028e2d0c8a) (q (ReplayFast.packedGroup 6 0x198419f41a783c61d9c002838106e60c043208453088e069c70c81d91ada38bc75982f51d6a19a46da88ff10c2071c12482091cad0bd60028e1908ba1cec72b840d04921c9c5f741a788a60bdc0f181bf023e196c0d382f5000a0e041b98767060213047138d7d05ce08242068e67062f09245f841a7837e047c32d845305ee078c3b3800507020dcc180838506f6069c6bc8e2304120b9c261932d1cc6376413f8c2e834f19a422982f703c61d9c002838106e60c0432087b30e321ab40d38d5909860b9c6a88db511fe23f443089110392071ca858d4d048a3584255875106750bde002838506f639e4708947f05ee11341048e731c9e103426084c3265a5c241248e811b9609fc5f341e383c60c5c0d3c3730412069a19fc2091cb5078e0df8453089611447648eab03c63a4218bc1bf1ae23604223844d1ada078c6b441e5828e1a4406e800503ca08b217bce7908a635920f2c01f03ca1d4406e8005028e1a4411441e5828e037400f81e5122e0bdc3dc837b0f660e0419283171cf238ec6fb830529f621ac43092d11d22396412296631d8a096c1098c310312192218bc31725a20cf471b4317862e4b4419e8e72862f0c5c9688df3067b113412d43178f661ed40ab830529f621bc44b834107a6208217bc0051c22386c70492d1122e38546f48643089a476a0f2c14701ba00142de85b30b5616e426881e51c22386c704866f122e37a4182805929f6539475892cd1c2a111c47e8e170d2a13047178e270e32388a0f2c91701ba051c17b825b00ca130419e844d062e38cc7408e731be25c2433780591b6a23fc47e8861259a07240f28d9b04f20a049e78dca862f0dec1c08325036e1344002837306021ecc18b8e471c8a37ac71b82e702ba19a47178e410e3236d43568c8f18e2282c5c388fd120623dc09681a111c21da42ba4317800a0e041b983010cde0c5c7008dff1be60b9c0ae8e2f1bfa1c646da8b871206067c77443178cde055c182932110de4b3444b88fd067e0c5c1738e2f1dda36d4772433d86f60e04192800506e60c043da8e791c7637dc1a98ec70cde053c182937b18ea1bc463842f781ba051c12d85b30b7215541bd8381064a00141b9830128fe076417b8e3b1d5637dc0a7830526f10bde223815d1d6e38e46fa8619060a158c63641d986a6111c19e4147828e076411182f686a739e41738ec8867b3adc1738e7486770cec19e8beb0d7e2fba19ec6c50d8231f219dcc8117e61b0c64742f7828e007c0ec80dd05ee0cec6b88d650e9a0dec1c0820b067a36049aa867d0cfe4b4419388250d150cf60088d5d000a35646b287b90f6e0dcc1bd83810ece0b9c18083531b0a19f419e8c7b141e18ec32a89ca86a71e24183832718e50cee0028d591aca0dcc1c0896904160c046c08d5d12fe0b9c239895f1b090bde0a3801f05ee0cec12d433d86f60e04a45832508e50cee0a3833b139654942de85b30b5616e419e80db1b490cf622480db1b450cee0a381d9003e1d34a2384c30676113c06a8dce867703546e943179ce60b9c74f41d9828e007c06e837b06e60fa43d987b50679075600281d51c1a365c1268e62828f037400f814706e6069e1bd83e90d09051e00f814704b635d40d38eaf1aea112430a8ec0828f051c0ec8037270107660028e1d01ba39ec1b9837b070237e40ec82e106024b4474a82090c9e00cc1928e3d00b2072c42f92cd275e23b476c878b1d5d07666fc8147000a387406e8e7b03b20b9c76b92d1006e3a541048e3d011600dc00a8065022e3abc28d8ec10882352a0ecc14701ba08246fc8e7b06f60e041928e3d060a053c56e4147803e03740028e1d1cf60dcc1c08751028e130476a831703b20c04968816104123a546fc8e3d0c9e00cc339959726410c5e2608ed5000a387473d87b906f61ecc1c082e71dae4b440b08e95041237e41928e3d060a19cc990886b10c2396412296631da6084c0c494ee84272e443608b9483b305840a58e7b06f60e046fc8209064a38f4182867326422e04437819f0675051e3a8843102c23b0475780051c3a39ec1b985b306f60e042dc8df90aaa096c294844104123a541928e3d25a20c141808ed705ce31b206ec01f0f661ed40a380dd0426197475781d91aea397c18b816d00be001470e9611011608346d5803b1c7a091c74a805d1cb2217c966941b09923b5218bce5f01b23752109c0dd028e007c0ec8d750986375410f80d91cbd07663d987b501c2197472f41a781aa53ba0cbc0510892535a06ec147000a1474150831701ba01d411540dd834e051c28e8317032e037412d41978542145a06ec01f098214743db85b30f6616e403282130a8e065c0b381730aae10f4342861f01ba0d4c3bf40dd80ca16e400f851d0982151c0cb8173042616cc0b38557087a199c06e81d88a8f1c5c21882a28427084c00f41d989a213040ec831985461a520cbc06506e616acb088187032e2a8c40e8aa8832f0e141508373000a09b43d987b5103e065c3a281d483b3134421887170d29065e0cb8ae71645037603284c1062e147400f81d9086203740b987452c220c620ecc01f062e076428e4319870a0a841b9800504da23fc43084d106f60a5c0ea808b004e23ac7158e090a8e388a0ecc1d904271e2c1a5868483b323fc430806503b200141098ef31c56546c6dc42138982) (ReplayFast.packedGroup 6 0xd8c141437f8742571211dc40d04750b561bf82d48dfb1944b5c46fb8ca2417a333c3a107920ffa30ac4ef0afe19721ffc80f0cce0ffa13fc80d0c29070e150827f218e09ec8d441c18382070c3da83c907111b2e3d996b28c970f3c1c445e18c6a18bc167c3c9154d00861678a31004206d4540438386660b44b6542cf8042007416783831032597c1d085e70c965772167c0210bc21b2c16783c707920ebc2f383a10c4e18e40d081b113ba26dc4e6895d0bd61bc43fd82ad020203fcab286b90f061f62167c3c7059e18d431783c90e2a189c31c8a031392093c53e8a87018a0f8415686f120e5178601083828bbb17ac3164021804215c60cf89d28043008440d8a308043008427183ad0bb20074a9d84d7297d008627194dd0bb2003c0108a3107e224b4ab745398bda18b2271c9a50326274a251c4a3137606d44e444a38342067c5154473930e268437889ae86131f24b4f41d58a7213ea09fc5f70e09033616892fc816b17cc2ab4087901a537200bc01706a2021a042c0b5019a021487040cd861e0c248b840b5a36a0c248774087837a021c1b5801703860c043138639016a1df4086810713a625cc0c889a4816b540400b80b50c5e189cad6847b0d51005e04383c5143e021c1e38a0709c603343dd81d5010e0f141e4862f0c4e18e43d2877f23e206fc8bd801700420c3c18390ed23660d5c09f428d8fea550a066c9d3010e0a342398021010e0f1400b813f078e007406683c90c5e18e43d284a30332258a251c1bf018a128c271c2a513e9128e82c9077061e410a239c08708e60f1c00b801d019a07540628a9509460ab415296bd13e1128e313863920ea064c3c18101134911ce043828d878e281a13fc6ed080609fc13e906483ab1d9c0ea86c913a6068454041d5810e27d40ea9581152a07541e483c5078e274c0bc8a1f072e1ebc37d86390c5e1e943b383af037e005c0108a0f1536281c168823310620a3442d86ff150211cc0a48a73025a1e441dd90dd04f643ba239c5dd06f60de427788f30be6128a0eac3c9078a0f1c0ea8a89152a0e5c4e98a1f02f2283c54d8a0705a21fd42f883a283ab0f241e281d5152a274c2728a81143e2a6c1e486ff072e1bec1e38179141e281c119828d8f5e0ebc1bd837905a2227c4a89477275a29ca0eac1d509ba290c37d87670c6a18bc313863908e60a3454088f3152a18e431787a514aa1b140298a9b143e1e44539428d8df60a3408089730ae22a5452a86ff11d217ac54d41d58df617542f08382810f021c3d9837307de1ed437e881f0e8a021c3d989f506e60fbc3da86fd103e1fcc00f800f003a075427180b88dff1fdc54d46fd810e0dcc1f789f50c4e021c3d98635103a1b8c37e84d70dfd1bf673182b3151102d61a88954810f02d40e081c30742021a05ac6fd016a1cf41cd839f0e111cf60e081c3010f021c1c44709801e00840b68110816b27d405a83e88dff1bfc54786c314b11bfe36286c114a102d605a839f152a1b04544943107051bf637e870907e20e7c37f470987de1bf60e081c30dfa0e2437e83e902f61bfe007802127611bf61f195008df72a5437d8a0e848f45448d8824720151bee3b68a64816b255c974839f001e007405a80210df61cd437e93b112a91bf6317862708f6089459583f08df718d431386e309b25602043c00f002e00740bd80b5010d1bce0ac814d21ed0d9649f894310f620e4b3b836507b91b7e31a8627255a0ea437096888db34d0ca3346cf8d8226ca2bbc6f30aed1b3626085588d37435434d915a8d9705ec3d983ad25d11ade1b583248b631b2c36687ef0b4a16c4988836f0d6d1b361b58377262216a435b46bb99f63e2a34cc013001202da34bc6df2a9d1a2e3d785cb1135168624a85a10a051a1e32993128d0b0f1c15f92b48ccf145c3f6466189061b7c97180b309aa4b44984465d885e2d92324c5f7102a0f243f6463b8e264c7a30ec5fb0fd5186657a904a8c2b17dc2ec87ed0a2e1fba134c5db2b91013e015804f1d3652a212ec25d04d20e222a3d1a50eae217c494879486130c24182917c810b43bc18390d680ff021403f80248a3b190c027953122510046047803d0021145e34193110d5e046a268c5f32985010602092f1083e197c3ec401180224b0a239c0112b4908ee008823a88bb0044b29443180221c22206c0110df50e1600895e686a70044a514341802252e219fc0112b190c6600886cc862f004436742f780221bf207bc01101ed0bd6008877a8547004499142618022561a0f2c0112765078e00887d68237004408d41d9802218ea012c0110049047e40f824e81bb14649ab401f803e047c30a801f023e184406e837306f609820d3c5cb2ba1051e01d8418823f096c0f281bf028e1a4406e801f000a0e141b9837b0702078c3b3830105ee069c61884c1023e130c332874503b2114c2268d691c2a1b646e7820905ce394c99682a304fe30b20eccc3109820bdc0f18641000a386c7488ec708a200cc3348d71234a08244308e5b11fe0c620d3c01f01ba051c0f282f703c61d9c002838106e60c0432081bf034e386c1a981d9023e196c76282f50412396c206831685eb001470d8d71098200ac76391a50cd24cf46da41d98d223aac3368cb12e0e076443088ff0d2a36d43938ec708ba396a0ecceab0d2232c40028e1b038e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159626b88bd11f617b42d1819109b624044b388c1146e264c2b188d5138615944b548c1917a23ec0c884db07ee0ff44608179124a231446889c112d3158c281492592be0fdc1fd8495013255044be48c1917a23ec2f687b10b46257c1fb83fb0ba624844608493092a1ae436280992a82268c4c1839d059253cc492496792be0fdc1fd8a5b1356550404c89d9092a05e42e988c0920323ec0c884db120224ce2b1825a9203257c3648767168a1ae40c883f707fa0fec28088cd11a6174c46381790926270a45ec1910b9224ca2d1c95f102a2a7447d88bd032224042e587af09b60fdc1fe83fb148a27542b181790b4524064af881b152d23564af819107ee0ff41fc839f21b2140c46688d50ba614c40bc87911371225e3d78789112d23ee1af8a748ba70ff41fd87b10bda238a0c8c9011466064447d8a670ba62a724acc4d714bd174e2ea835f0bee078c32488150f12184c2af858b13aa259c0bc896f12b225e42f785d30f5e225a4b3c19913a9225e1fe83f9112d23ee0c8835f09b623ec53688152b16163c13448fb91f6205454e48fb8bb655bc54e88f58c0e05ec3da859711e712eca8941918322299c08089d5033225d245fc965073106460c889a6917b0d7c2f685f1138d0e662fa895c8323257c0c887db14ce23d42ea858b2ade05dc3d883fd07f61fcc40d881d152e174c1cc889d1282135c479419192ea06444ea46e98b92174624a84558dd2140a1afc4d714ae23ec4af835f0b0a15f42af83f707f622fc4b68455117a230c2e889972a82026424a84970b9e1ae45a28a6a8ba30fdc1fd80a10ba2125245fc35f0abe0fdc1fe85c9117e234c28148bf91f6257c1af85850abe0fdc1fd88bf118e115424a8099014255044ac4961886e022a4adc4bd0b8124861fb83fd07f6173c4ad475588a61d521afc5f309ae258c2ed861312be257452b95410132205440e87f307ee0ff41fd8a970f5e173c24a88c106be258449089ce86bf0fec1fb85cf092a231c1fe840506be23d647a89d492c7269c0c989d492c3207440a8a9292bf2404519495d8bb2206c309495b8d7e5482345c3fd07f21a2a4aac80d169120c62f98830928b007c2e0493389ae295a495c41b0e79205e2ec88169253158c53a4817902e184a44bc897253111561fb83f900f21152490c1790be2238a486c419082e0024b6345a38b46140a480c19f13a923fe032808a91fb1d9c3bd48fb89b6291213fc3cf04fd23de008885686930b4c1a48cf0916b0aa49c4468b912e235c29945658bde05e41fe83fb0aca1a2c45a48f58be22a7245ac8d7116923ce545934914ad23a640a8612916b0ff41fc81250a6522ce3b386c88eff0e6c9d2404f861e013a163c2c703a61a8c118403f846e0db416c826f0efe00fc01248a991524924222926c915311442259234912f0fec1fe889a90f71dd4151845d05d121a639889212b950cd64348335066e31da434cadf06662bb2432c5d90fb1218e6438d210eda34f2089c03d2d46044a42ac2b928d11f963a192f88dc712a4a2142b1871a0ac236fc3cb057e0d2c65145e3875a57c2007c3c90742178c00746cf8a56149c87a4667a3420c3c8904639804a044408b80a7166518d61d481868c5f0dd49764627a1ea43f429390f68bc31abcb3a43ff806a017c9db833f2c21078613d805503c1003e00783fe8b3f003c3334011801e004203fc00f00fd145e007851684ff003c13f419d801e0672131c00f04c508ee007823a8ae3003c3f24251801e094225ac00f09691176007845c8863003c218440d801e10321b1c00f06c50d4e00783528683003c1a04319801e0c6218bc00f062d0bde00782f689c7003c4b340f7801e03da17ac00f05e90a8e00782a284c3003c130433f801e0cfa0f1c00f03c5046e007811a83b3003c0ec4025801e00920dfc0592879003e2b884e3001e28c20dec3c12591005ea89858e801f003c00b86df037a0d5c4b984df03622a020dec00f002e0e74b4481bf037a587a251c3a70f0511ce1bc85b50fdd008636092c0801f0084165800e8383171cab487c28043128c26f800f9512003c0108a94801f003c2b88a30801f003c1cf84e2801f274c15f800f10aa18d431786270c72167c2f080c503421b3c23988151bca0702239c6350c5e1c540628193003a4ba40bd84731bb51b3e06286390c4e18d4317859f10d207049748715150e1bc46ee45e18bc2068450145e18326261c0bd92e9003b136c00f400f90aa0f841e483c7001e093c0d089dd136e177416286ce801f18e431386350c5e0f1c2cf83c90bc20f8442a8021058a1b8c00789dd136e26cc37886c1253d003e007801d10c6277c36090c301a2135c05c903c90c7031486390c30de21b044fd48558fea2a6c0e0817b09c520c6277857d0aad20960e9962a882b143c20a80a485d307b4174480b8bc61f6201cc22f007208a23ebc6310dc91f16244850e8f57130c14c47858d8a59b23bfc2bd25cd1dee1d695c28ed3194c32887d08eab01340aa940727fd142620d841d094e127428485c08ea700b4227939a8ea3184423b85908e9b060c9a846df80421b7a12ec00504b91d1e2248cfa895f1fec25745b1901616c2268c57d09a118961e286248e7b1754479401986e60062384c0051ab11c160028e0c8dff0014716438590021f121b1c0ad070909463d982508507) (ReplayFast.packedGroup 6 0x4f124d9c38913460da42ab49b1a00a033c83d49af80d2017c11749ad8c3e541a4d5c5bb134526a60be9334934f4c640fe8558934b1a64b0840ad89de02b24d1c5b92d5e0e224d0c02512ce025a4b0c65d12c22d924cfc5870cb9267621d835293370edc1d88b96933319fc2ac49978f3e0caa301c60317ad25fe1d585a709ea1f544bf9310932b195c35449938bfe13a221dc17d2c8d02ae21d80ab0049192e3da82370c95264607e802480cf019c992404f8cee193c027498f8da23f0c3bd498b85520ad456c433593160cd464a46038c062eea4c6c2b50552318a4c5c33515d20ce46394337997a0cdc584498798ee33b43b68cd49307259c31a47a189de2d9221dc43b00491e6e3d0879b1c4122a611b82b904d912b60029608890b22a4256443b83ca121218fc23705720c7a0fac43b03ea1a3a3b2c4f50ec90c7e1d4831e930316bc5b245dd827217724b3c0a712cd25fe36d8782815b169c27b8635015a045a4bec06515c925ee2e185c5175925e62c395ee92830094464c1392b0901ae0d081ab00d62c6a400c1ed06a6244a035d5bf075201ac18689748fef10dc2ac46038eda2e222eec135004901ae4ba85dd00d6180c2ff81b103422bfc3fd8801157e560c55e46038a662b4c0d881a1157e1fdc55e406b92ea177446483a90fe6436407e81010c06068407f893f0bce4c0cac187d52a7603cc0538c6107e200940b8816d02c615640358922927f2f5c4008bd0919314cc56981a111572f643fb8bd68c030f2446a45dd8bfe177407f936a8bbb17fc9b581a112ea4ab408080fd0bba4c0c0c685332b06029c5da810103422eec0d08bd101e600940d0860116f51e5e2c389788c0303cc15685c503422f642f586f1095e25344a78835119210dc398860526e61a442af825b00fe11fa2eec1a117ae06849568bb5020206845dd81a116f606845c485dd12ea2b4c0d0839517a20ab49b892bf0dda1a443cb859b0c02069a3cbc97503424ab40808b770bba2b4c5e887c31282232449f88c7072a17ec0e093730abe096c21787970132029c2028499080e120423f84d310ea01fa3cbc8ab0f2e17ecaf983c90f6a0ea40bd863529b2169cb0a83892c022d922eec1a117ae06849568bb5034222cc2ee8b7a916706845ec45dd820206845dd81a1171217ac45981c10abe17724bcc02500fe326a2eec5f903424ab42ff85eb0bba0f045c387c3038224dc2b592b904b61f843f1842f0f121bb4a3885532bde59e42d393cf0c6925d60d081b5174522ce2f581c10ad6366237cc65b124a1be4b5e865b12e2537449285e718961be408080ff116625d44bbc4d72a5525d6492865b0df225c44598973aa760fc42fa817112b922ce459824e84eb0b6c13a47d7abba02441c482f129b21dec31187d692e3196c492881b120125be00a8009022d090e00d80e9048524a6494877a92db005421e496b800e21c24b3c0ad0049095605186c304a91d7e3af80ef09f5258e36d86d103b112d6ae69665096922161ab888492b30f2cad84761863a1d84b30465b8cb634d249dc5d70c1213844a2469780c2052232dc65b03262f0a32dcb53124a196c44086f88cb7240426b8901124a24ec5a98901124a196c26f86968cb7550404c84df0cb634dc4ac8d3292bf28fc91e49598be2343435f862d18b124ee1348b5292531d9c283492599b6067c5e1492186d657a2480c8b31a6123ee9f6893a91f31fcc37881bc91eb02bc98648d586ae0b1444445dd8fee1afc2ee48c1a5ea1f0a45ed5bb0b8122ce0d08bc282ef1edc9ad404782ee011a44bc177291920b60bb88f8800f05dc00347c782ee20b237cc68b15f9126635f849886bb172c3b687c686b71bc435f82ad26e21cbc1ae835b25891ba61cb957e8d2f34cc3fa8d368d1706645e14675858a159232dcbc717822ebc5ba87f50b9e5a422e9c1ed1225173616296228b63048c65745a3aa060e22134c5db02f61ed42fb85970c92205413484bb11ea56f42e0459f80224c0a0e6c3c9039900fe18c803e8acb0f141a588888a67179c33a4531846e0ae434b45018a02076228bc65f082d140627a8a7e89271be42d844558a5648ca1c1d2dd0705107e21b80ae87fb12ac0c643fb82724c0c057c0a9015e00921fcc7e70a2d0fde32986510ef50d7e21b8b64865308cc0de41918bce0ca20bbc19102ed0ca62fe859e832306844ea400f8bfa003a0c6c045276a107c32d877a82ef2a0c19481770aca257c0c8818d1362550404c895907ee0ff41fd86e8831b257c0c884fd06be136c0c689632b16163a0c6c95f03c6165c2fb832902ee168c1fc82690c2626ac2eb87af2c5a13241dc89931346426c7538921031a25f2194c1770aca168c0c884db0abe0ca42b18a4b04d2263a194c1770aca168c1af8a7b04d2266a0bbc19106be136c0bb8a3b125205dc1af895f0aca29ec0f18a79032217341fb83fd07f6135cb168a4f14e21afc22a849282ef15944ea85ef0ba614c42808177024a25ea0bbc95f0aca27542e985310bde14040968a25078a04740c885cd02ee168c1a690d9166e0db45508897065114060c885cd02ee257c1fb83fd07f214cc34588d70f5e233c55088b30a0114c62f781910b9a257c1fb83fd07f219243c4853111ae233c28145d38322136c2b18a448acb136c12d856511f606442e681770ba623341fb83fd12d1)) (q (ReplayFast.packedGroup 6 0x40e1998102942f285c5ae4a198ac2070250bc79116752746b6c95be835b17a40d64021872e00824cec9d118211ffe04481748e8f17e4241899c8d775b4435d87ff0e8e32ea504cfb11e6a14bc7cd4701943e2c2a0fdc70103f502060f6808100e51a8635086a503b127f6afc89fd0e3a1c8493e49fda50e1c9c93f49eba47e14bc8814431886215524f1c5e911164b623d6c6230c3e1eb24ecc7b50bfa52224dec0ff05ad23ee0d58b1c870b00440ba42a784660a9c47d8384900b2e8c4028bd6900f316cb3c48018d820e5c40041a3900e2f440d18ce6900f201c4d1c1a1174523665fb9354917f1bc4194489583422dea434c76305bd20de30f93288f1f028404f8bea8dbf088c1f846cb8a22225235bc2a5055a30822e9d3ad09aa007a2e7c03527c50c462f8812d0f220c422dac3950eda172c2da84ed0ac656722dac76d2bc916b607393a286c30d8446c965485ab16b42da82d508e50446004811087f30ddc1be834f06490d862f6878e85e70db435b42eb85d605640a78f3a85d73e140a690fa85ab0fe43f6428b875a179cad589a282070edc14540f581ea040c012425f81fe0404995952b29b9006658086cb09be006455541bd855a06f200ccaf70032097caa6881b0fe6550401e826909b6007c25684bd26ca12ec24d8b0b143a2c1a12fca090032136c12d882f05aa097c1758b0715f21afc50c8409249e2874aa986e685d72c2412fc5db073e2d14364825f2a56576c175425f8be6176c20582692a8205ec3d98b450d9254ec29f825f07e2278cb259427264a318449d855c85d717cc20585db02f61ecc5a289eb0a7e178216ac25b2a8202640bd87f31036007c5848b0715f2287420483c70f0a1014566839525e608dc1798ade81f71bc415688688033137c57b8b07155622fc00c82d516121fd4aa080990d7e196c316810b05d603ec49b92b9142d03ee07d810d2b425a5c561836115a10bae55d810d05d62b7a1b0c3530ba626f2175c7f50d7e173c1ca969706c224dc37692b9293628743c486de85ab28245554289906e0a2200ccaab0bb600642fa8a1b0c25006658388bf0bb6550413485f505aa00f41cf817b13b2288400c8a23078e4bcc11b82eb13f9288e13487f3143a2c2a510c2690fe62c2c15d8a1d9612285456d49d9aa8222fc2ed82690bea0b543f98b0b007a02641cf817b0d72097c3168adb078e4bcc4ec801d05e5276608b801d13510b5632d8b0b007a0e7c0bd86e72bb65774b38969527b60244049811705aa28744ec8b06943b287495987a700a6287e3c88ae8943b0f841c48dfd28da376245fca1d1556206c45f4a1d8bea257450dc4db0b1d081eaa086c9168a196440d85d907421eccaee86e50122024c31886af040d28663fa8b08942f51dc57448a180da08b21ffc3ff11424d22400c6f106c11b2e576819f157503a611b83c70d964c0cad180e91002259a50ac5cf0d7e0d6c068956090ef0dbc11e95dc8b2b028c361859510ed284eaad829e840f081caa0817b0bea170420595132d2a316cae084fa840f0f1c1f783ed2bb6081c14f462d8c5a16562ca9560942312e42a74a0f8aaa156427a93c52c9d28361d586db0ca61f6235dd6d10ffe1aea505c2ad13162b52504cb0b04d3205432485f70b2e1ed40bd85db04d2102c25d94c8940f049c0928b8c8f1f049c3c8878e87d70dbc1f54347868e5862502c2b31801280e60a8d2894032f442578b7a93fb26a408b4891912232524fdd5a327a127e6a3b8b9293ef1b0c67449f58bfe5a824f9c1a1157527c65b386c517a527be0f5822c83f707ec14c49ed935218e24f5c5e726561dc417a403f800a00fa4f3cb190d7e2c724f2c1a103622aca4f1c7b3073e05ec1e2877f13524c024f0c6c316b1277e3628d4693bb028c0508b2693b758b45ec49d98d7e1b0c56749d78d7e1b0c5b549d58d7e1b0c5fd49cf8f6612b42448437054526869ec84ca926b02840518b1e8adb15b449a479d8fea1e7216dc53d05b525fe0f289a0927713bc4bf44998fe624ea12ac2b304a90d6e3fa835a87ff173c24c405987fe500a023c059008d27364e689ce895b05ecb6142fb85f612b21fdc13507f51dfe1e2877e8fcb19443f2499b876a266a42ac23710a9274e1a886ea8db317e436c43d78bf233f21c6c2bb07ad0d961c68364808f19dc023436384d60d8a175c01905d509461d6825087670ecc1da8b7a85eb0e9c17a87d4926b24d457849d1984a1afc61549cf939e31041598bde939f0ab41528bfe8917122cb6949cd856a0aa41578be491ff00dc47f49a38086077228ec5f9138e557a228c4510a3900fe11b803e8d8f268c36349cb8cfe154a30ac61509d12726162839d2b351fee99d94cf04dd1e7e1fb86a8880712ac33241c38386100a39fcbd10ff62f6236ed09304fa4172218c79f0ab10b6e29d832b2d5d07de33c842c81870e749e4826e8183030c060800681630d5c117403f83ee00fc39f8388815708dc05882370dba07b421890ab015502764ab809d0d72367201fc2db03f200fa4e3c7b30bbe156a363c7b50d8d271609d86cc93871944b3e49c18bf657ca4dfc62325ed26f607d896693770744b02479f89ea1e9211cc0370f3e022a04bc239012d1e7e03080652af91b362fc95f30f3e1b324dcd319132a19fc11749b7901e1c524cac22f132a089a4dac55909ea) (q (ReplayFast.packedGroup 6 0x568ca6e85e7020255bc496837f2a760fc20dacced001e097c04387f329ba4cac32c82e126060fcc04981b50202179c0bd85fd2abd097e04387f303220b8467781f98202537499586590bce05ec2fb957b1f861e0c128937f097618da0c8c00f049d021e007808703625af4b168190836b137c67241b189be01aa0c8c4df1a81021e1708087032204040da81b103f234ba0d8c00f020206c41bf8d24836b003c08082e1036a1b9c0fc8d4117b630ac6348d1d1a8e550436180c509b6316c945825b081242420fcc00f0dce04041348c0d1a262f3462f8c1f0dd6218c06280a32072316c85f41b582020b840d8837f035506c6407825e8323021c0d881910202335a0c8c00f020233440c88cd88363021c16689cd05c213f40d886e7199a300c47889870dd647a20d8c00f09fa0b344e6818d0bc606c45d38c4519ca333c26d80c5198e102483441b180d60646406825e810f003c17081010322021c0d88d2f04d2348a0d8c00f0202179cac18d25103654ec1894087801e04046688cd719b2136c0c68087198106460c881a32b0606ac40d89728357003c69f41a3834209a46a441a1801e34f20c8c19119da003c08082e1031a06845cf8ba709b6021c5cc41a1a6060264080818d05c217bc03584db04b6158c0438c99188a0b54667812d018a1724204818f0b42216a043c5f509b6179c080817b101a539c043932b02de55ec9aa89632d7e12120c8c00f02020ea4170819119c63334a9f84db198a4a2c4c386eb0812158c4af419182024c0c04c80a701e6264403581370bce1ecc276852502f6136c2fa826104b6333c20485630b92140c46988c7092a0d3c0f88481117a0caa035cce1001f06d40d595bf054e068c00781f9036212bc43481a10346003c080806b177e1eec32d85e90b8e064435e44af83f206c40d08101177606840d187bb001e01ac32d85e90b8e06442b0860511de4ae425782c9004627e2257c1a10346171c3dd800f00d6196c2f485610c0a23bc95c8191100a03fc25741f983622d0c0d187bb001e01ac32d8101034228844028800836307e40d88b5b03f206c49b481f90346003c2908819050914860fc8b430363166c0d081b11576068c0078533134507e644a81f911f606c429081a3001e0404956806b16ee1be44fb88790342068c5e98b7d177a278a0fcd5b713462254adf93030342068c007810101e601ac4b381f9078e08dc97982bb177e58940b880cb124507e639f81010346003c03581a10bd607e45df860511de4ae45004895832222ca445c483279921ee3c88b92900303fc5c141f9820225ea01fc2bd046e0f2c0bb880103f200fc18c826e90f3068c007819113e921a615d8022904712b437c4191832225d207cc353291e1c4c07c48058bd2068c50c473f83464ab400746b381d6045a0e0c2b5055e2b2a0c8c191034656fc679800e832307040c895b6838306c40e042a783422c6a0e0c9f3054e56dc08081a300d6196c2f4859b03422efc5dd81c101fe2e22153c1a3001e58b43598aaf0346003c29081a1155a2ae4153893d01324c344f246b38346003c9b340f981f218ba2ffc5f913021c4421841a38342068c4de95be834706840d18b8889271a0419541a38926068c0d0873e892725d40d081b115765af40d081a311550a4e50b8b528347124c0d187f3100a0a4cadb953b10f10a4e1e487f3100a0a4c1d087b50bfe56dca6e932b26060bc41c486b32b52540a2ffc3a10fe617fc86c81912771201624981a1127d124eb16880509260b843f985fd27e2208c9dd94dd04a20404abd480583422012400c2bd25f51e3607980248ef30db4b6e437d86fa33ba3b0d2bd2d2d1af644589f88ba71fd440045c38fea28522b6c71714150df6292889081f303e41be43b187160ec21dac56d0f190b561da889485270dc416a40f181e221a2055c293015514263bc887a86fb0df43b0424382fa090a16bc46b0a11003e0d0800f02020b5a2cec5d309d101fe03f92cb004906b635d825a801f06845b4800f03422eea007c00f09ba06b22cdc1a117ad06b60d081ac8b2b03f498680a901e625022b5c4892cf106b65e889752b6e166c2e1800f073e15ac0d68357061a03cc5bd8595201906b632d8bbf0359166e2b58bd68b2b03f498680a90f2d15ae00784dd0ad606845e8450591fa14122b5c1a113a225d400795b70ad60e440c883a10b862f642f5859b0c0a157c5df835701120c340ba8b7b07f616545da459b874223bc95c9543061a2dea2b5c1a117110b0e40788a4801f096c0d089d1001e15ac4ba82c317ae2e240e085eb13b50b0e4e8800f0ad62f5c5e88b890586166c0d3400f834225d4adb930301321674007965f1769003e4ba95b70ad60e7c2e1800f0d792426034832a8d7b25d418686bc801f003c4c9441f883e4c3247dc1a111f50b7e16f8bb104965be216fd1651212476209ac13502760b7a512d189246e53ec88146bd97b22f4435e8b7a93f32f644fc8bc2944733542048cc2944306845ce49f783422e92478c6c513ed17460f5862f2921171609d92d28b3b1714204856b0b4223c4302859d0b3617422d0c8c3119e16821c1c38307630ec4b134a1f8d8234724f7c34f13dd2876241851c912b0f0c1df8c44895f2e1c5c584af1129286e09c835e8a3f04640be851e917f0acc45f41038716040a408c34f1021) (ReplayFast.packedGroup 6 0x2f22099c06b0a4a04cc1a782a9015e01f4369870704ea27ba154c06b02660eb43d983cb0bb614940bd88772bba05dc04984fb17910a7e06588548043040416a802101f3067c5e84021854e0aa416a80f9056a0c4c0cf8bbb0b9617dc3da806b0796176c292817b03d60b0c2e082ab06de12f414f86ed00410c4e0cf8b6885ab04041538ba30bde05e415487af0bee1ed42ed806b0a4a05ec66a84ed0b961f0c49b88e309021704161c13303d60d3c3cc84fa855754fc07e936485530a9c0da81a3054e06d467640f980d614940bd83a9067e03f4325801501f10a9e0358881023908061008077103d0a0e0078cb284bf0abc36280a306ca5682127c00f183907e6414819082070ad408141bb8dae093a095c00f179501ae03580ff185e021e04380ff00d604ac13481bb1712324c0de84df191906f60808c850b9603141ad85d318fe4ab45f841bb810e04ac07f806b192206ec26f80870d922d1408080ff12ed06ee04380ff0256206c956853304bd04ae07f806b031e04aa0d3c8031919063e0cf8b88825701ac07f8c76823b003c59c408780d603fc0078c8680f710fc03d4077a6060eb42f3817b0fad01ae08e84df020201dc035811d010e14945e88bbb100613b409584db175504ae5dd884f034d04760078bcb00ef067c035c07709be01dc035800f1796003c08082e1010e1eec375886303760e7c292811d031e0a84a3e87a700fe04aa0c7c5252c5a1e9c03f82cb23e104760078101073e0e541e28023069a436415087f31026047449b87c31a41047600785ef02f21ebc42c887f036258bc062818f023a0a0cb5a88988377003c08087bb0a4a2b4c16488630dd6008c3d3807f23e204ae06c80df01c2432481f82ab1f9901fe007877280ef01dc095807f010e318c0808c5504d2319c3fa84ed034e158c26d8c4880ff310c03bc12b00ee01fc5e881bb2a8202641348101010e0ab45ec85ed03f22eea0ddcbd1255a021c1ca81bb0bda1e745da41bb84d22f6203fcba300ef04ac1538101010e01dc69384d700fd01de043807701e6550404c8269020217bc15681bd015e01240fc8d2d0fea06ea0fcc76d0b960aa40fc8c28855308ccb1f41bd84d2040406285ef02f20e5415482c30de21e743fa81bd18160d9c1d1407782024ab403b8d2700ff550404c839f018a13b43b685cb1a2a136c67f85630812069cb2087f310b643641dd8cb880ef0cfc0249541014e4ab407980fd013209a408080c50bde0e5415482c30de21e743fa92bb00ee32942c6834d00fd0b0e13481011a590aa62f781f91a361afc2da84db04b50a9e062812b0bb6021c3dd82e1054e208415482c30b1655ba161c2cd139a176c3dd89870dd641d426b956f0dce316c800816f01b6585a154cce702020a3466a42a78202031409580870f760b844c386eb054e2734166907509b6096c26b82a9105e130c8ee91c308824742155c05f279d0aa64c386eb20ea176c26b95db0c22132449042a799aa339c146d2ad19961afc2da84db198507e614687f5118104ae0078bcb001e31740808087001e0efc06285ef02f2093c3f983950f761ebc6708d391a42047c15687c3079224dc4a1885910fe0eec0c78cb3023a0d34141889f0466235460e40878256137c04341a3833e2f5a043c1a317ae067c04341a3810e068c0cf8b7a836b20340fc41b1801e31720d1c0870256067c0d185ed03624cac35c82ab17a106c6154819f01e604041d6953f07160f4c17087f302062eec5e88b9309da4b644a48951119e20e445a833103620b341458b6919f259140578bb4836304045dd83ad2a7e0264956833f176a04dc03e862d0b9205d435c855f0a09068e043812b033e0b840d181f917b1068e4068bd88257003c2cc80878256021cb5e84df0341021e04384d70345021e0d18087001e064462e800f255a1fcc5e5800f0bda031469c88bf1839068e09581a30362319409581a303622f5c043812b034606c41cf80c5036a43646a1969d197906d6043812b034606c4aa0809902021fcc0da82a71a52305c68586c30c590a9e3f98d191a86591461341b58fe6550404c833f009206ec6a141b185c2206c12f41a3801e04ac04385ed034634ec5e68c5f049e1bc415683c3018a1fcc95d9565196a19d460641a3801e040462e800f1796003c688800f02f2093c3f99303013217b43d881a309da172469c95cf0c5a252435c88cf036a226a0d1c00f1a4104ae04385ed0256068c272806a83474ab426b800f139a2e7c61f8bfd0322337c062823311f104ae0d88087034604ac67642618ace4232095c101260604ac99582e12d9253740c687db2af64f946738ccb18861bc415691c109b6288a11ad4d92dad04ae04c85ed0fe62e8c1e18ce718860314ae7894f10ba063c0958ce7188606ee26d8077818a1bc495d80c5078617b4ae786f1055a25344a781bd04b6212c441883510ba06ec11a80e3050e1cc40c7807727ee04a44b541a3801e17b43d88b9f19c6332461f819119be05e41e1810103461fcc1568cd11292253caba84ed0b92233c44e86b9036b123c49441a3801e064466f87f32b9d021e04381a3036a135c0d541b5873e09841e482c28347003c04381a309ae338a0d1c0870346003c26b8ce48347003c4aa8ce0810f06d404381a284c3003c1348d3c810f021c3f981b52d7a0b840c8825f81e6)))) (q (q (ReplayFast.packedGroup 6 0x67c5d58b6917762ed4b2295ed16f6230c1e581eb123e284a0ddcba31996339c67785f1078618b4ab28c430dda1742020c11d2606176c1d6801b0bc602040b080410202008437c817b0be61eccad193650b8213d43a48585102e06d430987c909b606ec15480f902c2178c0dd83b702da4c0cad1811b26ca1ecc3f980210df205ec0fa82350f12153c26986ed25fe1f7a11ac55910221304166825b13fa478c22691be83eb05842f181bb033e2da43618bb482370a84b4089cc8103008437c817b023a17cc2ed87b300364c0cad193650b8213d42c2881702020eb404083f70f062194258877109b61e7a040c11d02020eb498185db00421be42f9801b0132161440b81b50c261fcc04083310236219435c84b1031e07d41a7899b01f207ec0cf8bba83f7096c0cf8b69176a0ac4acf95ec83eb063c08e93030bb60eb400d80210df2046c43284b10be6161440b86b90102058c080817b0f66568c9b285c109ea1d2427580990c261fcc66181331996339c66a8ba3144657b42e488c51196230c468884d123e140c399845301c60624798411b823a02040b18101075a4c0c2ed80210df205ec2f987b30036568c9b285c109ea1d2404c8585102e06d430987670f9255ec0c7834f0862130c09984d706621fcc0dd81f51972308408d8c8c83eb07d40cf8b6902362e220facca718e62fe4361888c8377339c6008ba31996288c3619107031242420c7c4db023904ce13a8a0519cd046e1c883828103047408083ad2606176c01086f902f617cc3d9801b2b464d942e084f50e9216140ba81330a9606b2020c0210df204040b7816102360fdc040874100821dea040c3f7011202020bcc77b094a0c5a09fc17b030a59c49e780b91302024c2a74133a606568c07987970126161c08085e70f6605ec0ba934107fa11fa08dc3f729ba0eb42f380210df205ec080957b1f86046c12c851c81031e7c97c899880831e0c27a8759296100fe04889b2803700fc01086f900361614464833e8037006c01f80210df223541ab8285058a23241e480f312ce4c0ca8f8745103d006e01086f90082161c01f80fd0202235433a8357050a0b141e48c6102661e3400d80a701021d14a8f4133801e010401f810111aa0f2433a8c61058a0a141ab80fd255a008437c85870832150c00a807d01025af4431873b0e9604cc4d78cf482671d2c25e825b121e033607080d91e45020640f93030ef61b6c97c8362808300fc0808041019a1bac04080210df203cc46a8357050a0b141ba881f0eca23244b3930b2a3e169c2d28319086a154a040c133007e033408086eb00421be42c380810bf20b2407e88d506ae0dd43c68765014e4c2ca8f81650b4e22ec18c413380421be401f80cd02021bac2c3808111aa0d5c03e82c706ea1d9411d840d0d3e07d2066c0210df200fc98180f312ce25e42998081a55a13a2020c601007f047419f80fd002a01041a98041046e047401086f90be6176c2c286130fe60cfc09c83a9019a020400f8133027e0af439d81fb007e0a6403884308267008437c8139002a05ec41092c7026626ca040c13908660202066c041023a008437c8585067e04e40da843710aa17fa020c11d09be047402085db00421be42f985850c260cfc41081330be6176c2c2861310421fcc19f8139255a55c41af87e70b6e33d4b668331019a063c1c583b3131a0f740cf88a317a22f5c3b08bb4819b31dc0808cd519da033464a413382721b32020c0210df2047419f81390752040442b858502f61ecc0da898f2ae20d7c27a8041046a3184a8788648083008437c8585067e04e42ed83a902024ab4176885700820d7c2db84372ae2136c3cd83f727b233d402f81ac80d7003c0dd402181fe01ac4408021031e31da010c2a700d600843f98133073e0f1c1f681712b2104ce01082a702f204cc26f87f303460a7c15487fd01f10aa60cf8bd8853f4cac35c93030132040464a837d1746335409685ef09da136c66185630a6a235c46195ed1692332a099c17900421fcc153806b02660a3626f81a383460a3440187f91a890a3667387f519dd068e6a18d490ffa33b20bcc0210fe64c6c03541778962100a099c3cb0bb605ec1d6810129ba4cac32c878302ee08dc5a48876804301ac4408020820718242e04021854e137c010403f82f60ea442b80a7007d0086099802102f2067c5ec8b9302062f420bcc133004201ac13c837d192a33bc08082d10bda51dc5d18cd50622252c09684ed106614dc29a85631bf504ce08082a7036a00840998179033e2eec3e189431072068a13ac2b5055e30820d1cb9317a20ad41d84179854e00840da81330f5e17dc2ed806b02f6335427685cb0f8624dc5d18859192a05e42f783bb11c602fc240876e8267068c6764021854e176c03583cb0042040409987bb10421bac13a819f17a22f645dd82b50bda0edc3b687c323e60fd449b833125721f8c3f081eb05721bb43c483270c5e135c1b695da84eb0a9c010810102661eec3758821130e339c66a828d18021b0495184d70dcd04ce01082a700d609d45eb9303053e04ca13ac19f04e90a7e14f833e84eb0404010806b054e33b467787b3075a4c0c079827502670a2c09942759746335427685ef02f20f2c2ed852502f608dc9568177199613ec2e48275119a136c5118969198509d63d888e30902) (q (ReplayFast.packedGroup 6 0x243c12d45b58fe606422d6d36b0b4b03fc10944098812096a2d1d30b026516860c981fa8b37135c00745998a82163a2bdc9dd166115e68dd8c3705be1aac8ec45758332003a2b9c3570239159e48394fa8ac71bc40d541bd837a137c1c141bd8c06158c2b38603191a32441c18269073e324c2b981bd061a30ba2b9c60303322b7a2b3c9870ace2b7c09981a91669159e0d789868ac7064c59a4561991a350c3b68d26808314d455881a10ac20d541ab804105c515860d082bd2b5a14da2a3c1b1054a093a2a1c30f208914de14482e28a6b06640954533a67e1c02296ccb913aa329a290cd452aba32e228ec7232245141e5ec87f517ad14163c08b5a8a07188c4854501849e1b0415e44ed801e135c55841bb8376596a23ac7b308e912be257892a89d719cca5644af808a1cf2252c4a51f7e1c7c7e244a58e321c947e544978baa156a24ac1a51699000633b8000891f5314309415382a6123c86781551e8d123e0ab815f1e51054e869914f02a63d32243c487221a48140a98f9a890f121c87a81551ef9121e0ab815f1e6512161408c628903200c68c44758f6a068c00f444f8a3216b2226d193233e14bc86d444b8d9e483221bc5270a524492219c36b0e0510c62ec8a0c882b197c4324195832a339a206cbd110062f5a202c52d10750ffe0c98b5687fb17dc47443fb89de13dc08b43f3902a4dd21cbc5f30b0a2572188c2bd19ce206c6a142d585aa5b947b642d58daa113c22491b884975b1412591c908a6472a125c4490896475a0eac89106fa337209fcc2118521fd46134135964a064c5b340a3991a0b54374831081270afc04981b0813f1ecc0bd93032b464d942f385f90b8203cc07f8101100e12c405783fb0ef6232467a82f10a762422049c2bf16f6024c15f8c6509ae2d143648659058a0b2c15f86e507fa17d44ae84870c6217645a2881b07421ecc0bd95412bb625942e0969503aa1782049c2bf058a2f9c1f982bf01461fd4049826918cd024e15f83f30126028c3fa86c10bea027c09f813511ca2dfc0c98b2e827f1754309858b155504d61fe8b73161e092c5b640a38bea024c1f986c10f760b1416580a3073e55042ed840b09ae1b9caed967121865aec06a8fc48147024c1f982c505960afc26b86c10f761b9c05d903d126a04fa049c2a1057e0fcc3f9839701261bb49b884d718a1024e15f82cb07e61fcc1f083e707ca04d416280a30baa024c1ff840389ae576a049c7bb0bea175436084d7003a1b9c04d83ff2a825774080810d2ce2024c04893db0b82134c1c484db10a24fa46d3832a87ff2dec1fec1931659028e2fa82bf05960fcc3f983e5026a17541cb86c10f760b1427784db09ae007c373809b0b82120424495dd027e028c1ff41358fe60e5c1f986c10f760b1416582bf0542135c37381352a8204fc05192bf0f0a184426d825b089a409a09fcb7103262ca209ac4d705420afc16283f30fe60f841f383e505961eec37383fd001e17d4360809b072e02ecb4a85db2bba008407f84db01fa024c048865b003e16141c495390ec6536409a85c504120cac09f86ed26e24b042e58c4c87fb1b0404d839702960ff405d96952ce2316c2ed95dd007a024c048811705f631442fa9371257e1bb4348801d09a61dfc98c84db2c2208b21fed541034a066458743f58c3e59421f9c2cb057e318a04fc09f16590f765e88bd70d7e2ed21e1c99d07861b0c50f43c393be345a1dfcb210d822d3a1ddc9d716c61b045db43b793e22eca1d9cb2513c22d2a1d8c125024e2e421d7c3e703210bc61788fc30b450b1e15682a5058d0e8e16583ee872b3f040ac922087174ab49dc41d783ae140200cc47500761072000c3070eae151c3ca8001125e21cc9d7400f801e006208fc00f023d0e0e0078862832f003c0cb4367801e2ada1b2c00f18190d8e0078ac886bb003c5f1435b801e34421a9c00f10110cce00785728633003c2ba4317801e15e2189c00f0af50c460078c8285ab003c64442d1801e2c12164c00f16050b1e0078c1a8587003c62b42bd801e34e2158c00f179d0abe4df92f88557002400a947b0c69069e63b81a719210aa65ad880316ad0a9e42a84c92d550a7e11b964325cd0a2607f813284eb004c244841484bf135c4174259aa0a1fc2129c7b70f720762125c28906b9091e032843c846b419c06a8f66819b07d41094081819a0202109c00f127107ee0078b5483eb03fc00d41bb8542091c124824b1fd106565e8819516ad063e007818e836b003c6458d410f8634920c7cbed183e1f0c6094133823a137c08e84d700421be408e818f008216142f985db0c262084080801b138a1fcc099819f17ae2ed45c98b6917120ccc12f413399ce30046768ccb072e028c511840482370f3c38983532b1103e64c3819f0c0502067ba80d520e901de1098b608083047426b811d010205b40b0807502020eb498185db00421be40bd85f30f66006cad193650b8213d43a484eb0132161440b86130fe6010403b83af0112046c07c819f17262da45dd8bb517120ccc36181fa82372e8c6658c7719ce33546008133144617243618497118a232c468884d10fa141c071825303120b9c8794041823a4c0c2ed83ad0036577404885e3010205b40b0810100421be42f980990b0a205c0da86130fe6010443286b909b6046c0dd80f90552) (ReplayFast.packedGroup 6 0x13048a1821122620a64199c28118a90c8e01d8322863b0c7489f84c3209e13048a1821122620a64198c28103610c76032831d087a14942609143035644f419e9139007638bc8a08719057a13640a3808b09fa052c18c932f110d0c76260914300ca06ac89e867f0d1a44fc898833d063a44e4866803b1c5e450431f87190ace44dc2b9808a863b13048a181ab227a0cf489c8e2f22821c6401d869100ca1c1419882bd06661a3418e808a86675b5429284d90972051c4118212866306ac89e833d227200ec3828e0b09ae0c8e20d81470c3e172218ec1670451065e0d5913d0892065c89c846d035644f418e8529219a0c8c0b19136864701d419882308643238418b431d80a2052c0d5913d062e23749c28426832f052c0d5913d032e06ac2108075080e11fc33e832109ce00b4028814b227a1c1470586a50ea601ec8a2883b107e1d649c288e103b20c8c9c9842b066644c433884fd22861a1c3c186af0d6a17641d384a3063a4f4a191c1ab227a149429487a9219a0d3c1918392862713fca1f88ad11c20c4a190c02d00a2052c19088b1108601ea18dc31b2199065e0cb9146864306ac89e943f228a108403a840708fe00b4028814b00f620ec9c28321228e1a9c2da91490852109c338852529c506ae232913f035611e422f846b1e8a44ec89c80510a26052c20291288a2706ac23c8f4508be44ec028846b2272119489f84a7005a190c894800f107a12343b944a781b603540a68fe70c4e413a0f3c3d919cd06ae0d58465227e079c89d828f0f09079e0f38513227212ac7f384a701b63d12253ce0b0a2644e40f3849d094e1c1407293e908ca00ec0328e7c8a2706ac232913f1cca1e12141d3e90655079e0d5878508ca44fc732916d227106ae0d584650456119489f81ab1e8a399489c828f22761c1470593e90a7e144c253882e83571d4489b81ab041a44c20d5c465227e1d9c0d590cd0a8a44ec22181e7227106ae232913f035644e49c78e2f228a45041418593028e182c30884e50d250a0e0d58519227106ae3b38465227e1d4489b87051c16110c89d832d00ca13048a39611061e3f9c3c0857d03564eb4141835b138212448a087450c3b0d2c41341aba286451c8a4861d03551e068a1914708ca44fc2c98611229218dc38f87dd1a8a34b427284091a351a4e3e8869322911d9e232913f0ece44ec22191390ea2527c89b475188ca44fc3a89139088644ec03296111fce130c068904e8ea30cc4232803b0452018c04544658ea211943c0859a88cb11943c2c16f1e891d462328f4502de11947a2878108fa382c3c285b522921d442ce85928f0b1364007478188ca3d1411291370f02053c866478188ca3d1423e891688cb119489d8477088a44e4a9280db1fcd1dce987840e8edf13048a141ab8fba06aa3b2c67305021bd448d887300a91196261904f08ca1d943b3c06528e91d9606a8f448ec7114c160913f09f244e2313c0112199112e313844b240a14bc90c444b8a52112a35dc25b14110b460ad81511e7d07fe0ff86ba85630b440cc82b08ec3176c3b140878bb6021c3b0476380421d86abc86f88ebf064c5a641bd85ce06f23a4c56f19a91aae1ce90d883ff1aac0ff92928e832cd40c98b8887ff0ffc5e8470183261c02367c1a90d9d1cfe367819f16251cee59f819f16291cce2958fe08def311c37b4731a2c6457422091568e0f4914940844124d11c0e8f291df088e474a380c1a917391bde58d81a917451aae294852722591a7e8de91cb0882475a337d1bb088e46e2317c9eb245118b627d895a8ad30d3408e443fa42e47fc220920a866710fc1994317887e0c5a207c43f081d0c4e21f8312885710fc2154429887e10a2213c43f084d096e2b4825a8893112412d4447888e096a222c44504b5110e221825a8883110412d44238846096a229c45304b516762da859c81570ae405545e98d3e18ba21bc4370c59159e33785668bbf1cdc4d041e98cf207a2238c4710d55168e07f85a28237002c08d45d182963682275c5df0bd1015602a84ea889f0594227408784f2021a17ac5d105e915362a6875e8033195400c46e98ba25ab22b8c05509d621b448a82810ce61ab437b40e982f603a2055c3cf0155094e129857083d301744f481e88db7176c01b83a48223005408842d58e1a1e1a0f1c92503c6196a125c25b05aa4d7c12546d7a55a003a2a1c6d70a86413418290868a870c1c2a146d7a082418a2b7c56f04b51b5664681b317fd128e98884a30fa11b4e4b889251896196a367cb9b03262cf235ec1a9033e279c5894205840a14a429390ee886f10dc88c852f25051aee93c925f2226156429589250d92196a355c00f0b164d7a32fd0e5040a14ac8e94631846e0e741e383888c5f537c0f7867b0802068a316d10f24b214ac93546058c0a18b438d888f1f6a033c818462d9f6e42d406790328c0b129438f8725217a033c81b448f8be6123a03cc07904b5081e26b8206876f0eec1db46019fa23f7c1838b3b03262e4a2ffd1ab01b241ea2f7c00f278607d49db45ed83822baa2bdc78f0af517ae12d855325f21aea2f4c7752ad9174e646833919cd1056a2a8415083517462ec85ac812f16dc27b80970049133e002933b099e12749a345cb9802206c61345c980ca12e424b843c8a3b1724395851c8b9343ac38f90e88b8f))) (q (ReplayFast.packedGroup 6 0x130418d40b585f209cc1ab82a1078e222434282310112020cab9822907e2206c02d81030e820c7405a432d8c0615840c982b3164d0c6e85090b70886425205ac161023203ac05a865b27d20c6a190c2e703fd0c761ab83f10fe6022400f881b0632196c9f48161063707fc34d82e708950c6667983571bda0412081c35707e2206c34286eb011237b42ea87f3003e03dc2888489020509ce15083572c76187c314831900420d5c15082f907e2206c44282a5263a0e741bb827286330a841ab822904620224ab9805b122e269a139c27304dd0a9618b8135054a318a18bc2b3055a2f9a189c5d509a24d0c4184105820a17542f988c909de170407b936501910be61098537073e0c34189405b80b604c62c685870042084a02dc2c705f20334109839f00b60c34098405b858e0be410980df01b20384150871700821eec02d8313819a151a02dc39f02020f1c493805b25de05cc1c186eb1e163c8c3a595231f723e5426184431f45008601086f885f7017c2e78cf3279d0be616382a106ae18441f842c785121bda161c6cf0e7d0a0e1968282839307242238441248d07269418443247d06ae17d8118832f263462182ad19cd057e35b8c6305662f9a098c2bd058e0acc1ae407b8ac20ad44c3404ba05a110480d40479f4a3ec42208f96805b0894015c02d0cfe012c261802b28024fa4b6a8009097e12e42608299008e3c547b98f571e5a0a0403d81b11ac2357c26b85d50b821b4c278825b0a56003c7bb8cf90f5101ee78a8f731eae0a0414c83bd02be3da449984090586135c6274047858201ec260867f2daa4fa4261874b26aa1aa4a2391c30c7a41a48e091bf22e6438c35682810ae2011c3ed8503238901ee16084c109864fa414c94010012065c26f84d9036204c483491c1050245ca015c02d0986012c33f80290972130403d82c103561304160820f0392130c14c84fd005612e4292819709be13641ad81b1013a01e409589c7063203140d088df20e21b14b4d41c989860a6433f874b26aa511c39e906923820cc48b941ab80561304261867f036e06ac3a59355041e1aa4a2391c3053245cc31e9069238246fc339828100aa1ab462a886b10c220b43b581ca83571304261819709be13649af812b20d2031410782990361065ea239069238246fc8e3820f0e360a64242917280f717e40cb807b1ed219549af84d90d51065e7b98f151ac2357c24b820f05320cc47ab407b832e01ec7ba84ff041e057e7b9815f1e2901ee32982f9041e01ec3c1875b0aad065e7b98f15041e058c14c8f57050231542b78ada82bf0a641998f5680f73d5c78a92f90e723dcc14c828103623154272840918a1012e6eb802d805a11242208f692a4a3bfc02587430dc638fc25487e502163ddc29384e909a2013668680a116a5012e016844908823da4a9280291ee209c422484411ed2549477f824d0caa26147b9867100964be43548f770d02149c7ab81c900ba1042025c4df049d00b67b582c12372549406d8ff880530064014807b046100a6025913b00323d1401490cd035644f403d913f08a6115c89c802d0c8601343aa9146809b01ec89f81ab227a00647a28029219a0554025913b08a6115c89c845122620c4c8a2804d267244a42928321107d01ee025913b035644f400c8f450e0a382c03d82c10ec644e432a8045093a107425f850e80f7012c230913a809700640258f44805300647a281ab227a01ec0af8029226d01ee00c8f45062e44ec0cb81ab227a01ec89c82c100a3003c2708ab0805300647a28317227601440d5913d00f644e41608029227e083c8988679063610ac45b831d06410c6e00c8f45062e44ec0cb85250636050a18bc1ab227a00647a2807b22720b040148461227d01ee014913f00323d140d5913d0caa01ec224913b1262130c7f380cf209d01ee014913f00323d1422d913b0097065c18e84ec80530c5c0258393120a00a403d4393862e0e4c00c8f45035644f4229804b2bee18fc2549140872700647a281ab227a114c3368392805300647a2802909563f9a03dc841062e00647a281ab227a114c18e807b08ae014489d431d8032129c7a243178096123400c8f45035644f42299139074e00b4321937d260a103a025c0191e8a06ac89e84530d220c7489c847f074e4df4482884100323d140d5913d062e44dc0af91290096130c827431780323d140d5831722790e9e348801903563d1489e845308fe19a43b7431d80323d140d5913d08a60c741c9c45722750c5e0b18316863b00647a281ab227a065c18bc15b001d006600c81ab227a11ec231913b062e149c294831d228e4f9c8664317835644f400c847b227e11bc89c8463227619b49be8019035644f41c99137120623840ae8316863b06ac89e85250a520c721c9c01908f644fc237913908c644ec10693d522610c769b790cc863706ac89e85270a520c6c8a34019835644f418e913b088e44fc2209139281213640d5913d063a44ec223913f0032089489b4019835644f418e913b088e44fc22091390caa4be48a3821122620c1ca1d81ab227a0c7489d8447227e110489c865525f2451c293801909fa21bc470815d06310c760d5913d0e0a382c18e84d709be0c8c89c833d227e19fc35481ab227a382c382831d09ae0c8c89c833d227e194c8a284ff097211a424b84c3209e) (q (ReplayFast.packedGroup 6 0x135c00785f50c1618440618113237e3dc4222809b1cc615cc8e6411383320eda016c04f06960d441ab86570442089432886530d461a940c883e301ca16d400f84e90102120c1c1810f06ce16440a1802d21cd043e25693b881cb202c274404f8d46013c0c8807390520fdc171404f8442089432a86510ca61a8c352810f0c22013ca7e84110346043c32886530c2253f430584d70bea1a9435184750cae0884112862300e61fac3f684bb06d60ddc1bc85c104de03940b8800e81cb11d4a89939f00f23dc478a8f2d03120eda039c10f0ca21844027860b09ae17d41078221044a195ca3280732542005c25d84890fde18cc1b583772b9a09bc2c295dd1545005e35286a308ea187c31185c10a761ea41a78016809f1a9435184750ca2194c30f86230c16184430394fd098212e402781a308e618dc31980e50f51013e11086510ca647b48f9810f27f6083c11082250caa194432986a30c2253f40fe8113009e3da406a90688227135c2608d1502261ef42408ccc8227070c83c90f103122dc2087c6570442089435285ce809f12341078221044a1a8c35284c30982013c1fb85d90862044c05d8578809f130426186a5091a083c11082250cae194432986a3009e182c2ed85d50af202ec34c810f0ae2173e01589228ae301ec040404f8986083c11084c1053212e435286a308ea17d4204848d044a195c32a86510ca615c408985791b3a02ec34c810f0b820914a008da70e7a4d0c027807b0b9e0b047e08f631f8e09f438e8c528b9f42b406b8fae809f00a40158f6d22ea477c02790e68af30a6432b86550ca2270c4e6802b0af23fea089c6a50d4611d42fa8409091a173c007858b0225173e0a585d10ae712e42b945718972130426184750bea05ec144800f0ae215ce29f80168ae30a640cb856d805601e47b641138e021cea087d6a506aa4ac4089810f03c9158678f82c12151151e3f9860f12891516947844124e914de79c84452221144e40694fc8a1300a41118f4889e3170401e810d28f1139e6738c010d86332a270d105221e111479b43cb87964fa4a2693dc89530594aca44a78b0a1712242c6e30f92552a23cc4091769118e2318479088e0a3c7d544799f3e114c92d44659f4a399491944639f6a49f4224926488bb3f149398445249d116e22b8fab1f220cf47da445788ae48e4229924288af3994160927c88a310ac7cf8fab08823e42215c42b24721124916442b8582111492d4429847e490a1dfc62b0c3e1dc425143b387662c9c36183be868b0d141cd82d32bd60b2c97c820b0c490eb6881814f23ed0ace2228f88849f110c7be423f867a1104932407f836208fc049807f075a566a03fc77b26560f1c40785ad00fe4c0c10080a90a1101fe3bd932b08520f1c2d6932b0ef6203c63082bd0bce1ecc0bd8201260227ec075824f0566222c03f836721dd10a61e3880f0b5a0404011802111123184100817102c603cc3fb88f4847f16b411f801b277908fe0d8877b075a05ec11f87b301260f1c318875d104a1174a6881d8884f0e841f44411a38e47542228f78881f14ecae64405a092411c2228f0e874f15b44c58aea87273db422291ba86bb11242208f6886671a7c3378443067a4722198c36b28d504ce2d28132838317b40e082b315890cb619683310a5614bc84d4331a8824122196d0a3215e14a482643138ade0c4a18ec1dd203d0c6e7de833d1f310c667dd833d1f2d0c4e2048f8c85f70abc846909b0886429a157c2af21160cf484e42af8882111c84742739f663ef42238fa683fb130414c4103807a135c9db403985f2016c01c81032a82008407980fd011e2502082c2e70e8102d6977969f020e236201cc03905f20a841ab83f11bda037c06c80e100b602d40fe821102ea354403680e7007a58d40a483c719e61a144448105023107f601c82f905420d5c1f88815110a0364081839f01fe03f400d830d18f2089c0448161055e07f2081c10305f222140c98b5705660ab45938cf31659040e17c888517a20acc1568b6919e62dea05ac81506ae2214aa08efb1fa6022410882af0c0100e617c803919e60a841ab83f1110a016c6f6881b016a040c117807d01120e740fa8ca9263a0ddc06f827309ae001406f80d905421fec15284b301b2037c15296930c12183c24485c105f642048539061211e42cc220909d1b4e42e41ee830703262cea17dc0d905420bec854908d0e4e110c84d84c1186e318a17dc0d9088e0cf4845909109821c9c36e8c62854b3f547eb833d1fb109ce1ce82fb09ae1fec261823183ba409480f8441202507760ee9011088640720eec447067a403a01cc2a1020600e41e3830d06de27fc14b403985f2221415280b506ae0a84081822f02c201f401c82f907e2205444280d9073e176c07f80f311ea576c0ee89bf03fb150c18b8cb8820702d41ab805b040605d4036804302060e7c07f801b061a20dc0ee410386ae016c17c80b5040605d403680e70292010c00282a11bda040c67981cf03fa0c4c08c410386ae016c17c80b5040605d403680e70292010c0128005054237b444282a5078e08f408281aa816b0be4150835707e2206c40a87f3110a037c02d82310452020c044801f04e60f1c6798685061a07bc444836f016a1e9c4df968706321074196810305f640ac81a833d2031040e06c82a12aa2) (ReplayFast.packedGroup 6 0x2c1c261838502e20b9c06d8feb08923fb2188c2bd09ae34542fa831105ce05c46bf8faf097205742e08b0702ea152cb6a4311857a14247a68409088205747a58d27160e1cf4b6a817483ff07fc17380d520a60b0482a41ff81aa0d9a070c6a3004e082c11182bd0d4a005c32b86550ca2194c64686e92d3e2084afe8093068a26fc3088c8d07360c0415e84d701c2576405d96710a5a03fc1db9327018a150a070cd15191a0af4aa089dd01c210245018107155103867f8901b1e06198c80840278d46005c32b86510ca6131435286a30ca6195432b8017098e0af43f9801f0c3e135c68a860f013a009c4ca831105ce00a40ff84090a0203847a684411e9514069a28d26862305c4261808083ff00a40708f48804f1a8c32a8657098e0af426b8d1503fe0b9c014813522aa0f54013876d062104d635182bd09ae345424886a50812195c06c80271fda016482a402787aa1a8c0ae8b0719ce349c188807d0202009c362813483ff1a8c15e86a50ca6195426384d703fe470c91e80d901be057401b90950bde40620ffc2bd09ae34542048917057a1954329861f0c461404693873d12e21e8c0ff4501857a135c04e87f3003e13fe2e48d26898f184415e44c5991a12b6374969f256a2082240c36b2aad1096907918522a60adc8444411a37e473422091d886a70d4ca844405a2be3d3c2229158834314040d043e39e8e11148a643b58ca2194c93794f9088a3f0214bcf87088a47fa0cdc749033615bc5dd40c3a9fa030c06c80d507e208d4b0b82968187030c78a9069088a41aa1c9d1dd23a211048e14367a0ea42b484a822305823c8a0e1c6f7033e06bc1448aba82e3070c0b843558ac242421a9c03316810b8e0b4870d29810a5e1ec8cec84df00cc209420f9efe47dc222920483fb07f422482c1246907f67d384411f31070e0e18f9508823e8a0f0c44524c5070e22482c1246105c691e925f088a3eba0b5d1ab235a11048d7402785421a944e1839d2c22566c01c4017802e03640b580270986005c10782250cae19440708f131e223c7c18a885f122213040878f208187038478f8f110492064479394fd0e52581c061416b802e038401384c3002e089432a80d91e31009e013865502d6005c11280e11f15009e13786a50d46194c32886550cae005c0b581fd044a18f40f08f491f2209240b886111f1a070c14b82e310d621849c181c7004e0b849e88f3102a2166a171c67900ba506ca1b8f9309923c6214bc1c304de05c430880170ca21954112816b03c2194c7ca86a306ae0d541a78297137e144c03d42979f1a3e5c293897102c615620e1c22503c205ac32a81710ca61a9435186510cae005c0fe873d03860d3c0b195cd1e623e5c187852f195d070e329865504de05c4308873d03c205ac1128f8d002e19447c886230d46187c0e18f97294e1ea47c9834b0e3a2e820e1c52712e105c600b86510caa08940b581e11f22195c7a482490ca6359c13786230d4a1a8c0fe863d057a1c747c981c31f2e05c47c68527120215642ce8163076905c61128d670cf21fcc00f84c90976131478c943710d621c443088b92706071c30d802705c23cc40b8951327a109be351819102d6005c11082250cae195432886530d460784a7e8f491f2a3e647c8824904dd09ee84a84c924a107f610782212316463c899824903fa46442da87290f7a53f406141fd841e461c1128f5b0892462430882bd0e3a463426480d720b905ae0b581e181c2005a0e1d3c50fce18720b5c017041e089432b86550ca2194c35186a50c3e188c31e816b1e963d747d18f9f00660c5442f8867259a244445781c31f3613fc209848d09d2043c7d084c91e3609ec0f09437060619dc7d293c50f5226fc39e931b18a9070e112865702d63d2c00b86511f3e09243298fa31ad6088435181710386182c308876904de3e9a0e1c6a30d4a07f20b5c20f044a1a8c3528441038605ac7af8d5b02e207f400b82250cae083c7a186511ec209243298f6304421a8c30586110ed23d94137c7290f7a030e1ed8c23018633a20e1c0170442089432b86510ca61a8c352885f12a609bc3848f4f1e9a355c0b8829709ae182c30881c30ed23d543ed8729034634541a880c3092207dc77e42979aae1c2415e85930b221c7428a855b09763d42137c017044a194435186a50c7a00cc72c831503965454122842501363eac1708f0702e207dc0fec5930b3a16420fbc03d09ae17d49b280b92a265a3a0e1c6111eaa341c1ed872906a505ae3528225002e110432a92cd28760c0c33c943700ba506c9c2816b005a14940e185910b1e17d40fb8f211afa35ec25e951283ef132425d8d511a9e544a0e1cc391e3905ae33c805d259a4e14a1d941b286e00b429295cd038613247d68fc902d60c3c79d41c39e3a3c940b5830f0809043e38e86ad04fa19cc37a402d80ba07da015c5852b99005e32b8221041e089432a86a30d4a00b426184bd0056005c2da841103860d5c2c885930b6a007c08741c3899212f432a86510ca620a41fb80e509d20dac1b783ab26120a5cb1940178d4a195432b8225044200b4261802b099212f426386510ca61a8c30586110822070c3b481a308e6005c31b41c386ae1b240e1402b8056013e1c991c8805b195c11082250caa194432986a30d4a013c1ab802d09ae1b24007856d0387))))) (q (q (q (ReplayFast.packedGroup 6 0x34620ddcf01088a401a09ac2e10caa46ac09a8151849a5a0a09ace4d0cae195432889c309025a9401e95e90232130425d951302d5041601386a30ca2194c039c5b529fa068c98d8196805b0314301402780e618440138073102a194c32885130d4a1954351869109ae054435186530ca2009c03981050446135c40a8513005a03ec8ec402d8d4a1a8c32986510caa195c00b802700e604140dd82110446135c30788150fe6007c31e81ff026a00b491e915524724624173824907aa19e40e386d510be1c74966943704c100b635186530ca2195c00b802700e6205408282230d4a19540dd87f3003e183c26b821103fe04d40fc802d250e46648b2928904fa0d4a09ac13524b507fe2fe84c3098212e42348065053a4a844e6854f09021fc209ad15b24be0f5412482e70daa1c740fc925c805b1a9435186530ca2195432b8017004e01cc08281bb0422088c40a81f903fe00b48b3871d026900b602e861f0c460c5442f92cd270a506ca1d93af005a0c0ca19928e83ff467489a919b05ce092438e83d50da907e638981968377084411181bb2426453c8fb91af23020c5442f8911021e485426084c9240a0adc83f41bb89ae2054289869102a30544163800e82a31fcc2b7825b12e21cf46958d091a4e1d241c782b5257d041603984d70c1e1a943f9801f002e195430f81050376358c7bf8f7b08823df40c181751e5e054400741bb837639dc107818302ea1bcc00741bb82b60b04224800f1ce247d40c18174832b484c8fd82c11f05041603984d70c1e1a943f9801f002e1954328861f020a026c228818302ea003c0a780791e71060e9a196d4820b1a8c3298651004e01cc26b88150a2603ee0708289001e2e840cc81af174a1afc5cd40e18d7a0b0c0ca86bf19d901ce00b86570ca2194c35186a509d201cc971809d03f101ce35186a509d2041435186a509d2038401380170caa1944329862100e603ec0958193033207ec08084ec82a7031409540fb8792203c24184b70bfa1fcc00f803d01f64ad4444851e81f71fcc00f82a10446024c15f83e5048604ac06280fb032606640fd80ff156103ee01e8383022e0e141b340e181c2005c32b86550ca21a8c35284e902a655dc07d817f02f602746d4415389d204162f2821281f71a8c35284e9004e03841e487f3003e005c32a86510c422764abb821301660e7c07d9503071204142ce8593111203fc10582da820b00842c840fb87920d0a070c6a300e5009e11a80e10ca617d4328802701361a9400b86570caa1a8c310861f0c46184426b80fb2a820e7c01e80e526ca4f0c05c96710a8e0244082815307d2566c1e382cf137e4ca42698053044e11a4292815f003245e48d8800123d1054e04d87f3003e088c1f0845107125004a6c85c507f5041607080fb2a82135c3288657002e0e7c0729671007a4f0c308802701361a943f9801f0caa194c170969f256a0eec180868501fe088c1058093137e4c9c2ef800f06aa014c1758153072a0a043ab91990c9a462a07dc4d70c22038432880270d4a005c32b86550ca603ecb4f95fd03064ad207dc4d701c2009c00b86570ca2194c08283e1090203ea082c4d70c22038401380170cae195432886a5020a03941f481838176088c22884c30aed04160708027073a194c3288657002e135c07dc0bb269e3fbc81c81052015038601380170cae195432886530d46209c41087bb07ee10c430884d701764d3c80a8fef204e40e4387900a804f194432986a30d4a038401340e5858a5562070c61101c9009e11a802707ee206c37b40278d46208411a802701c200f4aa081831042135c16280fa8307550426b89c301f707fc1d940e1898e1a8c410823509ae17d40dd80270d4a005c32b86510ca61a4430f862301f637b425680e1030603ac07385470972034c4b887a306421a6a0c1c0170cae187c08c81172a82060c2b2801b2ce20c34994833b044d131e3518821046a135c01380170cae194434880fb112613161db819303320ecc080800e81f71fcc16283c3076e03ec04943bb99561dfa11ac6510ca61a8c35280e48377194432986a30d4a06ec072c81f104e0e8407241bb804e1fcc00b86570ca21a8c30781bb104202740dd84d7002e1a8c34883c3046a0cec1a2c3b303260eda19dc21104461a8c00b86a52a82159448b96c1137e14b401c8084846b135c0ff83b32a82060caed83b701f60664049800f046a159401c41ff89ae064c1dd41bb89ae005c32b86550ca2194c35186a507ee21941cc8431017606ec0ff8311049a40241608f00849b12441268c0e8623453c1608f4683ff02ec9a7900483770dbc1b584d7044608440dd8c0f03fe46ac38e89cd23fa132419841ff89220c447fb829513990386410833b013b0b144494027804e1a8c15e86110d461a943f9801f002e195c32a80e10446084415e84d7013a34540ff840909220c441a282bd0c3e13fc0b5434581b2416c83f905108820c5483e885f0982244408790848623130c02c9007088240220ffc5ff2356016406f900481c303847bd807901b603545839005070a41ea070c2bd09ae345424880e11efe11047be84c309823c5c7c280d90d5a3d9c10587651eb1038603c80d505822c1c83f83852011009e35180170cae195432986a50c3e009c150822301c20af430887f3003e183c188807903fe) (ReplayFast.packedGroup 6 0x3a015c1910d5e07d409987710dce0afc4db4027804e08fc21484472459009e91c927d0886496a00bc6510cae005c013802b0b9a1944050809b00f601cc35180270ca6195c00b802b0322135c3e986550d4a188430f83f12dc2088c04982bf0e2a021c00780c1022a0444052873d1f0647eca008445241103062fa9541081656bc1bd81f6814b02ec05292ab02b23c1a043c191010e02ec06080a525563fbc1738c92814b02ec0528c8d0af61bc481b40a587821ec4052813f04660e4417382e5269e387c12b40c19f06036c80540a5a44a0b9c8b740a18d46009c32980170056064426b86510fa60fc416280930226003c04380a080f7009c00b802b07e201ec35180270ca600ac0c884d70ca21f4c32a86a504460b1404982bf014a03041db8c5b2a82064c1d940c1876e031485080c321290296351861f00e6188401582bf0e2a194c01386510fa6064426b807b058a0f0c04982a10caa1a9431184c309720edc0628de121960d9c6ef90c52dee1f743d190c880f701cc35180270ca6005c01586510d4a188430f83f10446082c04982bf076a468c38a84c325360a0485f4073804e005c01586a5077201cc03d86df076901ee039802b004e56cc26486a30ca6005c0c886ed0772135c32887d30caa1a941f88223058a024c06b80c5076d01ce013802b07721a8c32980170caa1944352807300f61b7c22e407b8fa6064426b8269014101ce013802b2b66132437683b92636194c32887d3002e195c32a86a30d4a16d426b826900e601ec050c3f1058a0d1203dc02700561ed400b86550ca21a9436f810480e716d413487d32dc201cc03d87c10f7e02846318bd1191a0314173905681431a4406082ad014a1cb458d8bb5123e02840c040c1812630bcb1182e7062e00a2052c2ad018a41c4848909f0446111478f407b821e2d6a039c7bd07ba064c5ad402b804e005c32886530d461a9403d80a50b6a53f426b81a3263601cc0608223059a03ec01587bd19da04d40d381db05a60cdc14481a9055104d66768339001e0a24154810f83262f5a07dc5f50cae194c26180fa8057194432985b529fa068c2fa86570caa05c408795e90c661facb4f802b0669043e2da86530caa1944a7e84d703464c6c37684c907ba079c06b80c518ca200c62140d7a14209ec061c4451e45030635180a5004e194432985b529fa068c00b86570caa1a9430f80c1132a4c6c2da80d713724ca403480c281af16d42fa93750c664fa426480c281831a8c05280270ca2194c2da94fd09ae01cc0d1931b0bea01ec32b86550d4a084406b8303079a4dd4319810f0cb611a42648197003206dc0d382e722f6470c8e89075122e00cca1d90ed10e20f7409480c081af01cc05286a300f6005c2da84d701ae1bec1ec84e681af0b1c19a40738d46194c328802700f6029403985b529fa035c0d1410f922e0d1a06bd31b01ad03ee26084b92bd218cc3f5969f066a573467a819e81af0f6462180c5174501ce01380a50d46194432985b529fa068c98d84d700f61a9423a80170cae195403980d704460b3407d84c109923c7c84f8445212103ee98d85f52bd218cc3f5969f08660cd4ae682890b0a58a41aa40d7813617d483884c3099212f420886330fd6182c20785c0814b01ec35280270cae19543288653014a493c951916f0066469442f92cd01ae430c26184c908ba49cc94f8223042247b4a7491a681af03ec8f680d708ba49cc10891a70cf250da06bc4c1253e01548d3821101ae3f1207dc223041611748d384c100aa4a7a052c0270d46064426b86510ca653f407d407b8d4a1a8c23a8027002e195c32a86510ca6187c03d9203244a02948db822303223e24a7e84d7088a0b04907921b09864cc484490ff03120f72052ce8722a60c5442f8911014a08447c484450582483c90d84c109724fa491396f70e3a0af2052d185021e489c26084c9084901ee35286a308ea009c00b86570caa1944329861f0b6a53f426b81a32636029404d922123f645440828223042246c48c189cd048a06cc4e1807b00b217248419701241104168fd809b0bea06547c18445026a4822052c6a3004e194432985b529fa068c2fa86a508ea005c32b8655020a02940148e0f2296088c1f18311026b130425c96f70c6657343f540a58d46009c32886530b6a53f426b80170d4a02940078135044601e40078f870f7a06bc0cc8ba4826b1a8c2da84d7014a003c08280270ca2194ca7e81a30bea1a9423a80170cae19548d591b31c9a1ef403c8f6702a206cc4e18481192200d4b0895e9026a25f400a84bb0bb605ac285811682a30934b608ff6814b041435185b509ae009c328865329fa005c32a8289014a06ec8d591b30f7a324437d815083771a8c2da8289004e194432994fd03464c6c26b86a5002e195c32a822304160b340dd8699033e07e42c581ff01f2071a0ffc5850cae194c30f86232d3e12a43d4953483f30a2421f87bd19da06a45ad419f8bea1304a0087eb0b0a3d4a052c6a30b6a0a2408280270ca2194ca7e81a32636135c2fa86a508ea005c32b865505c204d411182cd037616d414496a50d32194432994fd0bea11d432a803d014a02dc08c84890e7a544ca00843f0f7a33b40cf83dc837716d4a7e81a309ae10ccaf484c1099206ec3de81c7852e482a0ddc1bb13623dea0ddc1bb0922)) (q (ReplayFast.packedGroup 6 0xe7cad195db03be1d1c010401b811e206c40c82bd00361f2403f85ad02760a2c095802b017e203c3f987b3073e05ec06293030202008c9e782f100be01a41ef8226803700ac43a950d011e206c2d685e7073e1f6404f801b260618e4259805f00d208ac40d881900560e7c2f387d9013e19842d688750036543498086d109d211dc71f84eb0d41027e01585e7073e4c0c25895da811f00ac2f3839f2606568c047809f17c21f6204fc11f0056206c1f093030b3e024c13c93cf00d2017c40795a307ce16b440c85e70f6605ec09d828b2786027c116832b002e287434e413b823e206c2d6819903b5047e40d812a818b0ab415881990be21bc419483628057206c015936a813f0e7c0bd820105e21b2c0cc81d88057206c40c82bd005601fc15682790ef616b440785e70f660e7c0bd8101019a168c09589472af6031438a809f05e20f842b19072813f206c066802110320e7c1e28569013d00ae40d85ad101e20642f381df004203342d184b100560e7c3b895dd040215ac1e393e48057008409d811f0046267c26a842f005616ba0f3c31f03da00920efc81b26d5076e00d800f00360e2a0ecc5f9004213b20a9c1530125071e98688a70152039c9e88025027200820e2c2c5012609e41f283e10256064c0fd817b26d64c342f288a7004202a40798145004a56142fd87b50906222c363853b04b106f608080ff0dd60e0c79e41a98572595a0d0d3650a81065627b80d282f3161c3ff4145805a161c04485c4805b047c2c2813b005a13bca09954d2dc617541af87f30972007c2a7817f01ed00b608f858502760d3c2538083058e05e43f9860f003e00b4a88802325661de408c814528dd00b609d834f023e129c04182c702f21fcc00f860f0b0a137c26b8b3713921b9c0e283c5105e082410a809307ca0cac1fc8aef028a26a4375802702320edcaed80c5037a0abc016908c82f343641f8820905e5051625c854f1b165bd2016c691067a110c0bc82c702760d3c17996f50656047c25380830b0a135c417807d078a272459b9511028a0c9404986eb07020b6401281190912176caed854f037600b484d417983d6047c253820304120cf42c2834f09ae0b1c1f984df13922cdc01183f101761b9c16f83d30b9630846148c0f0b862f9a08fc11d023e008c109411f82f2047c1a7813b023a0b2c0d4819082f304740bc811f069e04ec1e282cb025601f4104832505b2064c0fd9303015e13a20bcc11d069e0f14213411f823a0d341e2811f07420fa408e811f2c3a0e842d287b3019a0d341e281c70b0204ec04982cb025609e40e281791b623f0c11682432c4207c40c981fb260603f4057819482f304ec08e834d059607140498279019a04ac08f961d0b4216942fc930301e603f4145877b045a07cc0f8817927ca06569e7856b0049047e08e81a106920654165811e834304740d08191059607620d0c2f9023a03341a6813b0fe6076404982cb0256031415e881f1382265c37681df050e21fc48e81a10e5d07660e3858107061bac17c811d069a0f147ba83830dd60be406683e90e9a036c80041c7827615a40ba41bd8e62071c0de8706838f10fc87c90810312180a0e2c34f002e069a0ddd23d24be110c94041b388a60b0492441b186363eca0d4c2cb103e08244cb41a7833e124c354419f802e4be20cad2b30239060688b852b24f505c6907800f02b2053c7d38917222d04fe26e871709be136409f82f902e2060406685a5032607ec08080410f761bac1c188810362031483a8c5b0986543480091d10832036c8e18f75088205bc8ee418189be04720b8c4df0596047209fc4d90ae904d690f92030886483a099d1d50886471a02bd20f0566480a014c057281200a4099800f11fe08940b58157122e438c22090e4826703f40fa85db09be17d430981510dce015c3f9801f026a03ec09941358042089407980250bba5b34032813e826707d401085db0bea05ec244848b0b82005c27a81d90cfe0a242d7839f0805015e02b81330202051a099c05703ea176c26f85f50c2605443f9801f004203fc0bd833300ca10d426084b9268600dc079816d0b82153c01284f50266080c09a415190360a2209ac10103ea03fc373848b03b21bac33241338452021419581c5051632f45fc963d194d015e2fa800f00ae096c37c8239028e23fc1994057826a04cc01d96ea805350248dd81512392015c1228225042208748d79175005219e4019864f2706217c9669321122e439a0a8d40900ca23fc19f8056826b04d426f85f51cb605ec1998e2f028e245c287810121ce5b8c25d800f28e61be417489fd00c6049461b8b78826b396c0bd832300ca46ec836891728e6439c0808189022711e45dd4057826a41b48dd85db1cb605ec10e80290066245c02b821121ce130425c8469044a0a6461b854f010a0cac74b4057a0da472402b821d005206dc48b8211027e003cb6094731ff608940468113235d04fe2ed8021130203ecabc4135a806550401b84db05125baa099c4c30665044e8ba806100ca439c5c291c9287619e443588710f8e22e4090842c821f053c7bf410588860eb207dc0170995039640a960281af184401340c3858a02ea060c39b06a257f40e7969f25ae0392052c2050cbd02867bd91f5051e47e203dc49d008a143c1de407388863cca015c02b0a6a) (q (ReplayFast.packedGroup 6 0x34e153801d03ea0cd401581f5063e034c03084db0115034e069831f03ea0fec4b040d3863e07d44be82a703ea00741ac802b063e07d400e82a70572034c26d96ea81a700ac49281f50286112c2fa85db02f618ec14c87ad0e161c4425d8252815b0a9c0fa80ad01da03a406980e72c2503a6015803703ea15f42c180e90115034e01583a904fe03b415c85f3006e07d407e88ff2dd6034c507893a81fb00ac01b80fd139e5b8a07ec02b03ea045c217819481db00ac0fa801d06b20cd4298800f075209fc1768925057202be3d38143015e43f48da8a07056a0ec2057c14303aa148429982b521c102b607680ad015e033626d802a815f00ac0fa858f0c222592056c02b01da03340fa83a90be615f44c78611015e02b44fd82510ab903b601580cd03ea0a9c00e8359066a14c41d4827f01fa03b418f810b021e134433e87a52d0e13ac71f8864821f07d49e8410b805617cc0ca957d022d03f649281430f4e112a076c02b014e136c05f40e9802a4c02071c2b9045d033626184c105720a62062d34327b502fe01583a9031a042c20a40af80561844015959312ca55ea054c559090e249412d86bb088a18ba053c47f0359028e42b802a812b3e340a6910280830104429401d8cea007201fc0e92ac5007601583c705765b7caa080a725e60ea411b803f012a007410681ed03ce0a8c4d489d30c06360200ec095172600ac13495532a821fcc4898401099a00743d386f90dda07d403383c7057602545ec803f014e166c11b83612c362eecb1282a2803b00ac0fa85db02f617cc056801d0b81025601581f501290266222920680eb005c354404f809e01d41ae91b880ef0f1495b951080eb013c1ae82c11ed500ae0b1802a8017002c00482a280a3114c8e5402b823a4dac109806b00560f241ab888880570644413801b103d0006028806b0b36066403a805100d6166c00d80010cb6096caa0826900560e7c16280a300ee343c1a58099015202bc9ed84d72ce102a6308810e80ef024c162865b04b60b2c0a180a9017e049c1d88b9700ee14e205fcf41015f184479a40a9858a0262051c2cb00a2006c134808080030144035859b03320b14028807500d65504000809989ae5b02000c01b059601441348081000201d4035859b0bb65504015817b003e0b142f9803d26ca026430985c107ce13bc5dd856f021e3cd204cc5f30afa18446c4809908760d4408b40999e82053c7c4400180a201d4035859b2a8200f42ed802b003605ec48b82c50332026416285f30a4a0b2c30983e726ca151c277854b0a9a2eeca91856f035a083c7d88217041623647a68f5f00023eba04cd5410be600f42ed817b0afa14f49e8835101320dec2de85472b5d02660bd81a0812b06642cd40818a0e2f4203ac4db00a101ae0289541007a0e7c0bd81f50ec203fc01080f326ca136c034c5f307c216142a3802d135602444a040518596047c0c883e1058a054c9b58021028a014407f8021020200ac00d839f02f6161c044817901e6071c07e86e706ca17746bc8f1f012a26ac1c4836927e501469b580ff02020b2c1cf8051038e13a2028d36b059600ac00d805109d24c3407e80a901e6009403e81bc80a30b2c9b5815302560a84015818b00a2038c04c930d09d1014616280ff01260b2c00d8101057a16d40c8884710924ae446d92bd2a86063c0da80a3072208cc12a81c506b500ae01f802b00424daa015c02b007e01a40868b8f007e00ac095819900a101a6015803f00d204042bf813a80d301a401f807500360e0c3758081003600fc015839f059604ac0c8881f0332014427481c7038901462c3805080d302fc062802b007e01d400d839f020203342c3830d06ae21d409580ed261a02bc0e3806909b201ac0c881c5103d03b609f84e8818b03fc05fc03f26d501ae113822f008631e2015c06b007e01d4015936a80d700fc00d806b255a165426a807905920d8c241930d0bca17e425884ab09b216d415e801f0d8210ec20f842a80d70e7c076800f00f201ac05f80c52bb6169c033865c817f01ac076800f00f210bc2fc8075030a019c05f4185807e003c03c84dd003618542aa80c101590316062800e80d700fc076800f0126047c13c804115ae01aa076c5f9007e01d400d839f02f6040417c80cd0b4a03cc0b1819109d20d94373818502a6047c1f0817501fa177424481cd030e15dc2d385ab012a03b49f941cd870a02446ec89ab2a71061603a80d50e6a41c40c295da82c704fc095413b80f22ac208fc2cb075d00fe03a809f0b361d84308802b023e0f7c0b180210bb61d8430486110fe603cc07f81f52a820e7c0bd84d709b6577400f803e823f027c2cd80750042176c3b08611005600e430487f32a8200f40fa9365020203fc1cf817b02ea17740e3809109b6007c2a3934313560f8412540e98332180a062c075017f056c491409f89b601e2035c15b01aa056483f404182b61bca015c021069a513a00dc01b00560b2c0358207032100aead193030bce0e7c00d87d50f661eec0bd83f1039a0fbcb2583c500821d84015404183221c5c020406b8036179c1cf87d50f6605ec035954104d207d4ad1953b07e25b7cb2583c50055023e05280d9065901fe29085330a3a44aa015c5f50c26136c28d94eb0ae624b42c78c6101d6157200dc01b01d2006c01585e70f66) (ReplayFast.packedGroup 6 0x90c07f85a301e60e7c9b2802a80fb01a404f80bb269e0a92034c09f01764d3c034807d05023fc419e8ff280fb405c19e902880d340cc1408ff480530984134820f01da169c2db85b909ea1524034809f031e05e40f6811f02da0224260802d086a00a412a877d061a5ada014c18f02f208fc0f6816d011200b404180390052147c34280c125de58ec37383772bc6075a034c083031e03b42dc85b7041e169c0bc82890a3e047c2a484f70b7605e4144808300fa00940b0816d01121304016809f00ae10d4261811b104205f406e823d0536080c184806882fb58ec1e882ff03ae09040d5411b804a05e408d965d134e09ea076c16102da022403e802d0106063c0bc85570f1612e40768287004a05f413f4287811200b40b08179031e155c3c580ed097205b40bf827f84920fc437b427b86ee09ecb26420f811201f40bc818f036a1fcc0b080f7003e50440bf8689041d09a6130817901120ccc016826884f707d4654811884c3015c130426980720b1a130c08902f205840484055adfe015212fd1f5067a481212cc67f04af015c03a425585fa1f2a064c6470191094eaea8305060e447a128d1f7088e47d2064c7250acd01a61048203134e01a4064420583aa13bc0bc818f1436197407b801f04ea0812126c18f00ea067c4e5409180ea067c4cc406981760244958402b80d200aa0a8c15100550396072802a805300a401542498a8e00aa06bc0d70055090e3b0802a847f2214015423b864600aa081c103005508de1cc802a846b0ff4015423388e200aa109c6db0055083e2e4802a8417564c0154207891e00aa0f1c1e300550816257802a8403125c01541ff872e00aa0fdc403005507e6abc802a83ef097c01541f384d200aa0f8c499005507be205802a80b3016401541ed92ba00aa0f3c8f70055077e418802a83b7192401541d989a200aa0eac73d0055074e364802a839b2d1c01541c7968a00aa0e2d53f005506f6aa0802a836b553401541adaade00aa0d2c37f00550686aaa802a832b509401541918b2e00aa0c7c5f300550636303802a831715f401541878b1600aa0c2c589005505e62c2802a82e7160c015416f8bea00aa0b1c5d50055054e2fb802a827f2074015413b903600aa095c8150055047e309802a823b184401541158c1e00aa087c60b0055042e304802a81fb176c01540f98bb200aa071c5d7005502be05791bb1cca3db2057c453067a3da2055cd490f2232f204fc4d70055007601585b90b5616cc1c385bd007e0072033c1a5076500fe015806706f618441d187b30f6a00fc04f80ab003e038ca9480af07de0fb410f81a5058a135c3d983b30dce35e2033c03f013e02ac03340e3805602bc01f809f01561ecc2c586eb01c603f40b980f91b0103f601587b30b161bac00f816f1b0235941ec898681c700ac308837b114902be015803f013e02ac308837b015e015c4528474815f00ac01f809f0156007c3d987b5015e003c2729528815f00fc04f8079015700ac2c685890229027e015861106f6027c22f84dd08ee11ac18582e10f661ed40d180ab0dfd027e02b802b0c220dec04f40ad834a2d5a04fc30b08e900fe01f82e1013e00ac30886ff003e117c23b846b01573af476e91611d49027e01587b30f6a0a34015803f0c220dec185403f805618443b0803f09d9019e01584df08e900fe015803f0b12007c3d987b50332137c040403f805616ac0c3803d0c221d849e8896f2d7600ac2cd87b30dd600fa020c5c12a261aca00ec61309b6151a002c02b09be00140f682b903d60c7c00e81f5075208dc0bd833506b2019c05580fd008216dc2dc8389052225fc27b809e808300ac00e82b900ce03f40fa800503d60d640f781ed063e0ea42ed80ad0f4e26fcb43804125be15f42c1841d00ea18443ea80e8808300ac002806703d6007415c81ed01fa02b43d385f303ea010499285548083019c00281eb0f4e007407e81f506b20cd418f855103ea25f402040ad83ea0d6419a93250056176c0bd809f0be6155c2ae858308ea14fa055c1f5000a07b418f83a9046e0dd41c089ec813f02bc49240678056019c0bd83a90c960f3c2fb827f0f6a00140f682b903d608dc4d495b912ce0a7c9b04067805605ec1d4864b0bee00140f580ab2b724d82002c1f5000a1b5a02bc4df00550016015805703ea0a9c00e8359000a038c00b831f066a027c0568461008211b40a193d10be60fec2a993e10e79015e015801d015a001404f82a703ea0cd41ac810b01c6005c15c8227063e05ec020814300ce559c2f984cf07f617ac14c873700ad042e01580e3057217a426f899481db00ac2ed817b1421037626087aa81a7056c88c409f805607d4956800f000a0a9c00e833506b2034c4928143013e3cbc0d78a0681a700ac0fa82a7003a0d6419a92ad001e0014056857d0b061bac03c80f91f0d001601580d3015a0a9c00e81f5075208dc18f82b901ba160c2c4846708fa0cd41ac89250dd608a400281d301fa03b408b89a9079e1e9c16e868f047602ba07ec1f50dad03b600280ad0dd60a9c0fa801d124a0d6419a83a9046e045c4d483cf0f4e0b7417b80ae81bb0ae418f80d303ea08dcb75808b05320a5403280dc81d30cd407640dd802a02b4153801d03ea037419a835901d103b60d1813481d300ac1e784df0e224b1c0d180750269)))) (q (q (ReplayFast.packedGroup 6 0x12c12d811b02821124023935f2a4a076478686f9009905067d282c109f248ca08dd409044a046c220920d02ae04fe48b9114823748040ab805d922e4422025c14b24c2046c7d882232812084410e91df247e467c8b4805d0cf2012c42f92cd286e506c85784c90385012ea9e8e5900960914b60411ba4c2111427c923e822f0de41b883ed0ba1040e92b927b088a3f3a07dc14f29a64432057c67f00e9014602880ae81df110c395871f238103a607480ef24ee1c848ea40ef8e561c7c8e740e9a4ce472c391926c81bb49942228fb481a719ec03a405181a6112402840d39ed6111c7b740cb836206cc9428e652481025e04b926d246a39947d340bd881a2e8a04bc09708860a3c7cc40b986b203a2058c2490b82047c01fc373007d025e7de8445249102560fe924103c23eca047c3571bd901c6279858e8053008437b400988122d42002c11d0012001409f813b135a01d4aa386e70d72130c26082c51392126c4ab931900520194115822f05de0f7c12e40298012001409f84b9021604ec37382c5135a130c260849b13924c6408a842100ea55243f9801f087a10ec4c193cb001e00a40584009800a04fc09d89ad0256551c373954900ea27243d282c5066600242ac8971086e081c19e844324c2443401c85328013001409f9549027626b403a812b2a8e1b9c4e487a50d720b144ab81150216029c3f9801f00c202f42f0838d0dc24f9437e86d902ce050a002d5490e8a023c3a295490dee002405380050dce2084051805904ce0ccc31d8196800b1d14aa480090dee0a2405393032d82099c1998071021a00140cb40718dee552400480a70e8a0a2498196c104ce0164085817b01ba092425d818280131d1437b82892a92130c260809500260054004806500e210e405c810d0196001415596c9012d02e607e83a5022e02e413395d6812b1bdc0bd87f3003e03f4085874509721704aa4809501fa032c2798982812b1bdc0bd87f3003e03f408584b90b82130c14480ef01d6050437b8289001e03f40bd95490fe6007c0cd809501f6399406940fb9e3a3cd40c4816d174503be4be9611001a084a05fc0ef028102f608a810b0d721fcc00f8205097a02f42e040afa3ae3db414791c881533ec4941828f24c1023e057808f097a01d44d687c90cfe262408a811d02161ae405485230492255c10280e12ce502be04784bd00ea19fc4d68989021605ec05f80a90491023e03a89ad0f9204ec08e867f131203ec32892f90216134c0d485af0b7e51c405789710dee3b9c04789170405040638693808197045408e89890ee21b9c09d87c90f9a075406580a7087a004caee86f681971b9c06581010235032e06586e6817b02f437385e3019704ec37b40bd823a02a4053805f099202f416289c9066600e4a3940bd81ba13cc08a811d0152029c2d7805f13061bda054c0dd09e613bc08e865125f203ec4c4807512e226b42d7813b0f9a02a402f81d1006e0792054c07503ce02f407080a8817b029405e80cb032d02f61a080bd02062a8c136821b02e9080e0cb804e81bb047406e80fb131201d431589ad0b5e04ec07584fb0122079e0f386f683a3088c10e805904d9037608e80dd0dce04ec05386f70512046eb60930281e32734166833281bb0474053810b01e226b409d82030c56029c2db84d30d06037427d89170ab101f608d807c81bb003400a80dc81e3047405385bb0fe6007c0e8812b02760b144e480c1066603c431893e50b5e00e457a41d1823a029c0e8820380b2028c37b41d1822a074437b820304ce18d2101c11d12e2029c37b828928e6005403095bb011d07462db810b09a60474053811509ea13dc4b188210fce1bdc2ac80611305025e03a86b912ae047404b85af015e060e053818300c600dc06e418384720cca06ec08b03ea1bda057c115023a042c3718485292d025e04b8075015e091c9f4822a815f042c08a87f3003e1ae44ab818309720924210809700ea04741eb8cf509ea1524a218963104218ec36687f1134e0dac1bb822b137600a44be40978d72255c085933b04d6074410184b9049202bc67a8096815f01d408e824727d202bc06e819684074cec03a811d014e0ccc10182398532065a057c0af237a475c1608f6e82834d0c0a040d3801e05340699549014e031603780c4841f4f2c00742078c5e081c29385292211081e22a9100840b255c15c8e3483f73e3c06a908e8213063c11c40a98cfa0884340832b0ab224942258335154604341118109077a027c054800e82a301141de40e183ae07ec07081510ded0386111809f0e9e26b427c81d708a20a2407041fb813e05bc0eb874f0c3e090c08f80f902c626b420b822301c211420ebc1d70e9e19ec33e8223058a0814a8e820703fe169c1f283f508a2027c2d781fb06890816162822303ae1d3c010816f013e07b44d6834508a1075e30f809f08b1070e2a29252835705bc0b1811e82fb027c27c416d87a6070a08dc11b242211048fc411b8842110c12840f3936a2d92076d6ed0395020e01480890106027c20c93b502c206d43f9820480fb097c903406b82fe09da015c08902f2063c0f6823f058a1b9c1a28026805300a4035802b058a1bda015c261005200ac035808902f2027c05d934f063901ae035828880570824044808302f2130416382c50126130c03e817b01fa) (q (ReplayFast.packedGroup 6 0xac04f80cd09f200e4027402d80ae03340cf402b88c20962004c05702f20024066802b005a07fc126809100ea152c0eb835700b202d410e809f0072092a02cc00900ae03341ab8179049a16ec2d38091033e034c00e809f0db2020c02c8384810705e40048057019a093401581510122152c03a81d703fe2fdc016808300720e4a041c1790012015c066802b037a07fc035402b89de0932004c0090106108404f8179005603f41cf824303ea576c0b080cd005a03cc4c0402b828a033400480ff005603d4041842102f200e419940ff810610840bc81610f4100ae00480830842027c01580f5813e11bc0a3400986ae0022035c6030e82064c28240098012041c03580e3036207e2035c17902ea04e400480f502fe041c07f801d03fe015c066882f035e029cae984c306ee571c06080ba801305e40ba80e7003a07fc0c78057013e01ac066882f014e021c2a58551098212e426193432a72076c12480fd01961f3c1ff85070e3e1d7c0c9800903f501ae0bc8175027200740c7816309de01ac07b41b1813e05e40ba813901ea05fc00e80cd035f20bc0538115268506a61498193178621ec5ec40bf817e066443d404186ee0faa01ec057023a090c5838079007a015c08e8243174100f602b811d04862c1c00081f3003606a41f881bd007a063401f80fd02f603640cc80811e4e12f41a8804083533de40cc8080803b0dcc00e407189ee01c20cdc4432131062e09991e68213062c0844183819a01d20bece431b9a1e8a0b8d33f0b622f0a0b6c16d02e233ac80e41718a4e1cca0b6cfe5205a14a4811416581a20bea0adc66b0d2a4e5c0df4123a21e3ccc73291008237099405b40db92de51d206ac3b1195a048c5e040c5818a43d2039c4e101aa05640398f3081ab43d41478f2e818b43cc22190f88153003c09a8171029e442c221912681370fc410482f31a1d021e043809b1d7e0b04749409b88a6399474740879ae635bc19e8d6680bb093c7bd402980ba026c0148463015206340878087013e003c0bc81872a46105c20c8623001a13ec05884bd0aed02de01f810f031a45b402285190956127416b80b10c460314075817909f5021e087818d0136052c8b685190956127406280b08053015c02e80b708a2043c06d8179023a061c03680d300ea067cac7862b0c3e00a42518357050a0fc40498bf7042e0354b70809f010d036e036807909d90356925844524dd02de02e806d01b6549481084492872409a03dc67d04ad01b602e801108c605f4228405580f613e2008c05702363ed4069811b1f6a027c06a800f00ae04747e2810f031a3efc008819900aa08840cf8f7100a6563c39187dd17a9015604d8d791f06053ca8985991e71004602e809f01aa003c08d8fb528723e4425e8f1f002214dc0a7815b1f05004625e857702363ed408e8fc50b6e122425e8f1f00ba00443918f7101ce50e47c88217007a4d942028025048a01b402a8f608023027c06a800f02363ed4a1c8f9100ae043c0c68d79013634540d780110aee1024110803d1f0602dc0008cd309e2174a0adc22101b23dc208dc09f00ba1a448b680a881ab035408d8fb481ab052c02b809f023a043c02e8f9f046603547c8411b830e043c08e81f9013e06346bc805d01361a4405495230832105c2bb800d0c4618b206ac05d03f205940cf86d30a6e14bc02940119ee21cd406c80111e3d031602280eb074a5a2a05fc19917b1017602e8259080e116c06a809b1af202fc79c8fb5023a063404f80570972130426184a51e3e34540c484092a262ee205fc10f00de03140a0814b017d035673280d5098642ca02ec09f00ba046c7698e990caa098a08dc15b00ba026c25c84c302da046c100952326be40c406790b28237026c08d890c82db015c02e80af2485017602e815b82b63e420b3c51702de12e428640df897e027c25c813f01bd056e04f8d790136055e417811b82de12e4287405d80ba013408d414182de12e4058411b80ba114c04d8ec5023604fe25c809f040220ba08dcec5013605bc25c809f01bf143c48640dd92da13ea02ec6910136115c02e80c509da1a4422b811d0486441c92780570986130484886f70312071c0c88080818b043c0c693fd0972027c058800f030e4e7a02ec10f1d32026c0a580c500b902a605492431f220a3c91640a981ba39942218f9e80bb441c0a68f908097027cb604015802a02a4025814b00ba110c08d920d043e474c06c90a32dd600d406f90228237053c09f405d8296046c900814f00b9046e10f91c501b2425cb75803501be406a00ac0a9008e052c01d801501165bac03090af223e046c10f80d90e05046e023814f24310056054810f0a32052c01d808b002a548c1d296388153012c02380a9009a1194221828f1f2d013628c81f68097011c0a5928324d6012c7dd8445248e043c0a69125089e146402280e72a460e92025c04b122e4492025c0472506053c90e96bb043e017c8f280d92171011e0a5855f04b6011c025804d028249ac08d81c88283157c223833d2466046e01d8e2f011601842ac865b01f21b4a026c04d1f4a111c7dd404d8892114c935404b82b6011c08d818f0282361418c8d83009a038c0254141829623fa08dc25b0d1501366c28d83009a058c9a181de809b011c4178318809712742e0854b05a1011e2af809f04b2) (ReplayFast.packedGroup 6 0x14c003800329f628942219192800f44342219102800721ac43080a7043e01f448b8053004a51cc02f82fb00c6004c01b8057000e07745f08027005e110c8c491550062000c0c4812e8063029c01288eb048a012a017c63f014e0094a398063006e48a4754919322b603240198e59234a072c931824503760b84b60936512de14440f8400790d621849878871014e0094a39805f05f6018c024808d005e48a48c9915b0c8600c40dc81cb000e0b84090896f065e003a017c08d10da21144358861088646248aa81b90c8a00bc3e3938302520914063827901e1014e053802528e6017c17d806300921cc492c92372232465c0db864f006623b44358871261e218472c81cb048a0b844b784fd0826123400796c1024208c404680068087004402880a70012087c03e84ed122e05740a79119020a03ea008c05100a60b14008821f06a20d2c01284ed007e06342c780432a2605ec16a81711aa6048c14784e0808700942c7851b03a6015c0378029008606f425084c4808700942c7851b03a601bc01484ed00ae120c0334011804a13b402d82c5007e04740c6858f00ae045c035851b2a26074c021805d02b201bc0088725007a02b2037c057093e1b9a02ec0a11cca0172021c0431f020264050404389da053c039806f00864344687814280df5b6c116406b804a13b408e8117058a163c10a803f023a063401296bb006e146ca8996e126ca06f4088405b823a009404b821f122e027c0544053823a00940288053012e087c104805b1546047404b803f031a00942c7805702f604344b282e3017202a41798069838a1284a89405b823a025c10f8135041208540c680250b1e015c1718aa3015204349568335059a0bcc319819d038a146c0bb4053804a163c02b8053017a06642764053823a014a02cc11d00ae068c029c9650ded01462e3802528e60ccc08e818b00a20fc449280250b1e171c02b806100b22a8c4b284ed024a02f2028c02509da171c028805300c2016687290e3088643a2029c33328ea171a028c0250b8e51cc199803f023a0634012858f0b8e015c02f80510266014c72a906b2a2606245e884bb01d1014e01f818d004a163c02b84431ca241a4a89818917a212ec07740518b8e017c0248333043200640db820d004a163c27e906f239645dc8de851b0c9e00cc0278127024250ec435930f10c21f1c1378e59011a123412296c11ff9013e49281d30cb500e60b781ee805713040c6811d0c66054c08e810f09721304015402d819a4fa2015c7eb08e612d2012c009058d008e0c092628043067c069958e801300941ab80210046061c02b8009039a0394375806b073a027c373834501764d3c81c4009804600ac0168009005600941ab8021004604c402b811d07e2013c104809f0dce0d140144009813e00e401180090a0604c402b819f005600941ab8021030e05f41a28417005205a414180d7013500e6011802b005b0474355402b804a0084004805703521e9c015809f005900ae0158022805b1b9c1a2805280570474142402586ae00940118131030e002402b81d300561ddc3d980f902760e841f683790072074c0e3865907e20b14016403990ea05bc316402d81f21ecc0b7809f0dca0efc35885e101ba1702015c13b06ae074c0e3865900460fc40c380571f860b1404f86e4804300240104025801200841e38023030e015c012813b2aa6574c04f81a4804b027c011805b00ae0afc012811d2aa5009605d934f0059008e11b80cd0046027c0154023804a088c011402b80560024010806f004900ae011802b097a130c02f800900420094061816f003a08c40a384e30a1d00ae028800900420094061865b0056016401c93e9058a024c0378069054901be162934e80b3008c004803b0836187c281824702c205b4068832c80a3008c0048021004a030c02b802b0982132411180390076106c15f93d880730bec068823080570094004802300420d5c0c8823501ca1304111816301c60e7405d8089028e08c42648164804b027c012800900460d5c1f88971025604ec01080572d4a02ec1ce92f32a221e9c01c8697014a4c640428cbf197a32e465385c318750096012800906ae0fc44b8813b0042015c06680052a3e0144015951106da0dbc016815f079608c4069895880a30024010934e805b1b9c1a28ffe805704ec02b86e7025600243d3803920063ffc290861701550096011803b00120d5c1f88971025637b4010801d1c5e11bc99d841b0476140c012809d01750096237933b1c5e09c49a7816102d9008e02c802d02de00ac1a695112566008c0ba8ded06e601140738137004a1f1408c402b805600b403780cd00720142037c09f00b200b400e80cd011e055a02cc02d0056002405380590216045406684b9010e4fa41ab80b102ea03aca45806f00ee052202cc02d0c19013e1e2832706da4362016c0cd02de07b404f80090042015c016804f023e001401483dd0ebe0ffc0c986bf16b5013e00493e902de07b404f80210056015c2d385a90b56058c48684c309820454065835702ea039ca45806f2daa05244d6862507fe54e4302402d8056029c016816303ed00b604f802b014e4cec00e816f023e0f9c0ba8459105e09d445080f68057015c016804f069a00ac03b8681030500ae0158058809f00ac027805980ae03340708074809f))) (q (ReplayFast.packedGroup 6 0x14051802f0085003600a800702e6009400187f30da2003417a80da801b000c3f983ab0416005404f8173004a0034003800f2af6073c009806328e5004e00187f3003a08a2006c007002a05cc012809f001e000c3f9807b04ae004c340801717ba18ac00683ab04161e0c0e78019004200dca6096eb0fd10086012809f001e000c3f98227003b592c9e5401980061fcca9d93ca802b000c3f9800980721bdc00187f3013e002401c820e800f000c3f981b5000e00ac00a81f32795005600380190056000c3f986f9004e02fc00a40198052001e00187f3019a058c0d68059000e015c010401380ae034a008c0570101003602b89ac8017015c3734005804a2aaa001c003000a002407e8aaa800b000c07e86f68007001400480031555001637b8003819a027c011800f001a00c4009800b01160184008800500460034005808b00c2004408e816f00ae008c006800b0116019437c825b003a05ec001819900aa143c5e884bb13fa00060008b10802705bc011800f001a00c403c8013005a047a009c023001e1be427e8033162200640008565002500c6011800f00f206d4084802d800a00d2006c16f00ae008c01680cd013e20bc018811f000a00ec006897d011601842ac819f0066035a01dc16f019a027c018811f000a008c0078079006b01b4019c0570046003c0cc8b1100360f72018c0cd0046027c0078079105e047400889171f320664089402f80ae036c06096c0805b027c0168023001e06645dd402d80ae008c066801f013e003c417807903322ed4189800d12fa000a014c09f0012083a013c39f1a1d0036005800c80470024144401f804a163a009c0250286004c0088185177604940968ae2802b00540b8802a802b1e9c0048143002a0004015809f003e125200ac00902861e9c06690ef0056011c88f811d07e2005411280791e7d005600a84c301b2413200fc001058a02ec4ee8fe48033001401440118046007c00c80110296009c10f80372dd625f40c5802d01b2066c85d402d81b24292013c14b003e00640088013006e25f40a7813480470094276401f804a13b40088025044a088c01b96eb0026053c8db80d921110066008803b009a027c0d5841880230044012811b004a13b401180570026007c01380af033e1a04081814d1f4e00647b2401f8022043c0c68025003e004c348814d005a025a011c011021e063402b8025003e004c03a8023012e13b40a6802d9b0e15ca013c14d1f79008e026801080330c3c297813c802300440658023004e3ecc9428019013e4a5c942828f24c63b3400f816702de13042619295252242c43208757005e00b4a08882e805f19ac00991a10cce056c94e828110de225c47386ef0f2500667d9828f24c63b3400f84c30d12027c09f90b1001e006421e40278022009c1398453089249b2013c0270196007c06f40279b0e114c76d40238022032c00f801325a2008c12d8155009e09cc6c3813e804701e47d9401180ae008c2108095004e4b4402283bd0f42013c12d8010804f008c02b802f0062009c008c011033e4a5a018c057012100be0118057002614a4048802780562492011c0570026009c12c8fa702aa02440158925033e008a015c00909d9009e02b80af24c500661218699019e40ba009c09f019a00648938e05004e4484012800f0026445c22180b72215004e08780251c0a381c0a080130a7e01c44be806519ee002c9e540278032449c7028e07067a111c229910b222e08ec7a04019803211ec02b8225015e01d40698021033e088c87f83f1222e187c340912b225e43c41ea81a721be09f41be830703d1006602b8f41019a02bc88b844509f2442a009cf41019a114c890802508be046c732910a802314bc2939120801b003401a8212800f00ac00340038006088c11282110022034c00983c72cfd004e00884ed0006067c04f80750c52034c009801704220874112822302022bd4b0a801904b6113461b82531875006637c865b12e21b4c4d283a100822462008c003043a088c0808925002200640078aa3014a07041d383a9016622a200cc19f0005004e00180170422089408092f9065500460808003002e08940d3892504b6000c108821d044a088c0a18011221a440c87390d321b6108c019864f002621ac430882b2a2a396488d8fe3048a12c4b604013aa1250dc13c86188023249412d8a07002200640b591c9237645d43278339006603b2003c0250b1e1464001c05700060a8400380250b1e043c0c6811d007e00bc013803103d62a8c0bd8965054e070402180970016022cb758013066201a4aee404380ae066405e4031805e000c02b8196804f0094276802f004a2a8c00380250b1e04340178007004a0cd41ac8003023a04d41ed8027140e050c062402f804e001c01f811d031a00942c780030542015c27683f1069600bc0bd81f30286544c3d384bb002a01fc29084bd0e461c8406c90ba805f001c08e800305420fc41a58025007e06342c7802f0f4e06440d0837111e500be003811d00060a841f8834b004a13b400a81db0351009e003811d004a163c00182a10df2249432d81e3009e13b41f88775069606540d48014802304940938b8d056a0352003c0a700060094a39805f01b20bea001c0510022029c0218925004a0854001825b09d9000e053802528e6018c48b821f00fa) (q (ReplayFast.packedGroup 2 0x1c00187f3019a007c004400180061fcc012809f001e00040cc800526562c440f980108003002c012809f001e0004002400b802a009404f800f00160014006801b162100360cc8173000600f428381f31621002e00a809f02e60034012800f00165b0498193ca801b005404f800702e600940078003001a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39485 : (runProg 6 (evenMask 217) (s39485,get4 s39485 0) p39485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h74 h79 h80 h84 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3278,Z6979,(R u1 Z3 1)⟩,⟨(R u84 Z1017 84),Z4388,Z7695,(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5461 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2442 16),Z6284,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u84 Z177 84),Z3538,Z7122,(R u84 Z177 84)⟩,⟨Z1167,(R (R Z4698 u60 60) u124 124),Z7820,Z1167⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z6520,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3795,Z7353,(R u74 Z498 74)⟩,⟨Z1355,(R (R Z5048 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2157,Z5785,Z2157,Z2157⟩,⟨Z2820,Z6720,Z2820,Z2820⟩⟩,⟨⟨(R Z696 u10 10),Z4130,Z7581,(R Z696 u10 10)⟩,⟨(R u93 Z1495 93),(R Z5235 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2272,Z6020,Z2272,Z2272⟩,⟨(R Z2995 u124 124),Z6833,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3312 u124 124),Z7004,(R u65 Z31 65)⟩,⟨(R u84 Z1033 84),(R (R Z4503 u60 60) u124 124),Z7724,(R u84 Z1033 84)⟩,⟨Z1765,(R (R Z5503 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6382,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3613,Z7142,(R u8 Z262 8)⟩,⟨Z1201,Z4731,Z7846,Z1201⟩,⟨(R u104 Z1954 104),(R (R Z5669 u60 60) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u84 Z2664 84),Z6564,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z516,Z3829,Z7382,Z516⟩,⟨Z1404,Z5093,Z1404,Z1404⟩,⟨(R u74 Z2182 74),(R (R Z5844 u60 60) u124 124),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2847,Z6744,Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4174,Z7617,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1530 93),(R Z5264 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2306 45),Z6066,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,Z6852,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,Z7055,(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),Z4576,Z7753,(R u93 Z1088 93)⟩,⟨Z1820,Z5538,Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z6432,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3671,Z7165,(R u8 Z302 8)⟩,⟨(R u84 Z1234 84),Z4952,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5710,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2749,Z6632,Z2749,Z2749⟩⟩,⟨⟨(R Z560 u79 79),Z3878,Z7507,(R Z560 u79 79)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5143,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨Z2877,Z6778,Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4215 u79 79),Z7648,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5299 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2328 109),Z6116,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3171,Z6875,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,Z7101,(R u65 Z116 65)⟩,⟨Z1133,Z4652,Z7780,Z1133⟩,⟨(R u104 Z1850 104),Z5580,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2557 113),Z6474,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3729,Z7332,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1307,Z4992,Z1307,Z1307⟩,⟨(R u104 Z2067 104),(R (R Z5744 u60 60) u124 124),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2781,Z6676,Z2781,Z2781⟩⟩,⟨⟨(R u74 Z593 74),Z4062,Z7537,(R u74 Z593 74)⟩,⟨(R u29 Z1472 29),(R Z5210 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,Z5984,Z2243,Z2243⟩,⟨(R u113 Z2934 113),Z6813,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z957 u20 20),Z4315,Z7672,(R Z957 u20 20)⟩,⟨Z1641,Z5422,Z1641,Z1641⟩,⟨(R u109 Z2362 109),Z6160,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3234,Z6923,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3288,Z6985,(R u65 Z19 65)⟩,⟨(R u84 Z1021 84),(R (R Z4412 u60 60) u124 124),Z7700,(R u84 Z1021 84)⟩,⟨Z1723,(R (R Z5470 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u104 Z2469 104),Z6352,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u84 Z187 84),Z3546,Z7127,(R u84 Z187 84)⟩,⟨Z1172,(R (R Z4710 u60 60) u124 124),Z7824,Z1172⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5645,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2615 113),Z6532,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u74 Z502 74),Z3810,Z7360,(R u74 Z502 74)⟩,⟨Z1370,(R (R Z5054 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2164,(R (R Z5799 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2828,Z6727,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z729 16),Z4136,Z7590,(R u16 Z729 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z5244 u60 60) u79 79) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2279,Z6028,Z2279,Z2279⟩,⟨Z2999,Z6838,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3316 u124 124),Z7018,(R u1 Z36 1)⟩,⟨(R u84 Z1037 84),Z4528,Z7734,(R u84 Z1037 84)⟩,⟨(R Z1788 u39 39),(R (R Z5507 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2511 113),Z6392,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z282,Z3632,Z7153,Z282⟩,⟨(R u8 Z1209 8),Z4917,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 Z1962 104),Z5688,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2675 u124 124),Z6574,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z525,Z3850,Z7390,Z525⟩,⟨Z1409,Z5106,Z1409,Z1409⟩,⟨Z2198,Z5848,Z2198,Z2198⟩,⟨Z2855,Z6765,Z2855,Z2855⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4180 u60 60) u124 124),Z7629,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1534 93),(R Z5271 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z6863,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3393,Z7059,Z88⟩,⟨Z1108,Z4584,Z7758,Z1108⟩,⟨Z1827,(R (R Z5548 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z6444,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3677,Z7170,(R u103 Z342 103)⟩,⟨Z1242,Z4961,Z1242,Z1242⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5720,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2757,Z6644,Z2757,Z2757⟩⟩,⟨⟨(R Z564 u79 79),Z3882,Z7511,(R Z564 u79 79)⟩,⟨Z1442,Z5155,Z1442,Z1442⟩,⟨Z2229,(R (R Z5872 u60 60) u124 124),Z2229,Z2229⟩,⟨(R u104 Z2882 104),Z6796,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4234 u79 79),Z7653,(R Z906 u20 20)⟩,⟨(R u93 Z1583 93),(R Z5303 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2334 45),Z6124,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3195,Z6879,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7108,(R u65 Z126 65)⟩,⟨Z1139,(R (R Z4664 u60 60) u124 124),Z7784,Z1139⟩,⟨Z1854,Z5586,Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z6484,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3738,Z7337,(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1330 u10 10),(R (R Z4999 u60 60) u124 124),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5748,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2785,Z6684,Z2785,Z2785⟩⟩,⟨⟨Z600,Z4084,Z7550,Z600⟩,⟨(R u29 Z1483 29),(R (R (R Z5219 u60 60) u79 79) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2251,Z5992,Z2251,Z2251⟩,⟨Z2952,Z6819,Z2952,Z2952⟩⟩,⟨⟨Z962,Z4334,Z7679,Z962⟩,⟨(R Z1653 u80 80),Z5433,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2383 45),Z6240,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3245,Z6948,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3298,Z6994,(R u65 Z23 65)⟩,⟨(R u84 Z1025 84),(R (R Z4460 u60 60) u124 124),Z7712,(R u84 Z1025 84)⟩,⟨Z1736,Z5480,Z1736,Z1736⟩,⟨(R u104 Z2478 104),Z6360,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,Z7132,(R u65 Z226 65)⟩,⟨Z1191,Z4716,Z7829,Z1191⟩,⟨Z1943,(R (R Z5650 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2628,Z6544,Z2628,Z2628⟩⟩,⟨⟨(R u74 Z506 74),Z3818,Z7365,(R u74 Z506 74)⟩,⟨Z1386,(R Z5062 u79 79),Z1386,Z1386⟩,⟨(R u74 Z2172 74),(R (R Z5808 u60 60) u124 124),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u103 Z2832 103),Z6734,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z778 16),Z4152,Z7596,(R u16 Z778 16)⟩,⟨(R u29 Z1505 29),(R Z5254 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2293 u124 124),Z6050,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3018,Z6843,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z7022,(R u1 Z42 1)⟩,⟨(R u84 Z1041 84),(R (R Z4542 u60 60) u124 124),Z7738,(R u84 Z1041 84)⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6404,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3641,Z7157,Z292⟩,⟨Z1216,(R Z4926 u79 79),Z1216,Z1216⟩,⟨(R u104 Z1966 104),Z5697,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2713 113),Z6582,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z536,Z3861,Z7489,Z536⟩,⟨Z1413,Z5118,Z1413,Z1413⟩,⟨Z2210,(R (R Z5854 u60 60) u124 124),Z2210,Z2210⟩,⟨(R Z2865 u40 40),Z6769,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4187,Z7638,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1554 29),(R Z5280 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),Z6086,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6867,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z7084,(R u1 Z92 1)⟩,⟨Z1117,Z4606,Z7763,Z1117⟩,⟨Z1834,(R (R Z5556 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z6454,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3710,Z7311,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u29 Z1255 29),Z4966,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2022 103),Z5733,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2769,Z6654,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z572 16),Z3886,Z7517,(R u16 Z572 16)⟩,⟨(R u84 Z1450 84),(R (R Z5175 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,Z5960,Z2235,Z2235⟩,⟨(R u104 Z2886 104),Z6802,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4240 u79 79),Z7657,(R u84 Z921 84)⟩,⟨(R Z1604 u79 79),(R (R (R Z5307 u60 60) u79 79) u124 124),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 Z2338 45),Z6136,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3205,Z6888,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z7113,(R u65 Z130 65)⟩,⟨Z1144,Z4679,Z7789,Z1144⟩,⟨Z1858,Z5594,Z1858,Z1858⟩,⟨(R u49 Z2587 49),Z6494,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3759,Z7342,(R u65 Z452 65)⟩,⟨(R u74 Z1343 74),(R (R Z5018 u60 60) u124 124),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u109 Z2115 109),Z5755,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,Z6700,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z607 74),Z4104,Z7567,(R u74 Z607 74)⟩,⟨(R u93 Z1487 93),(R Z5226 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2260,Z6004,Z2260,Z2260⟩,⟨(R Z2970 u60 60),Z6824,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u84 Z970 84),Z4354,Z7685,(R u84 Z970 84)⟩,⟨(R Z1657 u80 80),(R (R Z5440 u60 60) u124 124),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2398 45),Z6252,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3263,Z6961,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3305,Z6998,(R u65 Z27 65)⟩,⟨(R u84 Z1029 84),Z4492,Z7716,(R u84 Z1029 84)⟩,⟨Z1760,(R (R Z5496 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2494 49),Z6368,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z247,Z3589,Z7136,Z247⟩,⟨Z1197,(R (R Z4724 u60 60) u124 124),Z7835,Z1197⟩,⟨(R Z1948 u40 40),Z5662,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6552,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u74 Z510 74),Z3824,Z7377,(R u74 Z510 74)⟩,⟨Z1395,(R Z5069 u79 79),Z1395,Z1395⟩,⟨(R u74 Z2177 74),(R (R Z5814 u60 60) u124 124),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2841,Z6738,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4164,Z7613,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1510 29),(R Z5258 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2301 45),Z6058,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3038,Z6847,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z7028,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4556,Z7749,(R u93 Z1076 93)⟩,⟨(R u103 Z1810 103),Z5528,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2519 113),Z6416,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3649,Z7161,(R Z296 u72 72)⟩,⟨(R u84 Z1228 84),(R Z4933 u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5702 u60 60) u124 124),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2734,Z6596,Z2734,Z2734⟩⟩,⟨⟨Z547,Z3874,Z7502,Z547⟩,⟨Z1425,Z5133,Z1425,Z1425⟩,⟨Z2217,(R (R Z5863 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u104 Z2872 104),Z6774,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4207 u79 79),Z7643,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5294 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2323 109),Z6096,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6871,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,Z7095,(R u1 Z102 1)⟩,⟨Z1121,Z4614,Z7776,Z1121⟩,⟨Z1846,(R (R Z5574 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2553 113),Z6466,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3719,Z7323,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u93 Z1292 93),Z4975,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5737,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2777,Z6668,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z582 16),Z4051,Z7526,(R u16 Z582 16)⟩,⟨(R Z1462 u124 124),Z5188,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2239,Z5976,Z2239,Z2239⟩,⟨(R u113 Z2921 113),Z6807,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z925 84),(R Z4247 u79 79),Z7668,(R u84 Z925 84)⟩,⟨(R u16 Z1625 16),(R (R (R Z5311 u60 60) u79 79) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2358 109),Z6152,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z6895,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3530,Z7117,(R u8 Z159 8)⟩,⟨Z1148,Z4687,Z7794,Z1148⟩,⟨(R u104 Z1862 104),Z5611,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2591 49),Z6508,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u74 Z491 74),Z3767,Z7347,(R u74 Z491 74)⟩,⟨(R u74 Z1349 74),(R (R Z5039 u60 60) u124 124),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u109 Z2128 109),Z5775,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,Z6712,Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4115,Z7573,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5231 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2267 u60 60),Z6012,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2989,Z6828,Z2989,Z2989⟩⟩,⟨⟨Z980,Z4364,Z7691,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5451 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6272,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3268,Z6973,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3279,Z6980,(R u1 Z5 1)⟩,⟨(R u84 Z1018 84),Z4402,Z7696,(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u16 Z2454 16),Z6288,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u84 Z181 84),Z3540,Z7123,(R u84 Z181 84)⟩,⟨Z1169,(R (R Z4699 u60 60) u124 124),Z7821,Z1169⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5633,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2612 113),Z6524,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3797,Z7355,(R u74 Z499 74)⟩,⟨Z1360,Z5049,Z1360,Z1360⟩,⟨(R Z2158 u10 10),(R (R Z5786 u60 60) u124 124),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u103 Z2821 103),Z6721,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u74 Z714 74),Z4131,Z7583,(R u74 Z714 74)⟩,⟨(R u93 Z1496 93),(R Z5236 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2273,Z6022,Z2273,Z2273⟩,⟨(R Z2996 u124 124),Z6834,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3313 u124 124),Z7007,(R u65 Z32 65)⟩,⟨(R u84 Z1034 84),(R (R Z4504 u60 60) u124 124),Z7725,(R u84 Z1034 84)⟩,⟨Z1773,Z5504,Z1773,Z1773⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3615,Z7143,(R u8 Z263 8)⟩,⟨Z1203,(R Z4904 u79 79),Z7847,Z1203⟩,⟨Z1956,Z5670,Z1956,Z1956⟩,⟨(R u84 Z2667 84),Z6566,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z518,Z3830,Z7384,Z518⟩,⟨Z1406,Z5097,Z1406,Z1406⟩,⟨Z2183,Z5845,Z2183,Z2183⟩,⟨Z2849,Z6745,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z787 16),Z4175,Z7624,(R u16 Z787 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5265 u60 60) u79 79) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z6068,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z6853,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3359,Z7056,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1091,(R (R Z4578 u60 60) u124 124),Z7754,Z1091⟩,⟨Z1821,(R (R Z5539 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z6434,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3672,Z7166,(R u8 Z305 8)⟩,⟨Z1236,Z4953,Z1236,Z1236⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5714 u60 60) u124 124),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2750,Z6634,Z2750,Z2750⟩⟩,⟨⟨(R Z561 u79 79),Z3879,Z7508,(R Z561 u79 79)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5145 u60 60) u124 124),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2223,(R (R Z5869 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u104 Z2878 104),Z6793,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4219 u79 79),Z7649,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R (R (R Z5300 u60 60) u79 79) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2330 45),Z6118,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3181,Z6876,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z7105,(R u65 Z117 65)⟩,⟨Z1134,Z4656,Z7781,Z1134⟩,⟨(R u104 Z1851 104),(R (R Z5581 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2558 113),Z6476,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3733,Z7333,(R (R u8 Z376 8) u40 40)⟩,⟨Z1309,Z4995,Z1309,Z1309⟩,⟨(R u104 Z2068 104),Z5745,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2782,Z6678,Z2782,Z2782⟩⟩,⟨⟨(R u74 Z594 74),Z4074,Z7546,(R u74 Z594 74)⟩,⟨(R u29 Z1473 29),(R Z5213 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z5986,Z2244,Z2244⟩,⟨(R u113 Z2939 113),Z6815,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z958 u20 20),Z4316,Z7673,(R Z958 u20 20)⟩,⟨Z1645,Z5426,Z1645,Z1645⟩,⟨(R u109 Z2363 109),Z6164,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3235,Z6925,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3292,Z6987,(R u65 Z20 65)⟩,⟨(R u84 Z1022 84),Z4455,Z7702,(R u84 Z1022 84)⟩,⟨Z1725,Z5474,Z1725,Z1725⟩,⟨(R u104 Z2472 104),Z6354,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R Z189 u72 72),Z3547,Z7128,(R Z189 u72 72)⟩,⟨Z1173,(R (R Z4711 u60 60) u124 124),Z7825,Z1173⟩,⟨(R u109 Z1917 109),Z5646,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),Z6534,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u74 Z503 74),Z3811,Z7361,(R u74 Z503 74)⟩,⟨Z1375,(R (R Z5055 u60 60) u124 124),Z1375,Z1375⟩,⟨(R u74 Z2166 74),Z5800,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u103 Z2829 103),Z6728,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z731 16),Z4148,Z7592,(R u16 Z731 16)⟩,⟨(R u29 Z1501 29),(R Z5246 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2281,Z6030,Z2281,Z2281⟩,⟨Z3011,Z6839,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,Z7019,(R u1 Z38 1)⟩,⟨(R u84 Z1038 84),Z4534,Z7735,(R u84 Z1038 84)⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6396,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,Z3633,Z7154,Z283⟩,⟨Z1210,(R (R Z4918 u60 60) u124 124),Z1210,Z1210⟩,⟨(R u104 Z1963 104),Z5693,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2681,Z6576,Z2681,Z2681⟩⟩,⟨⟨Z530,Z3854,Z7394,Z530⟩,⟨Z1410,Z5110,Z1410,Z1410⟩,⟨Z2199,(R (R Z5850 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2858,Z6766,Z2858,Z2858⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4183,Z7633,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5274 u60 60) u79 79) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z6864,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,Z7061,(R u1 Z89 1)⟩,⟨Z1111,Z4587,Z7760,Z1111⟩,⟨Z1828,Z5549,Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z6448,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3679,Z7171,(R u103 Z345 103)⟩,⟨(R u84 Z1245 84),Z4962,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2016 103),(R (R Z5722 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2762,Z6648,Z2762,Z2762⟩⟩,⟨⟨Z565,Z3883,Z7512,Z565⟩,⟨(R u84 Z1444 84),Z5161,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2230,Z5954,Z2230,Z2230⟩,⟨(R u104 Z2883 104),Z6797,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4236 u79 79),Z7654,(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),(R (R (R Z5304 u60 60) u79 79) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2335 45),Z6128,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3197,Z6880,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z7109,(R u65 Z127 65)⟩,⟨Z1140,Z4667,Z7785,Z1140⟩,⟨(R u104 Z1855 104),Z5588,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2577 49),Z6486,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3739,Z7339,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1335,Z5008,Z1335,Z1335⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨Z2786,Z6688,Z2786,Z2786⟩⟩,⟨⟨Z601,Z4087,Z7551,Z601⟩,⟨(R u93 Z1484 93),(R Z5220 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2253,Z5994,Z2253,Z2253⟩,⟨Z2956,Z6820,Z2956,Z2956⟩⟩,⟨⟨(R u84 Z967 84),Z4336,Z7680,(R u84 Z967 84)⟩,⟨Z1654,Z5434,Z1654,Z1654⟩,⟨(R u45 Z2385 45),Z6244,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3258,Z6950,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3299,Z6995,(R u65 Z24 65)⟩,⟨(R u84 Z1026 84),Z4470,Z7713,(R u84 Z1026 84)⟩,⟨Z1737,Z5489,Z1737,Z1737⟩,⟨(R Z2484 u80 80),Z6362,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,Z7133,(R u65 Z227 65)⟩,⟨Z1193,Z4719,Z7830,Z1193⟩,⟨(R Z1945 u40 40),(R (R Z5651 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2649 u60 60),Z6546,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u74 Z507 74),Z3820,Z7367,(R u74 Z507 74)⟩,⟨Z1390,(R Z5064 u79 79),Z1390,Z1390⟩,⟨Z2173,Z5809,Z2173,Z2173⟩,⟨(R u103 Z2833 103),Z6735,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4155,Z7598,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z5255 u60 60) u79 79) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2294 u124 124),Z6052,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3021 u60 60),Z6844,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,Z7023,(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R (R Z4543 u60 60) u124 124),Z7739,(R u29 Z1044 29)⟩,⟨Z1800,Z5522,Z1800,Z1800⟩,⟨(R u113 Z2516 113),Z6408,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z293,Z3642,Z7158,Z293⟩,⟨(R u8 Z1217 8),(R Z4928 u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1967,(R (R Z5699 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z541,Z3866,Z7491,Z541⟩,⟨Z1414,Z5122,Z1414,Z1414⟩,⟨Z2211,(R (R Z5857 u60 60) u124 124),Z2211,Z2211⟩,⟨(R Z2866 u40 40),Z6770,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4194 u79 79),Z7640,(R u16 Z796 16)⟩,⟨(R u29 Z1555 29),(R Z5281 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2320 109),Z6088,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6868,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z7085,(R u1 Z99 1)⟩,⟨Z1118,Z4608,Z7764,Z1118⟩,⟨Z1838,Z5568,Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z6456,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3712,Z7313,(R u8 Z356 8)⟩,⟨(R u93 Z1281 93),Z4967,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2029 103),Z5734,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2773,Z6656,Z2773,Z2773⟩⟩,⟨⟨Z573,Z3887,Z7521,Z573⟩,⟨Z1451,(R (R Z5180 u60 60) u124 124),Z1451,Z1451⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨Z2888,Z6803,Z2888,Z2888⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4242 u60 60) u79 79) u124 124),Z7658,(R u84 Z922 84)⟩,⟨Z1606,(R Z5308 u79 79),Z1606,Z1606⟩,⟨(R u45 Z2339 45),Z6144,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3206,Z6890,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z139,Z3506,Z7114,Z139⟩,⟨Z1145,(R (R Z4682 u60 60) u124 124),Z7790,Z1145⟩,⟨Z1859,(R (R Z5595 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u74 Z486 74),Z3762,Z7343,(R u74 Z486 74)⟩,⟨(R u74 Z1345 74),Z5019,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u109 Z2116 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2802,Z6704,Z2802,Z2802⟩⟩,⟨⟨Z611,(R (R Z4110 u60 60) u124 124),Z7568,Z611⟩,⟨(R u93 Z1488 93),(R Z5228 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2264,Z6006,Z2264,Z2264⟩,⟨(R Z2972 u60 60),Z6825,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u84 Z971 84),Z4356,Z7686,(R u84 Z971 84)⟩,⟨(R Z1658 u80 80),Z5441,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2409 109),Z6256,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3264,Z6964,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3306,Z6999,(R u65 Z28 65)⟩,⟨(R u84 Z1030 84),Z4499,Z7717,(R u84 Z1030 84)⟩,⟨Z1761,Z5499,Z1761,Z1761⟩,⟨(R u49 Z2496 49),Z6376,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3591,Z7138,(R u8 Z250 8)⟩,⟨Z1198,(R (R Z4726 u60 60) u124 124),Z7843,Z1198⟩,⟨(R Z1950 u40 40),Z5665,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6554,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u74 Z511 74),Z3825,Z7378,(R u74 Z511 74)⟩,⟨Z1396,(R (R (R Z5070 u60 60) u79 79) u124 124),Z1396,Z1396⟩,⟨(R u74 Z2178 74),(R (R Z5815 u60 60) u124 124),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2842,Z6739,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z783 16),Z4167,Z7614,(R u16 Z783 16)⟩,⟨(R u93 Z1527 93),(R Z5259 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z6060,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3041,Z6849,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z7029,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4567,Z7750,(R u93 Z1077 93)⟩,⟨Z1811,(R (R Z5529 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2521 113),Z6424,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3651,Z7162,(R Z297 u72 72)⟩,⟨Z1229,(R (R (R Z4934 u60 60) u79 79) u124 124),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5704,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2742,Z6598,Z2742,Z2742⟩⟩,⟨⟨Z548,Z3875,Z7503,Z548⟩,⟨(R Z1434 u20 20),(R (R Z5135 u60 60) u124 124),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2218,Z5864,Z2218,Z2218⟩,⟨(R u104 Z2874 104),Z6775,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4210 u79 79),Z7645,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R (R (R Z5295 u60 60) u79 79) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2324 109),Z6100,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6872,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,Z7096,(R u1 Z103 1)⟩,⟨Z1124,Z4615,Z7777,Z1124⟩,⟨Z1847,Z5577,Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z6468,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3722,Z7325,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1293 93),(R (R Z4976 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5740 u60 60) u124 124),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2778,Z6670,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z583 16),Z4052,Z7532,(R u16 Z583 16)⟩,⟨(R u29 Z1468 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z5978,Z2240,Z2240⟩,⟨(R u113 Z2927 113),Z6808,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z927,(R Z4248 u79 79),Z7669,Z927⟩,⟨(R u16 Z1626 16),(R Z5312 u79 79),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2359 109),Z6154,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3211,Z6896,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3531,Z7118,(R Z165 u20 20)⟩,⟨Z1154,Z4691,Z7796,Z1154⟩,⟨(R u104 Z1863 104),(R (R Z5614 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2602 113),Z6512,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u74 Z492 74),Z3774,Z7349,(R u74 Z492 74)⟩,⟨(R u74 Z1350 74),Z5042,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2133,(R (R Z5776 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u103 Z2816 103),Z6713,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4119,Z7575,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R (R (R Z5232 u60 60) u79 79) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2268 u60 60),Z6014,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2990,Z6829,Z2990,Z2990⟩⟩,⟨⟨Z981,Z4366,Z7692,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5452,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),Z6274,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3272,Z6975,Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3280,Z6982,(R u1 Z11 1)⟩,⟨(R u84 Z1019 84),Z4408,Z7698,(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2456 u40 40),Z6290,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z182,Z3542,Z7124,Z182⟩,⟨Z1170,(R (R Z4700 u60 60) u124 124),Z7822,Z1170⟩,⟨(R u109 Z1906 109),(R (R Z5635 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z6528,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u74 Z500 74),Z3799,Z7356,(R u74 Z500 74)⟩,⟨Z1368,Z5050,Z1368,Z1368⟩,⟨(R Z2159 u10 10),(R (R Z5787 u60 60) u124 124),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2822,Z6724,Z2822,Z2822⟩⟩,⟨⟨(R u74 Z715 74),Z4132,Z7587,(R u74 Z715 74)⟩,⟨(R u93 Z1497 93),(R Z5242 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2275,Z6024,Z2275,Z2275⟩,⟨Z2997,Z6835,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3314,Z7016,(R u65 Z34 65)⟩,⟨(R u84 Z1035 84),Z4511,Z7726,(R u84 Z1035 84)⟩,⟨(R Z1786 u39 39),Z5505,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3619,Z7144,Z267⟩,⟨(R u8 Z1204 8),Z4906,Z7848,(R u8 Z1204 8)⟩,⟨Z1960,Z5673,Z1960,Z1960⟩,⟨(R u84 Z2670 84),Z6568,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z519,Z3843,Z7386,Z519⟩,⟨Z1407,Z5098,Z1407,Z1407⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨Z2851,Z6746,Z2851,Z2851⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4178 u60 60) u124 124),Z7625,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1532 93),(R Z5266 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),Z6074,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z6854,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3385,Z7057,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1095,(R (R Z4579 u60 60) u124 124),Z7756,Z1095⟩,⟨Z1822,Z5541,Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z6436,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3674,Z7167,(R u8 Z308 8)⟩,⟨(R u84 Z1238 84),Z4955,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5715,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2754,Z6636,Z2754,Z2754⟩⟩,⟨⟨Z562,Z3880,Z7509,Z562⟩,⟨Z1440,Z5151,Z1440,Z1440⟩,⟨Z2224,(R (R Z5870 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u104 Z2880 104),Z6794,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z883,(R Z4228 u79 79),Z7650,Z883⟩,⟨(R u93 Z1580 93),(R Z5301 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),Z6120,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3182,Z6877,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,Z7106,(R u65 Z118 65)⟩,⟨Z1135,(R (R Z4662 u60 60) u124 124),Z7782,Z1135⟩,⟨Z1852,(R (R Z5584 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2574,Z6478,Z2574,Z2574⟩⟩,⟨⟨Z406,Z3735,Z7334,Z406⟩,⟨Z1311,Z4996,Z1311,Z1311⟩,⟨(R u104 Z2070 104),Z5746,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2783,Z6680,Z2783,Z2783⟩⟩,⟨⟨(R u74 Z595 74),Z4080,Z7547,(R u74 Z595 74)⟩,⟨(R u29 Z1474 29),(R Z5217 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2246,Z5988,Z2246,Z2246⟩,⟨Z2942,Z6817,Z2942,Z2942⟩⟩,⟨⟨(R Z959 u20 20),Z4328,Z7676,(R Z959 u20 20)⟩,⟨Z1647,Z5427,Z1647,Z1647⟩,⟨(R u109 Z2364 109),Z6166,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,Z6930,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3293,Z6991,(R u65 Z21 65)⟩,⟨(R u84 Z1023 84),Z4456,Z7703,(R u84 Z1023 84)⟩,⟨Z1733,Z5476,Z1733,Z1733⟩,⟨Z2473,Z6356,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z195 1),Z3564,Z7130,(R u1 Z195 1)⟩,⟨Z1180,(R (R Z4712 u60 60) u124 124),Z7826,Z1180⟩,⟨Z1924,(R (R Z5647 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3813,Z7363,(R u74 Z504 74)⟩,⟨Z1376,(R Z5058 u79 79),Z1376,Z1376⟩,⟨Z2170,(R (R Z5804 u60 60) u124 124),Z2170,Z2170⟩,⟨(R u103 Z2830 103),Z6729,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z733 16),Z4150,Z7593,(R u16 Z733 16)⟩,⟨(R u29 Z1502 29),(R Z5247 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2286,Z6046,Z2286,Z2286⟩,⟨Z3012,Z6841,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,Z7020,(R u1 Z39 1)⟩,⟨(R u84 Z1039 84),Z4536,Z7736,(R u84 Z1039 84)⟩,⟨(R Z1791 u39 39),Z5517,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2513 113),Z6400,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z290,Z3637,Z7155,Z290⟩,⟨(R u8 Z1211 8),(R Z4922 u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u104 Z1964 104),Z5694,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u49 Z2682 49),Z6578,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z3855,Z7395,Z531⟩,⟨Z1411,(R (R Z5112 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2203,(R (R Z5851 u60 60) u124 124),Z2203,Z2203⟩,⟨(R Z2863 u40 40),Z6767,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u16 Z793 16),Z4184,Z7634,(R u16 Z793 16)⟩,⟨(R u93 Z1536 93),(R Z5278 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,Z6865,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3399,Z7066,(R u1 Z90 1)⟩,⟨Z1114,Z4588,Z7761,Z1114⟩,⟨Z1832,Z5552,Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z6450,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3707,Z7308,(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1251 u72 72),(R (R Z4963 u60 60) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2019 103),Z5723,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2764,Z6650,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z570 16),Z3884,Z7513,(R u16 Z570 16)⟩,⟨Z1445,(R (R Z5162 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2231,Z5956,Z2231,Z2231⟩,⟨Z2884,Z6799,Z2884,Z2884⟩⟩,⟨⟨Z908,(R Z4238 u79 79),Z7655,Z908⟩,⟨(R u93 Z1592 93),(R Z5305 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2336 45),Z6130,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3199,Z6881,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3501,Z7111,(R u65 Z128 65)⟩,⟨Z1142,Z4671,Z7786,Z1142⟩,⟨(R u104 Z1856 104),Z5592,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2578 49),Z6488,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,Z7340,(R u65 Z446 65)⟩,⟨(R u74 Z1336 74),(R (R Z5009 u60 60) u124 124),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u45 Z2084 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6692,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z605 74),Z4095,Z7559,(R u74 Z605 74)⟩,⟨(R u93 Z1485 93),(R Z5222 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2255,Z5996,Z2255,Z2255⟩,⟨Z2965,Z6822,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z968 84),Z4344,Z7681,(R u84 Z968 84)⟩,⟨(R Z1655 u80 80),Z5438,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2394 45),Z6246,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3260,Z6952,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,Z6996,(R u65 Z25 65)⟩,⟨(R u84 Z1027 84),Z4474,Z7714,(R u84 Z1027 84)⟩,⟨Z1758,Z5490,Z1758,Z1758⟩,⟨(R u49 Z2490 49),Z6364,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,Z7134,(R u65 Z232 65)⟩,⟨Z1195,(R (R Z4722 u60 60) u124 124),Z7831,Z1195⟩,⟨(R Z1946 u40 40),(R (R Z5660 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6548,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u74 Z508 74),Z3821,Z7368,(R u74 Z508 74)⟩,⟨Z1393,(R Z5066 u79 79),Z1393,Z1393⟩,⟨(R u74 Z2175 74),(R (R Z5811 u60 60) u124 124),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z2835,Z6736,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z780 16),Z4156,Z7599,(R u16 Z780 16)⟩,⟨(R u29 Z1507 29),(R Z5256 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),Z6054,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),Z6845,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,Z7024,(R u65 Z62 65)⟩,⟨(R u29 Z1056 29),(R (R Z4544 u60 60) u124 124),Z7740,(R u29 Z1056 29)⟩,⟨(R u103 Z1808 103),Z5526,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2517 113),Z6410,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3644,Z7159,(R Z294 u72 72)⟩,⟨(R u8 Z1221 8),(R Z4931 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1969,Z5700,Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6588,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z542,Z3868,Z7494,Z542⟩,⟨Z1416,(R (R Z5124 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2212,(R (R Z5860 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u104 Z2869 104),Z6772,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4196 u79 79),Z7641,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z5282 u60 60) u79 79) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z6090,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6869,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,Z7088,(R u1 Z100 1)⟩,⟨Z1119,(R (R Z4610 u60 60) u124 124),Z7767,Z1119⟩,⟨(R Z1840 u40 40),(R (R Z5569 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2551 113),Z6458,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3716,Z7318,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u93 Z1286 93),Z4968,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5735 u60 60) u124 124),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2774,Z6660,Z2774,Z2774⟩⟩,⟨⟨Z574,Z3935,Z7524,Z574⟩,⟨(R u84 Z1453 84),(R (R Z5184 u60 60) u124 124),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2237,Z5968,Z2237,Z2237⟩,⟨Z2893,Z6805,Z2893,Z2893⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4243 u60 60) u79 79) u124 124),Z7659,(R u84 Z923 84)⟩,⟨(R u16 Z1623 16),(R Z5309 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2356 109),Z6148,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3207,Z6891,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z7115,Z141⟩,⟨Z1146,(R (R Z4683 u60 60) u124 124),Z7792,Z1146⟩,⟨Z1860,Z5597,Z1860,Z1860⟩,⟨(R u49 Z2589 49),Z6500,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u74 Z488 74),Z3763,Z7344,(R u74 Z488 74)⟩,⟨(R u74 Z1347 74),Z5024,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u109 Z2121 109),Z5759,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2810 u39 39),Z6706,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4111 u60 60) u124 124),Z7571,(R Z616 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5229 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2265 u60 60),Z6008,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z2978,Z6826,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4358 u60 60) u124 124),Z7688,(R u84 Z972 84)⟩,⟨Z1659,Z5448,Z1659,Z1659⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6260,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3266,Z6965,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3310,Z7002,(R u65 Z29 65)⟩,⟨(R u84 Z1031 84),Z4500,Z7721,(R u84 Z1031 84)⟩,⟨Z1762,(R (R Z5500 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z6380,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z3594,Z7139,Z255⟩,⟨Z1199,(R (R Z4727 u60 60) u124 124),Z7844,Z1199⟩,⟨(R u104 Z1951 104),Z5666,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6556,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z512,Z3826,Z7380,Z512⟩,⟨Z1401,(R Z5071 u79 79),Z1401,Z1401⟩,⟨Z2179,Z5816,Z2179,Z2179⟩,⟨Z2844,Z6741,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z784 16),Z4170,Z7615,(R u16 Z784 16)⟩,⟨(R u93 Z1528 93),(R Z5261 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),Z6062,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,Z6850,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3352,Z7030,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u93 Z1082 93),Z4568,Z7751,(R u93 Z1082 93)⟩,⟨Z1815,Z5532,Z1815,Z1815⟩,⟨Z2522,Z6428,Z2522,Z2522⟩⟩,⟨⟨(R Z299 u72 72),Z3653,Z7163,(R Z299 u72 72)⟩,⟨Z1231,(R Z4935 u79 79),Z1231,Z1231⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5705 u60 60) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2743,Z6600,Z2743,Z2743⟩⟩,⟨⟨Z558,Z3876,Z7505,Z558⟩,⟨(R (R Z1435 u20 20) u60 60),Z5139,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2219,(R (R Z5866 u60 60) u124 124),Z2219,Z2219⟩,⟨Z2875,Z6776,Z2875,Z2875⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4212 u79 79),Z7646,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5296 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2325 109),Z6108,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3169,Z6873,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z7097,(R u1 Z104 1)⟩,⟨Z1128,Z4616,Z7778,Z1128⟩,⟨Z1848,(R (R Z5578 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2555 113),Z6470,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3725,Z7330,(R u8 Z365 8)⟩,⟨(R u93 Z1299 93),Z4979,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5742,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2779,Z6672,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z584 16),(R Z4054 u79 79),Z7533,(R u16 Z584 16)⟩,⟨(R u29 Z1470 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z5980,Z2241,Z2241⟩,⟨(R u113 Z2928 113),Z6809,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z934,(R Z4250 u79 79),Z7670,Z934⟩,⟨Z1628,Z5418,Z1628,Z1628⟩,⟨(R u109 Z2360 109),Z6156,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3216,Z6897,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3534,Z7119,(R u84 Z175 84)⟩,⟨Z1155,Z4694,Z7818,Z1155⟩,⟨Z1864,Z5621,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6514,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u74 Z496 74),Z3793,Z7351,(R u74 Z496 74)⟩,⟨(R u74 Z1352 74),(R (R Z5044 u60 60) u124 124),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2136,(R (R Z5780 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2817,Z6717,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4123 u79 79),Z7576,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5233 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2269,Z6016,Z2269,Z2269⟩,⟨(R Z2993 u124 124),Z6830,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z988,Z4375,Z7693,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6276,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3273,Z6976,Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3284,Z6983,(R u1 Z18 1)⟩,⟨(R u84 Z1020 84),(R (R Z4410 u60 60) u124 124),Z7699,(R u84 Z1020 84)⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R u104 Z2466 104),Z6292,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u84 Z183 84),Z3545,Z7126,(R u84 Z183 84)⟩,⟨Z1171,Z4706,Z7823,Z1171⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5644 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2614 113),Z6530,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3800,Z7357,(R u74 Z501 74)⟩,⟨Z1369,(R (R Z5051 u60 60) u124 124),Z1369,Z1369⟩,⟨(R Z2161 u10 10),Z5798,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u103 Z2827 103),Z6726,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z721 u80 80),Z4134,Z7588,(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5243 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2277,Z6026,Z2277,Z2277⟩,⟨(R Z2998 u124 124),Z6836,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R Z3315 u124 124),Z7017,Z35⟩,⟨(R u84 Z1036 84),Z4520,Z7729,(R u84 Z1036 84)⟩,⟨(R Z1787 u39 39),(R (R Z5506 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2510 113),Z6388,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3620,Z7152,Z281⟩,⟨Z1205,Z4910,Z1205,Z1205⟩,⟨(R u104 Z1961 104),(R (R Z5677 u60 60) u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u84 Z2673 84),Z6573,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z522,Z3847,Z7387,Z522⟩,⟨Z1408,(R (R Z5099 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2197,(R (R Z5847 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2853,Z6747,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4179 u60 60) u124 124),Z7626,(R u16 Z790 16)⟩,⟨(R u93 Z1533 93),(R Z5267 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z6076,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z6855,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3392,Z7058,(R u65 Z71 65)⟩,⟨Z1107,(R (R Z4580 u60 60) u124 124),Z7757,Z1107⟩,⟨Z1826,Z5544,Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z6440,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3675,Z7169,(R Z326 u39 39)⟩,⟨(R u84 Z1240 84),Z4956,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5716,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2756,Z6640,Z2756,Z2756⟩⟩,⟨⟨(R Z563 u79 79),Z3881,Z7510,(R Z563 u79 79)⟩,⟨(R u84 Z1441 84),(R (R Z5154 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2225,Z5871,Z2225,Z2225⟩,⟨Z2881,Z6795,Z2881,Z2881⟩⟩,⟨⟨(R Z905 u20 20),(R Z4231 u79 79),Z7651,(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5302 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2332 45),Z6122,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,Z6878,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,Z7107,(R u65 Z125 65)⟩,⟨Z1137,(R (R Z4663 u60 60) u124 124),Z7783,Z1137⟩,⟨Z1853,(R (R Z5585 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2575,Z6480,Z2575,Z2575⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3737,Z7336,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1322,Z4997,Z1322,Z1322⟩,⟨(R u104 Z2073 104),(R (R Z5747 u60 60) u124 124),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2784,Z6682,Z2784,Z2784⟩⟩,⟨⟨Z599,Z4082,Z7548,Z599⟩,⟨(R u29 Z1477 29),(R Z5218 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2247,Z5990,Z2247,Z2247⟩,⟨Z2946,Z6818,Z2946,Z2946⟩⟩,⟨⟨(R Z960 u20 20),Z4330,Z7677,(R Z960 u20 20)⟩,⟨Z1650,(R (R Z5428 u60 60) u124 124),Z1650,Z1650⟩,⟨(R u109 Z2365 109),Z6168,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3242,Z6947,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3294,Z6992,(R u65 Z22 65)⟩,⟨(R u84 Z1024 84),(R (R Z4458 u60 60) u124 124),Z7704,(R u84 Z1024 84)⟩,⟨Z1735,(R (R Z5478 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u104 Z2475 104),Z6358,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3566,Z7131,(R u65 Z221 65)⟩,⟨Z1181,Z4714,Z7828,Z1181⟩,⟨Z1930,Z5648,Z1930,Z1930⟩,⟨Z2626,Z6542,Z2626,Z2626⟩⟩,⟨⟨(R u74 Z505 74),Z3816,Z7364,(R u74 Z505 74)⟩,⟨Z1380,(R Z5059 u79 79),Z1380,Z1380⟩,⟨(R u74 Z2171 74),Z5807,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2831,Z6732,Z2831,Z2831⟩⟩,⟨⟨Z750,Z4151,Z7594,Z750⟩,⟨(R u29 Z1504 29),(R Z5253 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2292 u124 124),Z6048,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3017,Z6842,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,Z7021,(R u1 Z41 1)⟩,⟨(R u84 Z1040 84),Z4540,Z7737,(R u84 Z1040 84)⟩,⟨(R u103 Z1796 103),(R (R Z5518 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2514 113),Z6402,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z291,Z3639,Z7156,Z291⟩,⟨(R u8 Z1215 8),(R Z4923 u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 Z1965 104),(R (R Z5695 u60 60) u124 124),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2708 113),Z6580,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z533,Z3857,Z7397,Z533⟩,⟨Z1412,Z5114,Z1412,Z1412⟩,⟨Z2209,Z5852,Z2209,Z2209⟩,⟨(R Z2864 u40 40),Z6768,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4186,Z7636,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1553,(R Z5279 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z6084,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6866,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,Z7083,(R u1 Z91 1)⟩,⟨Z1116,Z4599,Z7762,Z1116⟩,⟨Z1833,Z5553,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6452,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3708,Z7309,(R u8 Z354 8)⟩,⟨Z1254,Z4964,Z1254,Z1254⟩,⟨(R u103 Z2021 103),Z5724,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2768,Z6652,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z571 16),Z3885,Z7515,(R u16 Z571 16)⟩,⟨(R u84 Z1447 84),Z5163,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2232,Z5958,Z2232,Z2232⟩,⟨(R u104 Z2885 104),Z6801,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4239 u79 79),Z7656,(R u84 Z920 84)⟩,⟨(R u93 Z1594 93),(R Z5306 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2337 45),Z6132,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3202,Z6883,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,Z7112,(R u65 Z129 65)⟩,⟨Z1143,Z4676,Z7788,Z1143⟩,⟨(R u104 Z1857 104),Z5593,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2579 49),Z6492,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,Z7341,(R u65 Z447 65)⟩,⟨(R u74 Z1341 74),Z5012,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u109 Z2110 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2789,Z6696,Z2789,Z2789⟩⟩,⟨⟨(R u74 Z606 74),Z4099,Z7560,(R u74 Z606 74)⟩,⟨(R u93 Z1486 93),(R Z5223 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2257,Z6002,Z2257,Z2257⟩,⟨(R Z2969 u60 60),Z6823,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u84 Z969 84),Z4352,Z7684,(R u84 Z969 84)⟩,⟨(R Z1656 u80 80),Z5439,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2395 45),Z6248,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3261,Z6954,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3304,Z6997,(R u65 Z26 65)⟩,⟨(R u84 Z1028 84),Z4476,Z7715,(R u84 Z1028 84)⟩,⟨Z1759,Z5492,Z1759,Z1759⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3585,Z7135,Z244⟩,⟨Z1196,(R (R Z4723 u60 60) u124 124),Z7832,Z1196⟩,⟨(R Z1947 u40 40),Z5661,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2651 u20 20),Z6550,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u74 Z509 74),Z3823,Z7369,(R u74 Z509 74)⟩,⟨Z1394,(R Z5068 u79 79),Z1394,Z1394⟩,⟨Z2176,Z5813,Z2176,Z2176⟩,⟨Z2840,Z6737,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z781 16),Z4163,Z7612,(R u16 Z781 16)⟩,⟨(R u29 Z1509 29),(R Z5257 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2299 45),Z6056,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,Z6846,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3337,Z7027,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u93 Z1070 93),Z4555,Z7748,(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),Z5527,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2518 113),Z6412,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3647,Z7160,(R Z295 u72 72)⟩,⟨(R Z1223 u20 20),(R Z4932 u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1975,Z5701,Z1975,Z1975⟩,⟨Z2731,Z6592,Z2731,Z2731⟩⟩,⟨⟨Z546,Z3873,Z7501,Z546⟩,⟨Z1419,Z5128,Z1419,Z1419⟩,⟨Z2215,(R (R Z5861 u60 60) u124 124),Z2215,Z2215⟩,⟨Z2871,Z6773,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4198 u79 79),Z7642,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5283 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),Z6092,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6870,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,Z7090,(R u1 Z101 1)⟩,⟨Z1120,(R (R Z4611 u60 60) u124 124),Z7768,Z1120⟩,⟨(R u104 Z1845 104),Z5572,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2552 113),Z6460,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3718,Z7320,(R u8 Z359 8)⟩,⟨(R u93 Z1287 93),Z4974,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5736,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2775,Z6664,Z2775,Z2775⟩⟩,⟨⟨Z575,Z4050,Z7525,Z575⟩,⟨(R u84 Z1456 84),(R (R Z5187 u60 60) u124 124),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2238,Z5974,Z2238,Z2238⟩,⟨(R u49 Z2895 49),Z6806,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4244 u60 60) u79 79) u124 124),Z7667,(R u84 Z924 84)⟩,⟨Z1624,(R (R (R Z5310 u60 60) u79 79) u124 124),Z1624,Z1624⟩,⟨(R u109 Z2357 109),Z6150,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,Z6894,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3528,Z7116,(R u8 Z154 8)⟩,⟨Z1147,(R (R Z4684 u60 60) u124 124),Z7793,Z1147⟩,⟨(R u104 Z1861 104),(R (R Z5605 u60 60) u124 124),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2590 49),Z6506,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u74 Z489 74),Z3765,Z7346,(R u74 Z489 74)⟩,⟨Z1348,(R (R Z5026 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2813 u39 39),Z6708,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4112 u60 60) u124 124),Z7572,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5230 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2266 u60 60),Z6010,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2979,Z6827,Z2979,Z2979⟩⟩,⟨⟨Z979,(R (R Z4360 u60 60) u124 124),Z7690,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5449,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2411 109),Z6268,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3267,Z6971,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3311 u124 124),Z7003,(R u65 Z30 65)⟩,⟨(R u84 Z1032 84),(R (R Z4502 u60 60) u124 124),Z7722,(R u84 Z1032 84)⟩,⟨Z1763,Z5501,Z1763,Z1763⟩,⟨(R u113 Z2506 113),Z6381,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3596,Z7140,(R u8 Z261 8)⟩,⟨Z1200,(R (R Z4728 u60 60) u124 124),Z7845,Z1200⟩,⟨(R u104 Z1953 104),Z5668,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u84 Z2661 84),Z6560,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z513,Z3827,Z7381,Z513⟩,⟨Z1402,Z5088,Z1402,Z1402⟩,⟨(R u74 Z2180 74),(R (R Z5840 u60 60) u124 124),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2845,Z6743,Z2845,Z2845⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4172,Z7616,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1529 93),(R Z5263 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2305 45),Z6064,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,Z6851,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,Z7034,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z4573,Z7752,(R u93 Z1083 93)⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u49 Z2523 49),Z6430,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3656,Z7164,Z300⟩,⟨(R u84 Z1232 84),(R Z4936 u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5706 u60 60) u124 124),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2748,Z6630,Z2748,Z2748⟩⟩,⟨⟨(R Z559 u79 79),Z3877,Z7506,(R Z559 u79 79)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5141,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2220,(R (R Z5867 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u104 Z2876 104),Z6777,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4214 u79 79),Z7647,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5298 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2326 109),Z6114,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3170,Z6874,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,Z7100,(R u65 Z115 65)⟩,⟨Z1131,Z4619,Z7779,Z1131⟩,⟨(R u104 Z1849 104),Z5579,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2556 113),Z6472,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3726,Z7331,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1304,(R (R Z4988 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5743,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2780,Z6674,Z2780,Z2780⟩⟩,⟨⟨Z585,(R Z4056 u79 79),Z7534,Z585⟩,⟨(R u29 Z1471 29),(R Z5208 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R u113 Z2933 113),Z6811,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z936,Z4314,Z7671,Z936⟩,⟨Z1639,Z5420,Z1639,Z1639⟩,⟨(R u109 Z2361 109),Z6158,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3233,Z6899,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z176,Z3536,Z7121,Z176⟩,⟨Z1158,Z4696,Z7819,Z1158⟩,⟨Z1868,(R (R Z5622 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2604 113),Z6516,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3794,Z7352,(R u74 Z497 74)⟩,⟨(R u74 Z1353 74),Z5047,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2150,(R (R Z5783 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u103 Z2819 103),Z6719,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4124 u79 79),Z7577,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5234 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2270,Z6018,Z2270,Z2270⟩,⟨(R Z2994 u124 124),Z6832,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u84 Z1016 84),Z4384,Z7694,(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z6280,Z2435,Z2435⟩,⟨Z3274,Z6977,Z3274,Z3274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39485 ok39485)
