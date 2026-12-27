import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s30321 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 1269907) (lf 8264952078723155656732) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 1062958374113345606) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 1153029269094957112) (lf 6510321693) (lf 6510321693))) (node (node (lf 1677860873) (lf 1008895936393117712) (lf 1677860873) (lf 1677860873)) (node (lf 401417) (lf 1638478) (lf 401417) (lf 401417)) (node (lf 117111747322053) (lf 7305649320498383061004) (lf 117111747322053) (lf 117111747322053)) (lf 15906726091)) (node (node (lf 79174434898054) (lf 918839888039215168) (lf 79174434898054) (lf 79174434898054)) (node (lf 7010555477762724118670) (lf 7896125303430559924288) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139655) (lf 1153055654555844622) (lf 44535523139655) (lf 44535523139655)) (lf 1135041812513980596)) (node (node (lf 117108525703317) (lf 85772107743256) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 1062934733740933134) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1153022670682914852) (lf 65426915254295) (lf 65426915254295)) (lf 3326217))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 4362313745) (lf 8265096193911231774748) (lf 4362313745) (lf 4362313745)) (node (lf 8389107741) (lf 6124949611188743929864) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 9076861041537218084932) (lf 16980353181) (lf 16980353181))) (node (node (lf 1006739467) (lf 864780749122306076) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723149) (lf 138552693194836) (lf 59927477723149) (lf 59927477723149)) (node (lf 963880284776317062) (lf 7969786150348663422988) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906480301)) (node (node (lf 44531361882121) (lf 85771570872336) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783085) (lf 9298113888429124780108) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256791060496) (lf 6125057705276382412822) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 7986683961)) (node (node (lf 10256632912558071889926) (lf 117657945423896) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802102669463) (lf 1062934734277804054) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 7969930278730879074340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 13423198254) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 7674593206973476683784) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 9076897081329353392216) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000833945388945089052676) (lf 13691805772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 8265060173910305767468) (lf 103915728511117) (lf 103915728511117)) (node (lf 936859236700815496) (lf 1153051256375050252) (lf 936859236700815496) (lf 936859236700815496)) (lf 17248936145)) (node (node (lf 114910844559497) (lf 116557896908816) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308936883) (lf 936833943771676680) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 8781623039076013375510) (lf 14430134419) (lf 14430134419)) (lf 1153060609204125884)) (node (node (lf 1253401) (lf 918844285347528728) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 140748495478820) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 1153052357497307172) (lf 123709622509769) (lf 123709622509769)) (lf 3359023))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 1035923583015338118) (lf 105565330604086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9445602264933595545776) (lf 1153055654153191432) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1990819)) (node (node (lf 112711552966797) (lf 918841537910636588) (lf 112711552966797) (lf 112711552966797)) (node (lf 91276186993368266130636814) (lf 7822284277342989189172) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 6494001589552452780046) (lf 59928551661581) (lf 59928551661581)) (lf 16577880275)) (node (node (lf 46730922074131) (lf 8264952072126085890064) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322573461) (lf 936833944040112140) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 7305703376888051138596) (lf 134704738771141) (lf 134704738771141)) (lf 2105537)) (node (node (lf 101715094462613) (lf 100066027552796) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717040857240) (lf 1062946279485440048) (lf 101717040857240) (lf 101717040857240)) (node (lf 104576584825608356753915930) (lf 1153035864956862502) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4093878293) (lf 7822284264148849655836) (lf 4093878293) (lf 4093878293)) (node (lf 1400987) (lf 140751447654427) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 8781623057767711047736) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 16913072252) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 8781388846397831544844) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458493610)) (node (node (lf 95667109314694) (lf 13422411811) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959783715618958) (lf 7896161332227578953792) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 7231862348601457147924) (lf 61028197523471) (lf 61028197523471)) (lf 2023543)) (node (node (lf 99516339626117) (lf 7526974227183351070744) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 738675560972320788) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 8707745998485074772004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260685))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 6509764625) (lf 95669054717996) (lf 6509764625) (lf 6509764625)) (node (lf 16980123837) (lf 6051207670890045292552) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 8707836094666878156880) (lf 15101321431) (lf 15101321431))) (node (node (lf 9597722763) (lf 1008895937198424092) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 7084333445201925619756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 7674674273965792755724) (lf 114912455614661) (lf 114912455614661)) (lf 1957999)) (node (node (lf 3288473609) (lf 900805697044971536) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 9298167936022699835476) (lf 12953460911) (lf 12953460911)) (node (lf 15101206733) (lf 7305649325995941199894) (lf 15101206733) (lf 15101206733)) (lf 1693418338862694456)) (node (node (lf 10256777044238822162438) (lf 7527046284777389129752) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 792723704772952100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 9076734923155465437220) (lf 48934106603545) (lf 48934106603545)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682631049378) (lf 117659421818926) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564847) (lf 6789194527430081380360) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 1153056760375722092) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 14228676692) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 9298167914032467279916) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 6125057700878335901710) (lf 5302231115) (lf 5302231115)) (lf 17248919729)) (node (node (lf 936845489248256140) (lf 6641602564839673528336) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 1098963530357309448) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 6789149506826970382372) (lf 64327403610181) (lf 64327403610181)) (lf 17249001695)) (node (node (lf 1677910025) (lf 918817892102406168) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 891803996086911014) (lf 4362543157) (lf 4362543157)) (node (lf 123709622493337) (lf 7969786164642314584102) (lf 123709622493337) (lf 123709622493337)) (lf 3424565))) (node (node (node (lf 10134560903) (lf 878287698908119056) (lf 10134560903) (lf 10134560903)) (node (lf 2617548809) (lf 116560447045686) (lf 2617548809) (lf 2617548809)) (node (lf 1153027620096901296) (lf 6493893502061884063756) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15906676901)) (node (node (lf 7527046286980976582794) (lf 1135001675037114412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122137102) (lf 1008916279774150708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871693) (lf 1153018271159943182) (lf 130305886871693) (lf 130305886871693)) (lf 8389566549)) (node (node (lf 46732801187861) (lf 864770298527350800) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 140746884603916) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 8781442902787499622436) (lf 134704470204565) (lf 134704470204565)) (lf 141304224555201)) (node (node (lf 101715094446217) (lf 10469621788) (lf 101715094446217) (lf 101715094446217)) (node (lf 499739) (lf 140749300785200) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1153051258119880742) (lf 1810587) (lf 1810587)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 846763051944411276) (lf 1135017067730141212) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 1071986464089030764) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 9076861034940148318264) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 954852741401444376) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 123158993305676) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 6494001588452941152268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726093)) (node (node (lf 26939175854093) (lf 963886874261880867) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 9298167925027583557696) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412365) (lf 7674593213570546450452) (lf 53331750412365) (lf 53331750412365)) (lf 135805995245751)) (node (node (lf 7822122132367603810436) (lf 95667712540696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 936833944576983060) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 1153029267752779812) (lf 119311441649815) (lf 119311441649815)) (lf 3244303))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 112161729380396) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 6789140484234552836104) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 1153052360450097232) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624270987) (lf 13087653934) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 9297969755648862617644) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 8707800028486463782924) (lf 114912455614601) (lf 114912455614601)) (lf 16040943791)) (node (node (lf 97316511015053) (lf 94567664025616) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686289) (lf 698139315229851656) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 8781388851895389683734) (lf 123709085524113) (lf 123709085524113)) (lf 14020088513050675347516)) (node (node (lf 118207768879239) (lf 8264916047727113371672) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 936838887815544859) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 9002983975657512042532) (lf 6510288981) (lf 6510288981)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 105565196386356) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 1153018270757289992) (lf 4362543153) (lf 4362543153)) (lf 1925351)) (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 8265006131814288850990) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053954476615417994) (lf 7305649321597894688782) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 140753462198448)) (node (node (lf 1543675923) (lf 8264916043329066860560) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 698140415009931276) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 7969741127546529169444) (lf 64327135043605) (lf 64327135043605)) (lf 140753999085758)) (node (node (lf 48932092846103) (lf 1008889885857792024) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543129) (lf 1071947981182058534) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905638552) (lf 1153018272770555942) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 878296495001272336) (lf 11208351879) (lf 11208351879)) (node (lf 401447) (lf 13423345728) (lf 401447) (lf 401447)) (node (lf 1630403) (lf 6051198665889813790732) (lf 1630403) (lf 1630403)) (lf 16577847527)) (node (node (lf 43433863553039) (lf 107214061289518) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155303) (lf 9298167918430513791028) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 1153030365788028942) (lf 130306960629957) (lf 130306960629957)) (lf 139104664576213)) (node (node (lf 83418980840616371656237060) (lf 918813494055895056) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 738675560569667598) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 7231952429390097743908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3219847)) (node (node (lf 828746454143238280) (lf 138548935098396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 1071957876786708536) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 7969930285327948841008) (lf 1728715) (lf 1728715)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 8117414155484147122316) (lf 8265060165114212745244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 140753461534830) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 7969930296323065118788) (lf 16980353237) (lf 16980353237))) (node (node (lf 900803497552822404) (lf 10940022812) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 15033172046) (lf 26941055082509) (lf 26941055082509)) (node (lf 1468220762288046086) (lf 8707610877302113878028) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 15906676941)) (node (node (lf 3288473615) (lf 7084234350616960499728) (lf 3288473615) (lf 3288473615)) (node (lf 4362477613) (lf 1008922878186094676) (lf 4362477613) (lf 4362477613)) (node (lf 1513262256791076940) (lf 9002839851673342902292) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 1112522164304265398)) (node (node (lf 7822230220957885309060) (lf 13423018008) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091735) (lf 738675561106538518) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191327264458147414166) (lf 8781541981979301953572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211543))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 123156845821996) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 9002749773083725561864) (lf 4362592311) (lf 4362592311)) (node (lf 141302345441489) (lf 9076861052532334362712) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42333143965709) (lf 13087801408) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125901) (lf 918844286689706028) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 9002983962463372509196) (lf 119310502109321) (lf 119310502109321)) (lf 16040911023)) (node (node (lf 114910844559503) (lf 105562780467216) (lf 114910844559503) (lf 114910844559503)) (node (lf 3691421747) (lf 792718755695558664) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 7969822184643240591382) (lf 14430150867) (lf 14430150867)) (lf 141304224719085)) (node (node (lf 963870386017198226) (lf 8264961083723387158552) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825655861) (lf 1062939682415673380) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438565912) (lf 9076861023945032040484) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3440941))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 116560312827956) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557171377) (lf 8781623031379431981064) (lf 106115557171377) (lf 106115557171377)) (lf 1990891)) (node (node (lf 112710479126669) (lf 810742501865848876) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189316623) (lf 1008901980485697582) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 8781388847497343172622) (lf 42336231399437) (lf 42336231399437)) (lf 140753327751344)) (node (node (lf 12013723795) (lf 9297942718657935556624) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 792718755963994124) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 9076545771971115532324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105597)) (node (node (lf 48929945329673) (lf 9298167903037351002136) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 882802294390292528) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 7674728331454972461094) (lf 761939) (lf 761939)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 13356032135) (lf 13356032135)) (node (lf 401445) (lf 117660629778496) (lf 401445) (lf 401445)) (node (lf 1459212463857246274) (lf 6125057699778824273932) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 16577781927)) (node (node (lf 9961593105863934074886) (lf 954862087988478004) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 131403384971431) (lf 918844288031883328) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 1153040261392826382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664461493)) (node (node (lf 99516339626131) (lf 8265096187314162008080) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 828747553117241358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 8707691955289546227748) (lf 48934106587159) (lf 48934106587159)) (lf 3547567)) (node (node (lf 972878684850651272) (lf 8264925057125391384604) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548467) (lf 891820488761327684) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 9003074054247129382960) (lf 1810525) (lf 1810525)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 1269899) (lf 7822239228152575868956) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 1071965573368102982) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 9002902921859335503928) (lf 6241820749) (lf 6241820749))) (node (node (lf 9739988966106397196292) (lf 1134996725959720976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 466953) (lf 14228717652) (lf 466953) (lf 466953)) (node (lf 112713432342661) (lf 7674584201973245181964) (lf 112713432342661) (lf 112713432342661)) (lf 15906726059)) (node (node (lf 783705509597364358) (lf 954868685058244672) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 8265060184905422045248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806791) (lf 6051207677487115059220) (lf 61028331806791) (lf 61028331806791)) (lf 1135041812513849524)) (node (node (lf 99516071190661) (lf 6346382606463792283672) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 1071941932995690510) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 7305793448880598712356) (lf 47834326425623) (lf 47834326425623)) (lf 3178765))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 6509797393) (lf 9298113862040845713436) (lf 6509797393) (lf 6509797393)) (node (lf 12953559221) (lf 1152998479547695112) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 8781623065464292442182) (lf 6510338135) (lf 6510338135))) (node (node (lf 2885787659) (lf 918823944650850332) (lf 2885787659) (lf 2885787659)) (node (lf 90671650296583557193433100) (lf 123159664394326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035937878814244998) (lf 8707655913298387664908) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 139104127590573)) (node (node (lf 3288473613) (lf 6346382602065745772560) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 9298167931624653324364) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556937) (lf 6493992586751244533782) (lf 123709085556937) (lf 123709085556937)) (lf 958553)) (node (node (lf 10256777027746147745798) (lf 123155503644696) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135801968418983) (lf 1071941933532561430) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 8707800041680603316260) (lf 1777753) (lf 1777753)) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 112161863598126) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581247) (lf 7969741112153366380552) (lf 1581247) (lf 1581247)) (node (lf 1153045214564909264) (lf 1153055659521900632) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 81000834017446539126980612) (lf 1335374) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 9298077842039919706156) (lf 130304007577741) (lf 130304007577741)) (node (lf 972888033719779464) (lf 1153052355886694412) (lf 972888033719779464) (lf 972888033719779464)) (lf 17248936113)) (node (node (lf 792713258540826760) (lf 117657408552976) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388627) (lf 972862740790706184) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 1153040261929697302) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1153060608667254972)) (node (node (lf 1677910037) (lf 109961363963928) (lf 1677910037) (lf 1677910037)) (node (lf 466999) (lf 792724804284579878) (lf 466999) (lf 466999)) (node (lf 123709622509721) (lf 1153055656032239652) (lf 123709622509721) (lf 123709622509721)) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 13423263798) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231151800) (lf 1153056753664835592) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8929278100447367282850)) (node (node (lf 6346382602072256233604) (lf 94568939372588) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169894) (lf 8265006135112823734324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 6789149494732342476814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577880243)) (node (node (lf 29139004497941) (lf 9297969740255699828752) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 1062934733606715404) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 7674638258362913259556) (lf 119311307415701) (lf 119311307415701)) (lf 17248821441)) (node (node (lf 101715094462601) (lf 105563585773596) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897432) (lf 1071953478740197424) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827037) (lf 8781623047872106397734) (lf 1827037) (lf 1827037)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 1106053) (lf 1106053)) (node (lf 6241361941) (lf 7896071240443822080028) (lf 6241361941) (lf 6241361941)) (node (lf 855787295240175770) (lf 140751448268880) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241755165) (lf 9002983986652628320312) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 13690847308) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 9002749775282748817420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941613)) (node (node (lf 1187857) (lf 112161125417036) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8265096213702441074752) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 7305649324896429572116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7986667575)) (node (node (lf 117108525670533) (lf 7895909108658213191704) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 747682760227078164) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 8781532974780047196196) (lf 119311441748119) (lf 119311441748119)) (lf 3326221))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 6510092313) (lf 98967589650476) (lf 6510092313) (lf 6510092313)) (node (lf 12685058221) (lf 6789077433839769534472) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 8781623070961850581072) (lf 1843423) (lf 1843423))) (node (node (lf 11476770955) (lf 11544059948) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 7895990184446622285868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125765) (lf 1153022669072302092) (lf 119310502125765) (lf 119310502125765)) (lf 1648378493627121710)) (node (node (lf 5435957257) (lf 702640711941718032) (lf 5435957257) (lf 5435957257)) (node (lf 11879702673) (lf 129752774959212) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556881) (lf 7674584207470803320854) (lf 123709085556881) (lf 123709085556881)) (lf 1024123)) (node (node (lf 100615582834835) (lf 774702704026288152) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 828752501791981604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 1153035864822644772) (lf 6510288983) (lf 6510288983)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 123156980039726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 7674638242969750470664) (lf 1581121) (lf 1581121)) (lf 1990885)) (node (node (lf 112709673787531) (lf 14362632278) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 8264952088618760306734) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 6493992582353198022670) (lf 15772262603) (lf 15772262603)) (lf 15906513073)) (node (node (lf 936845489248256136) (lf 7084324422609508073488) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638579221) (lf 1107970729612066824) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 7231871364596804927524) (lf 48933972254741) (lf 48933972254741)) (lf 17249001663)) (node (node (lf 3825410071) (lf 7822338305145354944536) (lf 3825410071) (lf 3825410071)) (node (lf 466997) (lf 936839992360697894) (lf 466997) (lf 466997)) (node (lf 119311307448473) (lf 8707655927592038826022) (lf 119311307448473) (lf 119311307448473)) (lf 3473717))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 319525) (lf 117659958689846) (lf 319525) (lf 319525)) (node (lf 565315) (lf 7674485122781442850828) (lf 565315) (lf 565315)) (lf 16443547845)) (node (node (lf 7527046286980775231620) (lf 810743601377476654) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524510375) (lf 8265060178308352278580) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 9002839848374808018958) (lf 130306155323589) (lf 130306155323589)) (lf 8389566517)) (node (node (lf 83417800140907063963435012) (lf 8265006115321614434320) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 698139315632504846) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 9002803831672416895012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248821441)) (node (node (lf 119307280490633) (lf 116558702215196) (lf 119307280490633) (lf 119307280490633)) (node (lf 516147) (lf 891813891691561016) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1153052357631524902) (lf 1827027) (lf 1827027)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 990878240020267148) (lf 918820091125661724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 1099008059235991579) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 9003083065844430651448) (lf 16980386013) (lf 16980386013))) (node (node (lf 684626317392527492) (lf 954870333587488792) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633859947400709554314) (lf 138552156323916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 6789149493632830849036) (lf 1630279) (lf 1630279)) (lf 15906726061)) (node (node (lf 44531361898509) (lf 1135023665269669972) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477615) (lf 112163608445004) (lf 4362477615) (lf 4362477615)) (node (lf 44535523155985) (lf 9002758786880050085908) (lf 44535523155985) (lf 44535523155985)) (lf 16577781975)) (node (node (lf 7822230220957885309074) (lf 98966247473176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957911) (lf 972862741596012564) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 7674737337554715590692) (lf 135804250415255) (lf 135804250415255)) (lf 3293455))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 11543363628) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 7674584199774221926408) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 1153055658985029712) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7453250302387237781643) (lf 12080930868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 8264961094718503436332) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502125705) (lf 1153035863212032012) (lf 119310502125705) (lf 119310502125705)) (lf 1958119)) (node (node (lf 114908697059469) (lf 95667175669776) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460881) (lf 698140414741495816) (lf 12953460881) (lf 12953460881)) (node (lf 14027399313) (lf 9076536757075279380502) (lf 14027399313) (lf 14027399313)) (lf 14020088513050675216444)) (node (node (lf 118209782161559) (lf 8264925054926368129048) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 936838892849070116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 9076770951952484466724) (lf 53332287332377) (lf 53332287332377)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 3691372583) (lf 13423247412) (lf 3691372583) (lf 3691372583)) (node (lf 11806208975238779568176) (lf 9002839845076273135624) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1990887)) (node (node (lf 95117487743109) (lf 16912769148) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 918844286823923758) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 7674584203072756809742) (lf 1679437) (lf 1679437)) (lf 130857723101360)) (node (node (lf 10134659219) (lf 7084333429808762830864) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 738675560435449868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 8707610890496253411364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140753998954686)) (node (node (lf 1677893641) (lf 7896161310237346398232) (lf 1677893641) (lf 1677893641)) (node (lf 466969) (lf 1098969578946330662) (lf 466969) (lf 466969)) (node (lf 977398781112287384) (lf 7969822193439333613606) (lf 977398781112287384) (lf 977398781112287384)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 13355835527) (lf 13355835527)) (node (lf 466983) (lf 112163071557696) (lf 466983) (lf 466983)) (node (lf 1663171) (lf 6051207673089068548108) (lf 1663171) (lf 1663171)) (lf 16040911047)) (node (node (lf 9961448974183116652550) (lf 1008901984982138926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 8265006136212335362102) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 8707800029585975410702) (lf 130305886822541) (lf 130305886822541)) (lf 139104664576181)) (node (node (lf 86321931657363) (lf 7822338300747308433424) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 738668412469018638) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 7305739405685070168100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 972861642219094152) (lf 7895981168451274506268) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 352283) (lf 1098979471933243419) (lf 352283) (lf 352283)) (node (lf 1728667) (lf 8707800048277673082928) (lf 1728667) (lf 1728667)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 1946361873) (lf 9298077833243826683932) (lf 1946361873) (lf 1946361873)) (node (lf 8389107765) (lf 140753863868443) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 8707836088069808390212) (lf 14832803997) (lf 14832803997))) (node (node (lf 900803498022609030) (lf 13087506460) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926672416805) (lf 16912449614) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 1153012773467504652) (lf 127008023060679) (lf 127008023060679)) (lf 15906676909)) (node (node (lf 5435957263) (lf 7526956208386795044880) (lf 5435957263) (lf 5435957263)) (node (lf 3288702993) (lf 1008923977697722454) (lf 3288702993) (lf 3288702993)) (node (lf 12396644407632502292496) (lf 8781623037976501747732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974965)) (node (node (lf 1237015) (lf 112160387203096) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 747682760361295894) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571222) (lf 9002902910864219226148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 138550008840236) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 1153011673687425032) (lf 4362592303) (lf 4362592303)) (node (lf 9445746397716005191888) (lf 9003083083436616695896) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 42334217707533) (lf 1638563) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511141) (lf 1008916279237279788) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013001) (lf 1153040261258608652) (lf 119311039013001) (lf 119311039013001)) (lf 17248936173)) (node (node (lf 97316510998665) (lf 13422952464) (lf 97316510998665) (lf 97316510998665)) (node (lf 3557187603) (lf 828747552714588168) (lf 3557187603) (lf 3557187603)) (node (lf 16309199059) (lf 9002839852772854530070) (lf 16309199059) (lf 16309199059)) (lf 141304224719069)) (node (node (lf 7896026202252887867526) (lf 7822284261949826400280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 1071946881670430756) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509781) (lf 1153051257985663012) (lf 123709622509781) (lf 123709622509781)) (lf 3457325))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 127005875298439) (lf 117659824472116) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197728441) (lf 9003074032256896827400) (lf 141300197728441) (lf 141300197728441)) (lf 1925315)) (node (node (lf 112711552868493) (lf 864785697394393132) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060967) (lf 9298167915131978907694) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 9002749776382260445198) (lf 59928820162629) (lf 59928820162629)) (lf 16577896691)) (node (node (lf 14161207443) (lf 7084360451406527102992) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 828747552983023628) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 1153012775078117412) (lf 119311307530389) (lf 119311307530389)) (lf 17249050849)) (node (node (lf 5972893705) (lf 94568469331996) (lf 5972893705) (lf 5972893705)) (node (lf 106115288703129) (lf 891809493645049904) (lf 106115288703129) (lf 106115288703129)) (node (lf 761883) (lf 8707745999584586399782) (lf 761883) (lf 761883)) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 918823943845543952) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 466981) (lf 123158187999296) (lf 466981) (lf 466981)) (node (lf 1459208065340948484) (lf 6493992581253686394892) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 15503777959)) (node (node (lf 96216999387275) (lf 1135006073083625524) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105872015) (lf 1008916280579457088) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 9076861011850404134926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664330421)) (node (node (lf 117108525670547) (lf 9298113855443775946768) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 882790748645785614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 8781478931584518651940) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 1269787) (lf 9297942725255005323292) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 1062957274601717828) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 9076861030542101807152) (lf 6510321749) (lf 6510321749)) (lf 3211591))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 90119) (lf 90119)) (node (lf 1286173) (lf 7896026204447548293148) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 1062963871671484496) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 9002947957855609290808) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432583) (lf 1135014318145765392) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 14362935382) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 7969732107153134878732) (lf 117111478853765) (lf 117111478853765)) (lf 16040943819)) (node (node (lf 95667176464522) (lf 963875884313002048) (lf 95667176464522) (lf 95667176464522)) (node (lf 8781442908838841073806) (lf 9298077853035035983936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 6125057704176870785044) (lf 44535523106831) (lf 44535523106831)) (lf 1103514964915290292)) (node (node (lf 117108257235077) (lf 7084252369413516525592) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508503) (lf 140747891392526) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641372183) (lf 7674728330355460833316) (lf 52232641372183) (lf 52232641372183)) (lf 3195149))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 6510092317) (lf 9298122869240100470812) (lf 6510092317) (lf 6510092317)) (node (lf 12953559213) (lf 6051171642093026263048) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 9076861042636729712710) (lf 6510338127) (lf 6510338127))) (node (node (lf 2885804043) (lf 89620667285532) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238059478307651620) (lf 138552827412566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 9002803818478277361676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127393965)) (node (node (lf 5435957261) (lf 6420169578360718196752) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 1135030259721961550) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 6789140491931134230550) (lf 14027432137) (lf 14027432137)) (lf 958521)) (node (node (lf 84023517546404981246148614) (lf 138548666662936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 747687708499165220) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 8781587017975575740452) (lf 53332287348821) (lf 53332287348821)) (lf 3211553))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 11677581358) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 9002758780282980319240) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214430691536) (lf 9076870070726705397868) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 81000834017453136398098436) (lf 1597518) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 8265096202707324796972) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819656) (lf 6051198666989325418510) (lf 972891882211819656) (lf 972891882211819656)) (lf 16040730801)) (node (node (lf 936828446616682632) (lf 123154966773776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308953267) (lf 1062934733338279944) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 9076861016248450646038) (lf 1744981) (lf 1744981)) (lf 1139544861982818492)) (node (node (lf 13745439023113) (lf 963880281621315608) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 828753601303609382) (lf 3825655833) (lf 3825655833)) (node (lf 119311441666201) (lf 6789194543922755797030) (lf 119311441666201) (lf 119311441666201)) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 112162400469046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151792) (lf 6051171644292049518604) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443613413)) (node (node (lf 7526974222789667537028) (lf 107213927071788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957880799342247591950) (lf 9298023803242437673012) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724082829) (lf 1153012773601722382) (lf 114912724082829) (lf 114912724082829)) (lf 1108019665060905138)) (node (node (lf 46731190542357) (lf 8264961079325340647440) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 1071941932861472780) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 7969786163542802956324) (lf 134704738771093) (lf 134704738771093)) (lf 17249050849)) (node (node (lf 119307280507017) (lf 13423050780) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565532881048) (lf 1098975076504469552) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810643) (lf 9002983976757023670310) (lf 1810643) (lf 1810643)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 8265006121918684200988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 140751448006736) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 9076770962947600744504) (lf 8389369885) (lf 8389369885))) (node (node (lf 110510650499205) (lf 774708756306296856) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772000427) (lf 116561923440716) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 9076536751577721241612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792233005)) (node (node (lf 9346855575561) (lf 112163272900684) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719405) (lf 9298113881832055013440) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 7674584206371291693076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880279)) (node (node (lf 117110136348821) (lf 8264843990133075312664) (lf 117110136348821) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 792718756500865044) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 9002893903664964468772) (lf 122610110881943) (lf 122610110881943)) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 6510092305) (lf 105564659515436) (lf 6510092305) (lf 6510092305)) (node (lf 12685058205) (lf 6125057697579801018376) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 9003074071839315427408) (lf 1827031) (lf 1827031))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 8264925065921484406828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 7969876222341210996748) (lf 110514274869385) (lf 110514274869385)) (lf 201218077605934)) (node (node (lf 5436219409) (lf 7895909104260166680592) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 698134917183275016) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432081) (lf 7969732112650693017622) (lf 14027432081) (lf 14027432081)) (lf 2072701)) (node (node (lf 118207768879251) (lf 7822194189957278826520) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 882795697320525860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 8707836070477622345764) (lf 53332287348761) (lf 53332287348761)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682161262724) (lf 138550143057966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592313) (lf 7969786148149640167432) (lf 4362592313) (lf 4362592313)) (lf 1876163)) (node (node (lf 95118293049483) (lf 14362894422) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 8264961095818015064110) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 6789140487533087719438) (lf 13758980235) (lf 13758980235)) (lf 17248690353)) (node (node (lf 936845489248239752) (lf 7527046280379342618640) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412517) (lf 140747891343368) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 7305658340891777351716) (lf 64327403610133) (lf 64327403610133)) (lf 16577847487)) (node (node (lf 5972893719) (lf 7896125281440327368728) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 972868789379727398) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 9002803832771928522790) (lf 123709622395033) (lf 123709622395033)) (lf 3506485))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (node (lf 3825606695) (lf 123157516910646) (lf 3825606695) (lf 3825606695)) (node (lf 581699) (lf 8707502790911056789516) (lf 581699) (lf 581699)) (lf 16443547813)) (node (node (lf 7527046286980976582788) (lf 864786796906020910) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524510351) (lf 7896161325630509187124) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 1153022669206519822) (lf 114912724033677) (lf 114912724033677)) (lf 7852433461)) (node (node (lf 83418980732527781374738436) (lf 109960827093008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 698140415144149006) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 9076590807967389319204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162371)) (node (node (lf 119309428007061) (lf 117658213859356) (lf 119309428007061) (lf 119309428007061)) (node (lf 516139) (lf 936849887965347896) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 9002839867066505691184) (lf 1827019) (lf 1827019)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 990895282651873428) (lf 7822338307344378200092) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389140541) (lf 1099008061853302892) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 9076897063737167347768) (lf 15101304989) (lf 15101304989))) (node (node (lf 7379382255801213173892) (lf 963877532842246168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 14227767374) (lf 1417261) (lf 1417261)) (node (lf 1468220762757849154) (lf 7231871351402665394188) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 139104127639725)) (node (node (lf 1140973577) (lf 5756068777307456864272) (lf 1140973577) (lf 1140973577)) (node (lf 3288719377) (lf 1008918480139583564) (lf 3288719377) (lf 3288719377)) (node (lf 53331750412305) (lf 6789194534027151147028) (lf 53331750412305) (lf 53331750412305)) (lf 16577781943)) (node (node (lf 7822230218758660702340) (lf 100065759117336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669491) (lf 1062934734143586324) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 7969885242734605287460) (lf 135804116066455) (lf 135804116066455)) (lf 3277077))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 116559775957036) (lf 1351843) (lf 1351843)) (node (lf 16980091037) (lf 7969732104954111623176) (lf 16980091037) (lf 16980091037)) (node (lf 123710025179345) (lf 8781713147352444665944) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 7896071249239915102252) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 8707836057283482812428) (lf 119311039013061) (lf 119311039013061)) (lf 16040911023)) (node (node (lf 97316511015049) (lf 98965710602256) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446912544912) (lf 738675560167014408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 7969741119849947774998) (lf 15101206673) (lf 15101206673)) (lf 14020088513050138345532)) (node (node (lf 819738705199775878) (lf 8264952076524132401176) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515577) (lf 936838890701586468) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 1153040262869221412) (lf 5973385241) (lf 5973385241)) (lf 3375405))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 112162266251316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115691389105) (lf 1153022668803866632) (lf 106115691389105) (lf 106115691389105)) (lf 1892547)) (node (node (lf 112709673787525) (lf 16913031292) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 109962840358958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 7969732108252646506510) (lf 44535388921925) (lf 44535388921925)) (lf 1153052362329948336)) (node (node (lf 12013707411) (lf 783705505234534416) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 738667312957390860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 8781397866791225835556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140753462083774)) (node (node (lf 3825410069) (lf 8265096191712208519192) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719541) (lf 140748629696550) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905540248) (lf 9002839861568947552294) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 810737552788455440) (lf 11208417415) (lf 11208417415)) (node (lf 319497) (lf 12885540928) (lf 319497) (lf 319497)) (node (lf 1728707) (lf 6124994649384040972300) (lf 1728707) (lf 1728707)) (lf 16040911015)) (node (node (lf 9961593089371192508422) (lf 1135002774548742190) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131403519221927) (lf 1008916279908368438) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 1153035863346249742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 134706483601589)) (node (node (lf 99516071190675) (lf 8265060158517142978576) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 747682759824424974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 7674674287159932289060) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3449251)) (node (node (lf 972878684850667668) (lf 8264916049926136627228) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94905178124558540946620442) (lf 140749836845083) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 9002947953457562779696) (lf 1663131) (lf 1663131)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 4362313753) (lf 1008892084881047580) (lf 4362313753) (lf 4362313753)) (node (lf 4094009373) (lf 5239505895649074839560) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 8781623064364780814404) (lf 16980353229) (lf 16980353229))) (node (node (lf 900803498022609028) (lf 774708756574732316) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926672416781) (lf 117661971955796) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 6789194529629104635916) (lf 118210990497927) (lf 118210990497927)) (lf 16980484301)) (node (node (lf 44533509398543) (lf 684626313432203280) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 1135030264822464608) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513254010252525584) (lf 9002983966861419020308) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 974937)) (node (node (lf 47832447000599) (lf 10201186328) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 792718756635082774) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 9076689887159191650340) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391773))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 98967723868206) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 6494001586253917896712) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 9076870059731589120088) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42334217805837) (lf 1638595) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 918828887218683948) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819716) (lf 8781713105571002810380) (lf 972891882211819716) (lf 972891882211819716)) (lf 16040960209)) (node (node (lf 114908697043081) (lf 112159850332176) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282405043) (lf 882790748243132424) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 1153022669743390742) (lf 14295916691) (lf 14295916691)) (lf 1153060609204256988)) (node (node (lf 963870386017198214) (lf 7896071238244798824472) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655861) (lf 1098968476816801819) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764553) (lf 9003083054849314373668) (lf 119311441764553) (lf 119311441764553)) (lf 3506477))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 819750800901554310) (lf 123157382692916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 141300197695665) (lf 9076861008551869251592) (lf 141300197695665) (lf 141300197695665)) (lf 1925283)) (node (node (lf 95118293049477) (lf 109962706837548) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060943) (lf 8264961099116549947444) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 9076536752677232869390) (lf 44535388872717) (lf 44535388872717)) (lf 16443662547)) (node (node (lf 7748434236364146507923) (lf 7527082309176361648144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 882790748511567884) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319301) (lf 6789194542823244169252) (lf 134704470319301) (lf 134704470319301)) (lf 17249050817)) (node (node (lf 5973155865) (lf 95667980976156) (lf 5973155865) (lf 5973155865)) (node (lf 105565532897460) (lf 936845489918836784) (lf 105565532897460) (lf 105565532897460)) (node (lf 778323) (lf 1153030367398641702) (lf 778323) (lf 778323)) (lf 3350935))) (node (node (node (lf 1122313) (lf 918841536031588368) (lf 1122313) (lf 1122313)) (node (lf 303113) (lf 138551351017536) (lf 303113) (lf 303113)) (node (lf 1459212463387459588) (lf 6789140486433576091660) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1925227)) (node (node (lf 96216999387271) (lf 864791194952532022) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458746023) (lf 918839882334961728) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 1153051256509267982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 134705544077493)) (node (node (lf 86321931657349) (lf 8265105194513416765456) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 891797947900542990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 9002839860469435924516) (lf 65426915254343) (lf 65426915254343)) (lf 3211529)) (node (node (lf 237595) (lf 7084360458003596869660) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 1071964473856475204) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 1153052358302613552) (lf 6510321741) (lf 6510321741)) (lf 3227975))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 1946329101) (lf 864776895597117468) (lf 1946329101) (lf 1946329101)) (node (lf 1466523) (lf 1071971070926241872) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 1153035866164822072) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499207) (lf 734172511369134104) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485291) (lf 15034024032) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 8707601870102859120652) (lf 125908377247941) (lf 125908377247941)) (lf 16040943787)) (node (node (lf 95667176464518) (lf 1135012670153392192) (lf 95667176464518) (lf 95667176464518)) (node (lf 8781505959783715651726) (lf 1008911876090347584) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806735) (lf 6493992585651732906004) (lf 61028331806735) (lf 61028331806735)) (lf 1135041811574325428)) (node (node (lf 117110136316053) (lf 900805697581842456) (lf 117110136316053) (lf 117110136316053)) (node (lf 30239992635415) (lf 698140415546802196) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 7969876235535350530084) (lf 65426780905495) (lf 65426780905495)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362280977) (lf 9298167905236374257692) (lf 4362280977) (lf 4362280977)) (node (lf 12953559197) (lf 6789041405042750504968) (lf 12953559197) (lf 12953559197)) (node (lf 6376054863) (lf 1153052359779008582) (lf 6376054863) (lf 6376054863))) (node (node (lf 5033287691) (lf 963877533110681628) (lf 5033287691) (lf 5033287691)) (node (lf 90673421184014633310388236) (lf 138553498501216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575395639430) (lf 1153018271025725452) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298226494919463764140)) (node (node (lf 44533509398541) (lf 7084252365015470014480) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751783057) (lf 8265105231896812109908) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912724066449) (lf 7231862349700968775702) (lf 114912724066449) (lf 114912724066449)) (lf 729145)) (node (node (lf 10256777044238889312262) (lf 7084324427007554584600) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 747687706351681572) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 9002947946860493013028) (lf 5973401685) (lf 5973401685)) (lf 3244321))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 116559910174766) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564855) (lf 1153012773199069192) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 9076897092324469669996) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 14228414548) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884133) (lf 8265105209906579554348) (lf 130304812884133) (lf 130304812884133)) (node (lf 972891882211803272) (lf 6051207674188580175886) (lf 972891882211803272) (lf 972891882211803272)) (lf 17248919761)) (node (node (lf 7674638247921714299016) (lf 138548129792016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 1071941932593037320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 6494001601647080685604) (lf 46734814781461) (lf 46734814781461)) (lf 17249001711)) (node (node (lf 48929945346069) (lf 1008916277895102488) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543157) (lf 882796796832153638) (lf 4362543157) (lf 4362543157)) (node (lf 123709622493385) (lf 7674638259462424887334) (lf 123709622493385) (lf 123709622493385)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 734172510832263184) (lf 9597689991) (lf 9597689991)) (node (lf 3288653861) (lf 12214452278) (lf 3288653861) (lf 3288653861)) (node (lf 1153027620231119024) (lf 6124958620587021942796) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676933)) (node (node (lf 7527046280383705464964) (lf 1008913530458210348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 918844287226576948) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 7674638246268285353998) (lf 130305886871749) (lf 130305886871749)) (lf 2007157)) (node (node (lf 46732801155093) (lf 7527136352371890192400) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859493557) (lf 140746883817484) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007206597) (lf 8707655926492527198244) (lf 134705007206597) (lf 134705007206597)) (lf 17249050817)) (node (node (lf 119309428007063) (lf 112160655638556) (lf 119309428007063) (lf 119309428007063)) (node (lf 499755) (lf 1107982275759226928) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 9076861025044543668262) (lf 1810635) (lf 1810635)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 103914386137229) (lf 1008916278163537948) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575925) (lf 1062968269717995608) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1153040264211398712) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370117) (lf 810737553325326360) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452171) (lf 117661435084876) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 1153011673955860492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16980484331)) (node (node (lf 1140973581) (lf 1008918477656555596) (lf 1140973581) (lf 1140973581)) (node (lf 35737416622125) (lf 8265105220901695832128) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 7969732111551181389844) (lf 1712209) (lf 1712209)) (lf 16577880247)) (node (node (lf 6641530511650192507012) (lf 94568200896536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 891797948303196180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 9076680879959936892964) (lf 135804250415303) (lf 135804250415303)) (lf 3211535))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 1297071878934036496) (lf 13423181868) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 16980091061) (lf 6493992579054663139336) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 9076861048134287851600) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 8264952087519248678956) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013063) (lf 7969930265536739541004) (lf 119311039013063) (lf 119311039013063)) (lf 1958123)) (node (node (lf 79724190736521) (lf 8264843985735028801552) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460909) (lf 698136016694919176) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 8707601875600417259542) (lf 15101206729) (lf 15101206729)) (lf 14020088513050675347548)) (node (node (lf 100615582834823) (lf 7895981166252251250712) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 891802896575283236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 8781623046772594769956) (lf 5973401625) (lf 5973401625)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 100067638165556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592305) (lf 9002803816279254106120) (lf 4362592305) (lf 4362592305)) (lf 1876131)) (node (node (lf 112710479093899) (lf 15033720928) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 7896071250339426730030) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 7231862345302922264590) (lf 15772246155) (lf 15772246155)) (lf 140753462198480)) (node (node (lf 1204243) (lf 774698305979777040) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 698136016963354636) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 7674593222366639472676) (lf 51132995510293) (lf 51132995510293)) (lf 140753999085790)) (node (node (lf 48929945346057) (lf 963853888912998424) (lf 48929945346057) (lf 48929945346057)) (node (lf 532537) (lf 1062940781927301158) (lf 532537) (lf 532537)) (node (lf 1008925627905638600) (lf 9076590809066900946982) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3522869))) (node (node (node (lf 10134610055) (lf 774708755769425936) (lf 10134610055) (lf 10134610055)) (node (lf 3288653833) (lf 138550679928886) (lf 3288653833) (lf 3288653833)) (node (lf 1614019) (lf 1152999579327774732) (lf 1614019) (lf 1614019)) (lf 15369543845)) (node (node (lf 1171471) (lf 95668451000366) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 8265096207105371308084) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323533) (lf 7969885230639977381902) (lf 130306155323533) (lf 130306155323533)) (lf 68727329169461)) (node (node (lf 83418980840614172431630340) (lf 1008916277358231568) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 738668406630473742) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406036) (lf 1153018272636338212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195139)) (node (node (lf 119309428007049) (lf 123155772080156) (lf 119309428007049) (lf 119309428007049)) (node (lf 516123) (lf 1062950677531951160) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 1153022671488221232) (lf 1826971) (lf 1826971)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 990895282651873420) (lf 7896125283639350624284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 1108015261108060268) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1153055657374416952) (lf 14832804045) (lf 14832804045))) (node (node (lf 900799099506311300) (lf 1134996726496591896) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403964965) (lf 14362001486) (lf 59926403964965) (lf 59926403964965)) (node (lf 1468216364241534982) (lf 7674593209172499939340) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 16980484325)) (node (node (lf 44531361898505) (lf 83572547584016) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622097) (lf 117661166649422) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 9002803822876323872788) (lf 53331750395921) (lf 53331750395921)) (lf 16577650871)) (node (node (lf 7822230220957683957892) (lf 105563317338136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 1098963531162615828) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 8707755005684329529380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162391))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 117659287601196) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 8707601867903835865096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709890961617) (lf 9003074076237361938520) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 24740957921293) (lf 12886237248) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 8265006130714777223212) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 8781623033578455236620) (lf 114912455598217) (lf 114912455598217)) (lf 1958063)) (node (node (lf 114908697059465) (lf 100065222246416) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 747682759421771784) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9002803823975835500566) (lf 5839167571) (lf 5839167571)) (lf 114852565098911132447113276)) (node (node (lf 963853893275631750) (lf 7084369463003828371480) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953558581) (lf 972867689868099620) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288921) (lf 9003074047650059616292) (lf 6510288921) (lf 6510288921)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 12080234548) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 1153035862943596552) (lf 141300197744825) (lf 141300197744825)) (lf 1892515)) (node (node (lf 95118293082253) (lf 783720904101576748) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 8265060175009817395246) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 8707601871202370748430) (lf 59928551710789) (lf 59928551710789)) (lf 140753461969072)) (node (node (lf 14161191059) (lf 8264925050528321617936) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 747682759690207244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 9002758795676143108132) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 135255903944894)) (node (node (lf 5972893717) (lf 8265105198911463276568) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974297) (lf 828759098861748272) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627771322520) (lf 1153022670817132582) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3440955))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 13355901063) (lf 13355901063)) (node (lf 3288637449) (lf 116561118134336) (lf 3288637449) (lf 3288637449)) (node (lf 1613893) (lf 7969669056758351577100) (lf 1613893) (lf 1613893)) (lf 16577781959)) (node (node (lf 81605370723237347941498886) (lf 864790095440904244) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 8265060179407863906358) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 8781623034677966864398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664461525)) (node (node (lf 117108257235091) (lf 963849490866487312) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 792718756098211854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 7969822192339821985828) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 972878684850667656) (lf 783712102304301084) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564861) (lf 140749837393976) (lf 1564861) (lf 1564861)) (node (lf 999920077649821850) (lf 1153035865627951152) (lf 999920077649821850) (lf 999920077649821850)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 6509797401) (lf 7896161312436369653788) (lf 6509797401) (lf 6509797401)) (node (lf 8389107757) (lf 6051162634893771505672) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 9002983993249698086980) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 783715955829489692) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 123159530176596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 7674638245168773726220) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16980484269)) (node (node (lf 1140957193) (lf 8264825971336519286800) (lf 1140957193) (lf 1140957193)) (node (lf 4362477585) (lf 8265096220299510841420) (lf 4362477585) (lf 4362477585)) (node (lf 1513262256791076880) (lf 9076861015148939018260) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 974905)) (node (node (lf 47832446984211) (lf 116558433779736) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669479) (lf 891797948437413910) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 1153030367264423972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 3557138469) (lf 105564793733166) (lf 3557138469) (lf 3557138469)) (node (lf 12953575607) (lf 6789149491433807593480) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942040) (lf 1153052360986968152) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 80999653353768227677749252) (lf 13691543628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 7896125292435443646508) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 9076861010750892507148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960177)) (node (node (lf 114910844559501) (lf 9664315408) (lf 114910844559501) (lf 114910844559501)) (node (lf 12148170899) (lf 891797947497889800) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 7969876227838769135638) (lf 16309215443) (lf 16309215443)) (lf 1153060609204256956)) (node (node (lf 963870385950048390) (lf 8265006119719660945432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 1098968479434702884) (lf 4362543159) (lf 4362543159)) (node (lf 119311441764505) (lf 9076870031144286797860) (lf 119311441764505) (lf 119311441764505)) (lf 3522861))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531652258) (lf 138550545711156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 869299194305118384) (lf 1153052355618258952) (lf 869299194305118384) (lf 869299194305118384)) (lf 1990851)) (node (node (lf 112710479093893) (lf 918828892922937388) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 7527136372163099492404) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 1153011674090078222) (lf 59928820162573) (lf 59928820162573)) (lf 16443662515)) (node (node (lf 1220629) (lf 7822230214356251344912) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 891797947766325260) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 7231916400593078714404) (lf 121510599237781) (lf 121510599237781)) (lf 2105569)) (node (node (lf 84122774184073) (lf 98966515908636) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 972874286937866288) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778315) (lf 8707800042780114944038) (lf 778315) (lf 778315)) (lf 3375425))) (node (node (node (lf 1140924421) (lf 107212048023568) (lf 1140924421) (lf 1140924421)) (node (lf 466993) (lf 13691846732) (lf 466993) (lf 466993)) (node (lf 11953868503918561476612) (lf 7231862344203410636812) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16040960235)) (node (node (lf 783705509597364358) (lf 109964049014848) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384938639) (lf 7822338327135587500096) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 1153052356020912142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135041812513980628)) (node (node (lf 99516339658901) (lf 9298167898639304491024) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 936833944174329870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 9076626836764408348708) (lf 48934106488855) (lf 48934106488855)) (lf 3260681)) (node (node (lf 1286299) (lf 900818891990007836) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 936857584546742342) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1153056756349190192) (lf 8389402717) (lf 8389402717)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p30321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125c3ee88029f27002c00b87ab8aca0db40ca419f9b0a01b46c9806719a601ac6a780691a5611ac6d1805104e609c46ba8d63033e320c3fa87ab1b520e2c38d8f730b0e369c6d587ff08ba21141f2879b06da06a40a88d0c8f5701440368d9300d601a469587f51a9e2ecc3d58f9188ba36aa7c7c7190ce23bb23d5c23308d6042c028800b002a0f941f18381067a0e6c795842d08160ac4073833509a60b5c23d87ab04a91fd60e081ef03d23684686857f02a23de20cfc23308d60284270847b0fea1fb441a88530f621db43fc8009092e12640cf80f104a93e3616180e709a613cc6c2802f08f5162e2c6858b0bed3e2e2848da49f13196437f459f88d6152423e459d8b3a17ac2cf4f878b7e14e42cd4f858db619ac3314f838a9611f27c0c46b00c6161c7bfcf731eee06927bec66b0ac23c327bdc7270e4635d41b68da69ef311b424c81a31eef0dfc3ff4f75839e15fc4e24f738b0e12627b8c1e500d202621d8c67700da12921d7c3af07fe0ec27b7c03b025e3ce27b6c05b03453dae02d80a100113da642587909ecf003c00581b4893f11c424f437f908a1e6a1bdc37f07f20dea7b2c60f0c5218f2746c0791d193d8e0c0861b0add2ac620a840f08222ac27b0c5e31ebf111c3a941bd8076024c00a80e6837306f400b81b89ebb08d402282468e0f183c2e3863c8e071c1c32587029eb700740678e589eb3184c2978f578eca19027aac72b0c1202ec778868d1ea70aa47a8c85f0f7721243dd4f4f8dd61bb458647bf8fd61efa173c28705cd3d36337824e9e9702a40714f498db61c027a3c6db0cd61c027a2c39b072a102a7a1c889044e22da7a0c99713260edc4ca4f3f888a0ea2792c661004d339e0a981b6993f1d7c3214c6b9e4a327c635812319cd3cf633f86a69e7702a407f4f398152039a79bc76108c93cd60bd8f2e84cb19e41324f33884a3ba622184648c8b3ba479946438c8a178c32147db87ea1fac3ed4f3393463cc610d89ee9e5f186c7254f2d9dce3cb411689969e5b268c773c229044e29ea10bc1ff042d2616773822d0452088c4c24f2b9e56089c11089809e57265c10d89e2993f04640878c9e9e53080c0ff80e48a7714ec3724f2781520402792c11b024a04b46344e4184720a2c0134e158882117a24bc46d092d383670a87250e46383270ace150e4e3902791c33d08153c8611b86750cc53c7e33a806b04c13c7604c809b1e37019c0a44f1985b225524bdc97b12c61ba44af497b8dd61bb44bd4f1790aa1df278acf03101d3c4e3fc88530ef53c462a98f0f90ba206642788189e1b11bc25c8041091d3c2e33186e10bed3c2621d8452909b217439487758eea2132783c4150e613c162ff872e892b11b424a4f0390a61fe2398c72b0e611cbe395872e9e033c0459981c316613c060e981c9170d3bfe395841b0e613bf6235847a9df71b742fb4ef9815e03fa076c6fb0e8103a6074800d01d93bde30b848109ed3bd631687170ea53bce37b86f10cc53bc620f868d0e693bbe221862b0ec61d4c33884290c261d0c33f81989ddb18ac3b18eeb88861d52774c22904462602773cee7131a08844df4ee78436089c50644698c3a1d0a0ccc7410e861b6c33286628327064c007819888cf08d401f866d06d6093204ec46907ee119a04dc09d0016026a772c04b09153b8e00e801702013b8600487718ee21dba76fc68509a1129e03b84710b2a19dc2534edd88921d5a76dc237073a098a76cc4470ea1159e2b285d08abb15742b385f69daf19dc36d83a10e313b561a2840a9da7185c27d4ed1867a0eaa767c04b03293b3600e81b69d97054c0dd4ec988de08d402680269d8f14e42fb4ec58cce13c42484b83970617da761c66f009a1232760c6db0e310bc60aa840a8167080c05942eb85e20bac2054e959d2a11f2414c84510513afe23884a0894711c42514ebd8ce619ec1814ebb88e219ec2514eb98cf2098a75bc23704c93ad60ac81b49d67054c0da4eb188620852757c18b02f6009a756c177030a009a755c289060d085630d82149d53185c2b64ea78cee3a9623884a69d4711c433d84a69d1307fc7444ea1846e19ec1324e9f884e119274ec6110a4613da74dc7590ec22c423c3c84b0f0d3a6621484649d2f1e540b74e8783fe3a1a406c86510193a560b78e938fe63a4642287948f9f1b6c37f47798ef21f3a747c8550fdd3a3633d82629043219441047b790b61eda745c85910713a0e0ff8e829d13187c743c427042d209e3f78855104d1e8630f87a08f3f1f24427879e9d0718847414e8584060402741c435042d3a06375841b0e6539fe3e4884f10b939f614483029cf71ddc4304e71883239c273cc3db1c9d39de11c823b081539d614482d08f571eac42987ec9caf1cac72b4e7380ce025c00681009ce31cac30686eb0e651e7642d879c9cdf39842294e6d8fc21f1e42d87c69cd711cc23a85f69cd31b6c3814e678b4e14dc2aa4e65851210ac2054e638e560f2437584530e62398642c87e09cbf27944cc8a531cbb10b40bf8e4a9cb7088449d4e59842e084c21681949caf18343994e55830e07e2082c105002a041a3f4c7790fd11f0e42487c28f8321943e04e5382a6009a728c5390add216642d88589c9f108c22f4e4d87da0aa23d0c1ff01c210c410b47778eee1e8210ac1ff03020852725c1ff0429) (ReplayFast.packedGroup 6 0x1dfc6d482731a9e01ac1ad84599b2619e422c477f88da3dfa22cc23704c609841c090070ffe0e16422879b03410d6e6ba827f1ac5072677087fa83470e147c0407f98660a0c6ba807f00b23fe46c9407f98660a0c6ba82751a9e01fc03c8f991b52405c61982831aea09d46a7807f1fee34ac0e48ff31ac630cc13a8d4f00fe01e433d82831aea2ecc7ad845903460d940f683e48347343461982831aea09d46a7807f1fee34ac7f98d63046e01e433d826105e6334c746838102a200b408a81a10efe020a03fcc3300fe36840ed807f034634346c9846d18660d6c2bb84990ffa212c3c887f910a61dec3fd88550fde09d46a782831aea3fcc6b18eb300ea01c4767859d19a6020c80e800105ae0bd47c580f69d6713146198d9304ea353c11b82831aea3fcc6b18f990b3a0e7476d81e104ba19d41798da519a614244e1407f8346343461982751a9e0a0c6ba81ed00fe34ac1ce80751d6501fe61981c91b2611b4619835b0aee12643ff88450f361fe4429877b0ff621543f782751a9e01fc0388ecf19a6020c0018f6c80ff364c2368c3306b615dc24c87ff108a1e6c3fe884b0f2209d46a782371fe6358c7c98001000601fc0d2838104c6097433a82d705e63694669850901ed3e4e6198d9308da0d6c2bb84990ff2214c3bd82751a9e3fcc6b1808302163e947c6c2f302093b3e61982751d9e353a0d1cc33005a09d46a78237050635d47f98d63034634ac1ce807504ba0bcc66981d31b2611b4619835b0aee406424c4ecf801601c47c68fac86b730cc6c982751a9e08dc1418d751fe6358c1ad839d00ea3b2c12e8d0d05e6401c0168cd30ff2214c3bd8ecf03823f62767cc3304ea353c1418d75112b0e740dc435b9866364c23682751a9e34ac44a807119a60d6c6d081cf0afe12643fc8853022a1dec7bc800301050d6e6198d2b039234ac0d18d0d18660a0c6ba889503da3e4c6d3801704ea353c7f98d631766406c2b18ecf06b60d941758ff1203b08dc1cf867904bd406e61982831aea34ac0d18d0d03da09d46a7889500e2334c6c98d85098200bc4e2901b0b0e36a244acd2b186609d46a782831aea3e646d48895202f1c746d048959866072444a4f5b846e098c130839105d5225661982831aea068c68681ed1b2611b413a8d4f1f3236a47b987ff108a1e6c2c38237176622544e284c10ac6012c80b826104ba191c1c08491034a053c01381910c3e3d6a80bcd93186609d46a78ff31ac60bcc17a8cd31b4a14244e741a39866364c13a8d4f005a071480b807119a6068c80d8da8834730cc13a8d4f00e2334c00581c508da3dcc2c387fb0346215408687ef1f1a320a80dcc3304ea353c11b82831aea3fcc6b1839f0cf2097c80390198ff2214c3bd8fd8a02f30cc0e281511b2609d46a782831aea3e646d490158b0e3de27ccc2371f31205e42d88169f0711ac7c150138d92368a800c46d2001404633c839f1d813ffe7ff8da09e770bcc79d500f80f23a8a806c551201711ac23e42b38d060aca804c39d07c540161d3900484cb01d411b83a704c9401e17982f519a63f4c6d24f8d82163fcc6b18c33002a3e340cf50058e4a1c6436d8da69f2f19947cb4ff7846e3fda801c71d1b5140062bf84989fff1c9c6ba4ffd8ac607b42e94ff980ae3fe411b8d4e9ff708dc1cf8e8c9ff3015c02a8d4f1a563fde1ce8e8c9feb01cc7524ff3850230ca7f8c71b1b513e7636d866b1f393e6633c8f989fdf1c7c6d44fed890217427f5c151038e06927f2c1e91fc9156e2ad85f680ef11c403b859509493fa630b856e8f1b214c3c648439096210a7dac1e71f693f9e0f58fe5807a02627f1c60f1fc31d7c7efc62b0c813f7643287d307e91dfe3cd88450efd3f260e68fc89fb7110c79b416f82a2071c2a5803702dd3f6608a80829faf14247e18fd2834700b40a881a301053f561c081a09fa7142424b41a38ef6214c3cb81a29eff161c1c28f7e9fa33a4c7e54847908e1ab27e7c2371d1915d601e80928ae315c42f285749f9b070c6864fcb806a05442a5820702d93f2602f846d0afe12647bc87fd000e212c3c880f28baf34346418bb3040e261c109861b0c2a175a247c46f091d3f1e032813b026a320c66980a10a120b7c7e2c4971f8703dc7e0cf690ff93efe30d82129f7b1d8404e4fbb806e152c0a8847d034a1fb47dcc8530f2d3ede1b283e49f6b164c1d081b89f670db42b287049f630db41f24faf86ca0d6c2054fad99a604346414fab9d2611f27d4c34906ca0d9c6868da70aa205440b74fa78caa195c0134fa5822a334a7d1c62d0ea90ace17682b3015e0a4a7d0c6df08153e7e11b82629e2f3c5c0414f9d8ad20db43824f919f220f8a7cdc44908153e661cf82629d9707847654f978db61ce437f4f179e2e1fba2cfc02f0b3d0b063a38da4834f11b438c85770931067e0cf810b00a20b04619806d00d201ac6c98d2b1a9e11b41398d750fea026c25c8da1039a15fc24c8f790ffe05444228d0d0f36069c1c08f7b07c13e560f7809a833f067c61982c1822a334c03882751a9d0ac616082b108151ece74787fa833f36140858051176601b403580671b26353c6698233033e00dc01a8d0d190604646b182731aea07a404d84bd1f26369c38d8da91b5611741f283e306ca0d6c1c0839b08160ac419a86c305ae369412a85090f66)) (q (ReplayFast.packedGroup 6 0xfd43e988650f8a1c8c1a940a780c2000c03f81531b42027c03687af00fe04d41ad8092813f0184001807f058212b46c2846b02a636840368233176a2ec40f480911a1a05442a5819f006e1fb43f98853108a1db43cb8795001205b404f820b0412029c0808cd285fb01b475240a780c23db405380a5034215ec2bc8387071217841fa82fd10610d6e03f804100760d6c6c28fd119050d6e03f802900823e0c6c242c180c2000c0a98da100fe01b425186772005054e03f8061000601b4259815300fe3f947e6415380fe018400184b302a6334c3d781351f29054e03f80610006054c6d4838b04661ebc03f81ef000612cc0368f951fca026409d8d0d0052010464181511b0a11ac0d08f6b0ee21e62131cd750ff234ac6a78d7500c2000c03f81531fdd05860b08ffe833f00dc7c141619a5601fc001806d096605840f7819f1a9e09c46b18f951fce04ec68681c30bad067e259806d1d75058603f800302a636a438f8d7482a712cc238858f0761000e0cf8003038201fc1b88d7502a6368438e8da91b5609541d08e951a9d054e1b88d75033e364c03f835b1ac63ed46d482631b56353c1d283711aea000c0e0819f06b6358c7da8da90e36369c03f8dab08ba0f941b383e307260e641318d4f0466054c6868e8d1b0a01a46c9846d01260b0401d86c319a6320c6d28fd301421fec42a816086b711646d4858d04c7067c1b88d7502a6343403f871b1b4e3df46c280371b5601a400181c11b2611b45d9823706b60e743fd83e307c20974131885508ae116c1ae86530caa191c32887ef081611f423d828f0372151426986ff09a21cec2c5445986e235d403f82550b190dc61e9800285db1c9c7598da0833f000c695819f1f990b0603f80671766102c1768ef885631ecc24b419f8006070422c8d63034e067c6d041a78e4e3dec6ba82b11b55067e22c8d6300fe00f400181c11b26069c6a782731aea0dc46d48dab033e042c7e382c0833f364c03f809300ce1b0c3648cd31b4a067c284893e834f11646b1807f007a000c0e08d93046e01ac0d387fd0126212c085813b026a1e446418cd3014203cc07a82d70a123c7c6d2445988b216361388d4e88b301fc01e8d2b000607046c9827f1aea09541ad8da90ffe1c6c38e8587108a369c6d0879b0f560db40a783e1070206a20d3cd93034e0d6c6ba4161806e1fbc3b7847d02c2002217ec83f0fb10be603582371e3e19d417c82fd0fe90e8e22d8fb686b701fc12a8da9000607046c9846d09323dcc2bb88951a55000e6c9807f06b6000c6d087270e3a1c8c6ba8da91b4e36ac0f482551f3a353c25e8271013611646b1425580d63e62001c35b00fe07ac01e8d930006353c11982731aea0dc46d48dab04e2358c22e83e307021164049806719a6163440088350f62095416f83a28b1b3f4c160445980fe0e960858fc707471b0c6d243718e3636ac6d3827106da358c158c45d07c9054e03f81eb007a01a40a987ab1b4e1c6c6d483a10b263b2a001c07f06b607ac01e8d9300d6163469580031aea3e647f38da909721c6c6c28da70aca0db41f081950702053c7c040038b1a34ac03f806b046e0d6c0f58d9308da1c9438f8da71b5236ac7be85650cf236140d387fb10aa1fbc7cb8da304fe358c22c826300060e941d182b108f5069e38f8da90cf21c946d386db0aca36ac03f806b046e07ac2368bb30932069c2bb83a5074617443a3875b1b4a39a47e9837119a6102c17b82608b1b16346ba8eb38e3e36a433c8593200930ce26684fa8feb098c1c2c39108150d6e6c9807f1a1a0d6c6198d4f070a1c746d48dab1d663a540f187f51a553ace2368381074234ac2bf8feb1eee126274ac2711ac61eb622e83e28737081c060438586b636846198d4f1a1a364c23687ad1a560e146d3871b1b5236ac1cd87af84e2358a1cdcda700fe07bc686845d07c60f941ca837d0736361425c809b0276175a1cdc0370aa23eac7d4438580fe07bc1388d63070a0e0412983e3065226421c2c07f1efa36140a881ef04663e046d48995072a0e6c74a8255070a1eba74bc13502013a5603f81ef05ae3a546d282df19a6019c09a877e9d2b01fc7be8d8502a200dc0f7846d0d7e368c158847b0fda214c3cb81a0856301fc5d984d309c20ac464147ad80fe36840f78d0d08da01a47468d85006e1eb46d3871b0aa236a423e83a10b261fcc1f081bb108a0d240a78e968f5b343403f8da11d1a361401b846d0f5a12643fd885500fe3a346c2846d03de09c46b18e9507320e4c7678daa9d2b01fc0f78f908f5b01fc6d08e8d1b0a00dc03481ef08da15dc3d683810e160f841f181bb1b520d240a786db1f1e17442a28e948f5b15dc03f8da11d1a361401b806903de08cc2368bb31d660e641c98dab04e2358c22e83e506ce102c76788550f5a3ae412a4ecf80fe2ecc3f7847b09a60ac464184e120253ae616b807f0d86369416f8cd3026a3be2759c07f00d20f8c0dd8271001e358c19980929d1b010425c8f7098670d6c03f806b1f3236a480b807f06b601ac7cc8da91a1a364c2c68d2b02a240522c6c07f00d63e640f78237073a097413186750372163476e47f98e4e36821adcd7506b609cc6a7435b80fe0d6c69580691aea0e9c7f7477f8126003408142b182760ac40de43a7846e0e9c75c435b9aea34346c9807f02a2) (ReplayFast.packedGroup 6 0x320c48480a1006a137454085051aea25b2484c81315ce016c63f8d091b0602840a8803108da141407a878f12123b826d0c05b18fe360c0508d978a0a364e24b8d859f8203d2573cc731a4e2b9c050803509ba25b606087870fe23bf23f7c34f100a000c3f78c65199e331c66a896d19a2018c2bf87b3806a21243d984989aff15b42f884f69a1f17b431e4d0380d61fe266ccc731a52349c5d8c50500be0ac601a82b110911fbe6418003069e20144098d0300b62ec401e8cd90a0a358c3f74cd99b06320466c883d006a21243f885d70a412ec60018805069e320c4098d0300b635fc6ca8d87190a343c2368505006a2124050815112122ec26bfcd631b063204685803510923a4c3e24d638a0a15fc58b45818afe16046ce4d0398e634b46948d270c62141426e80351092146c4ffc5d70fe11fbe6c382c1990a358c01a82c110910d3e02087ef18ca340c0f581ef1efa33146668cdb06f6081c1a789ff091a084c30f83709a0720143f7800319aa331c02081c112da3344031857f09321ffc4148631106716e43918545106525b61d8871d19b91fbe0208003190625b40f581ef1efa353c3f74ae79a0631ca3f7c37b190235cc6858d9b107a1fbc1a782130c3e2b9a418c8311aed2c56639857f190925b6641800312da07a458a881d150214144f28d759902081c6854b158006010458a8d4f8a0a2a0258acc8119b2353c41e82130c3e2c52681c2071a05358e64280a101e9353e6408cd91a16081c507496d8006204c6418d4f00d625b40a487f919a62a024b6c00312da14146954d4f900a000c6418d2b0a0a2c5c3f5857f1a4a09cc6904d2b9b2a34363938d7299b318c46ca47eb8fd635da669c5070a0a3662641c06d1d7d2ed6393871d1afd2ece26680b290572ebc2fb400986fe0022402c805001e01a441581b6976312943f64845908a35ca494c2c101e921966a682711ac120ae4328003100a00ec01e81e5011620aa432c0691d7d216e425848a900b01a475f88050006025c04c8f710216078c6bb8ccd1ae62156318885380be1414427c49710973c5428f484989ba3bf241ec4d309ba137c6c18d97105b199c176480580d23afc7b8882d000620f458b8801059e211413f88051ac9211613f8d60906309fc6b2482d80d23dc441647ef876a0dec6858c810fde366a416cebf000620c43fc882d10122a02418c003108a20c4540484584e6353241fc0c7004d20f6418882c906b1d8c04e4833891e19ac66d48318a0a20be3938cd4905b1c9c6ca482b902625b4416850519aa33144158c64905b36546408d0b105718c4103896f1252207630a82129027046c0928c64901314142818cd8900f184432048058afa35b2400c27304fe351a3fcc2f50feb19d413047ef840e0d3c4ff47eb84e635423eec4970ffa175c3ecc51f0bab18bc2ea47d78cf60d6a3eac11b025a332a3e9c1c71f75041e03781068fa3018c7bc47c983fe39623e2c1d71f951ec620f8f5484c700ec13140a580ce02923d5c1ed0f551ebe2378f848f5311b47b947a784523cc23d1c72b1de11e6e7778eec8f331d7c74d47378e561cda106c1fd041911e6235847888ff11ac23f449988da12623cbc72b1d011cce39587328e6b1cac39a47958fd61e8a2bcc83f0af11e4e41f883c8f2320fc40e478b907e20223c2c7dd0f151e063ee87808ee720d43c947719092201a3b7c84f0f91150e42d854289a3216c268476d90b620122bdc8650af51cee43287d08bc321143d445d79096204a2c9c84b0f4d163e42a8784894b214c252458d906617822c5c82f0bc115ee41585e08af320c42f04543905a17821fac7d707e913463ea83f480131dcc00444a58eda0022250c0650923141424b448d83fe3efa245c05f1fa511f62dd8f64876311c41d8447b846a3d3222cc2371e3d0e9e0328496874b11cc76f439988de3b921c9c46f1d890e2603a8eda82bb08040ae429384720a4a130c23704c1097e11b825e870f11cc268421183fe0842109c1ff042508660ff8218849f08d4127424d846a0932124c2350491092e11a824a84bb08dc12e437188de122a1aec46f09210d6e23884a4868f08ec1a342fb88ea150a123c235048d0bde2108e5685db11bc24642cf80ea0e9a03bc67700ed0ace11c82b28417111c77a416180f23a8203fc46f1d85018602f80651991000e10581611b26000c0328d4f046e017c669807f00c201a45d982cf1aea0e7412e82fb05ee3ad420582d587c2108c1f142cf80c205846c9800300ca0bb46a7420b82c2364c00180651a9e018403f81e305da35d20b0c07f00c201a423881611b4212cc10542c18f1a1fb2131c13b0125082e2c884a082c30184393871d0e4635d46d48da7014f165476b406180fe01840358d2b02c2018c6c9867b0946029c6ba807f1a5605840318d9309661fe2104c06b046e0bcc1304161814e05820d3c2cf07f60b52053c1a700fe029c6d0806100d634ac031816f1b25069e03f80a71b420184035800302df19ec0a9c4b30945029e03f806104aa400a04fc4ad094501866958d4f04c6054c6d081cd1a9e1ebc6958d4f04c60184686809f02a6069c6d040a5826a024a030c061000601fc16084ad1b0a11ac0a98da1076a08cc5da8bb102a2152c0cf80370fda1fcc42988450eda1e5c3ca800902de05b40538cd3014a068420c83870712))) (q (q (ReplayFast.packedGroup 6 0xec423c83a68f5b04ec26984db037a0b0c66b458598ca06a43f68f0307620e9a1c5c71f0b0901861608cc9000e000c318890919a201843938ccd07161eb4663857f039a26822c2c58519b91eb63938ccd0e3a33743d68cde8717070404781e303d2331c662857f09321ff43ff85d706fe20a47f585b907020e2c2a2854b0a9a33746678cdb0cd63b041ae867109a6202428c490980da1c747538cdc907b046c48444798ffa175c3fd8e8f08f2146440ac5450c5e17422a7c83d1aa10b0600380030a9e0b04282805f1092270c6a884b90236125c6a587fb0ffa20547478f6918f203d409d80011dfa134c26d81bd0586354a4e1c05f0006141425087fd1ed2270c001811b000e000c25087fb1d1e141402f87fd1ed2175c25c8ae7100303d4000900b0a8a20042e84b1589b63bf2573c0f905be362c3618d909387000c08d80f905be36bc3618db490930244280c50510910b062a78007000619cc3ec805d13860b0425985010006046c40a8c81138b04ec49f42c19b2a046c036880504c60b024e1c007138612cc0f782731ae5270e00380890122153c0018d950236201449f47eb8fd63bf23eccd4d09663542339c67309661f62339cd95095a361a2a7c54f0ba7174c4e08003000e168c23b84bd00da098c40986730e3a1fbc7538c8c9383000c00385a308ee12f4036867301222122339c5071d4a1c7433b86729093046c49f46738ce636fa2a7c0030a0a21244e0854f1a4215fc494c1cd139d153e494810b0a9e000a4e0c0030a0a001c04889c11a42046c41849c1800e0244494496d8236153a494c00309421ff42eb85050236000c28f85ab12ed212642489290e4e1c746a48d590f5a356a494c00300d2098c409854f8a0a153a484c6310a3d212600181e3023618c42a4883d8e4e35222a4c5050a91174e2d180070ba60d3c25e806d0e3a3a9c6c7434f8b46001c00184ad1a521c7408d8d9d1b3e1d1c669834f012224fa2e9c19b107a12b4393871d0e46174c6b8483d8e4e1c746b98d9d1b3e078c3d6c3a10f5920ce01b811b014213741cd48318afe25da417c44708152056050892903512046333835c900b141c75286731b5d1fbe0d484dd0fd71fc42eb851c8f0b0db42b540c18a3603043c288148fbb19cc75247d98972360a2eacd211aa21c743918d591dae355a2e9cd271b1e3b5c6c645858e8e337a051c5071d4a19cc6aa40078b0a000c051800700d6201466387d719a202640208ccf0076319403187b30352161c3f68cdd1e063e6424b8ccd10121fe42c94585800e01ac3eb80a3000602640148041007600f46a78584856331f41588d708b0b026c0858d83190206a426e80a10fe21e1c6ba80c0835300d44244007800e33240d481cb84e2332a0d4c0071992201466380a3000606a4668809b021604ec63281cb076320243618cde839709cc66683a70ffa175c0e581c3039a331466a85d50a3613747fe8cce839727142bf87d919a906a603683b119ba1c7c66682631fca02646328cc50082333c0e1820709ba261c06289c0800f000c4028c83000e161402d80a30136042c432816b0a0a270c0e181cd03521f746a841a98a0a016c25087fb0ffa3a3c7b480f501f2000416c8d071aca174c7fe85452016357a003c0a30136042c6418805000604ec00385051a52353464082731ae626640e181cd1a16365401e883d0baa14844088e8f0ba63ff42a284791b05001e051809b0276042c64180030fd6016c3f7800718f202846c94007800620140518c830136042c3f5813b0fde270c02d84a10ff61ff43ff8e8f1ed20dfc0e580f501f2000400380a104a606a458a81c318e2174c7fe8545201636820e5c05b01ea02840e58c7c900318bc28f47ef80b6320405089c301ea070c0e6878d1a163654407803d107a175428d47eb8146026c09d810b190620140018d291a4231cc02f84a101421ff47b485d701ee0b7c698851d09be1afc69747db84562a1a2c0c3f70765140666986c31b3d0d3e6ca81cd1339028e051850103de16041a7813b199a164e13f8cca869f14042c080a300760d3c664858d83de09cc66645818a02320c05181ef0006353c2c04583884e392a2c0c11b127604ec422454f8c62152642584a08a03320c051803b0382201400185010a9e331c66a8cd10afe018c24c87ff105218c441985b9199e152438e872719b633748088ccc8a9f140464180a3100a000c2c1813b0a9e09542c08505162e16346b185871b651636696857d1a6516066948d950b022a122a7c0030a9e34ac6b188308a9f349413f8d228a03320c051803b03822014001854f03d214046638cc51992335466880650afe18c424c87fb0ffe3a3c414819f1066333a280cc83014620140018583027621942c28d630a01161669082711a45153e2a7882f1999153e64180a3100a000c2c1813b0a9d160e001811b1275153e42287eb1002358c69245019aa211361388d64869f01ac04b434b868605720b6c76708c905ae4008d4904e23572051c1c1100a000c1a787ef03d607bc4098c8312122dcc5b78c65199e331c6628ccd01463342062c61f0425028e031820702a2137401a87b31092160c2c287ed0fe21fcc78187870b263a4424b80c1018a05b40b585010146105c2a7834b0b1a1f6c226822e9213000c64189091a9e3202484c003100a0d3c3f781eb1026) (ReplayFast.packedGroup 6 0x9cc7c68de682e31fcc748820702e113fe17980fe871702a401d813500ce0e2c0498db9057a3d7407380e309f305fc216861f1c950e2e033813504d63cec6f343658e4e07a470842ff9c7209ac13981d19b72384423387231c8d068e27c85e709fd03d617f86751d6d018617f87f4800f157c2ad400180c201ac00080071d463342003c0f500020184003800303a2068c66a836510120e2c663857f152d0e2e0f1872719990d9668187d48347070403584b903de07940f58ccf199a331c66287d500c605443fc81a31012337424b86790ffe3e7c1bf8fd483a303d4085800100c201ac0018093001e010401d8ccf18ca049c66587f9101206a43f68f03092e018c66382cf0376163466e414f80c6400207ac00100c2000c07a8cd10b0a15f46638063071633542bf81d104aa33743d487ff06fe053c4048928829f2dc403586751a060be47cf83811fd6331401e8365012605240e6820f034a053c0c741d1800203d4668857d198e0e2c66a857f000601842c28ccd03a2164c40489ce8b27333468185928717000c030800101ea33442c2857d198e2dc41c58ccd04aa33742c3871b19b6337c1b382f910122a5a1c5c001000e12e4667800300c203d4668858500d60e2c40487ef18ca09fc1318cca8b1b0e7438f8ccc8afb0004001806101ea33442be8cd5059e337438f858d199915f61678cdd0afa18c4035867d0cea340c7cf8ccb073a09fc666467d9012212c24a4585800e024400080f519a2161466a81ef199a0e2c0018809127d16160008585198e001c04880f519a2018403580030afe25dc40486751a063e7c66583810cf91a0e1ec845e8cfb15fc031827f093233343ff81e906fe3fac6624585800201840f281e3059e3354666872119b90ae615c8683089911e62a1883888b3017c24582dd1f850b0619e8374856319e413040f98ad20dda051c3450a750006001806101f20954051805f0a0a01ac00382c1097207bc23c82b10cea11647cf82d7073a125c08d805f0a0a1fec3fe8e8f1ed2072c07b8d270002213c40a900a8563000c08d8505056235b46df848b05ba1ff47b48895039634ca158c05f0a0a22542e98d231a620b74158849688f303e416081ef000e12e403082550006028c282806b0ff2098c2c28d8f1b7e323424584dd08f116162828493112a174c66c42c18006046c07c80a300be141403082c10b0a359424b87fd1ed219f416b82dd08b236ba33ec1cb1a5a19ce0f188948b0b000c08d885501450b0603080f904aa000c0518505058236cc6da845d0b0a34b42e9c587152d16160f190088583018403580f90ff2000c08d825501461414318871d10b636fa158c7fd10861ab207cc2b1000e018403580a3058212e4001811b00be141424b87fd0bae03e42c2827f0a3a35c46c084db1af21aec2e940f98a0a017c24b87fd1ed2046c07c45d38a0a017c24b87fd1086161413f8d7b05ba1ab22c2cd5d0e3e35b2158c00700c201ac05182c10972000c08d805f0a0a01ac24b87fd1ed20ac407cc67904c20b5c07c42b18236017c28289c5092e1fec74782b10e3e363c0d48c8c8583000c08d8505058219cc2e942c1861619cc6bb85850e3e122c6d987fd0cf20b3c7b482c08ce72ed433c82cf04c20b5c3938fc91a49174e02f80030a0a124c11b84bd1aee359438f87251b6636c46da84970cf21ebc3a387fd0cfa36bc42185d28bab3c5424b45d385ba1aaa2c2cd650ff236ba160c2611a5a0b5c0e542918ad20d72051c06100d6001c00180a3023a0b04339847705222ebc25e858503de09546ce871b1b36367c2e982611f3e0b5c1ce8d290baa0be41b3c36708b60f922eac00319a636640e58773108d174e05182c1000e19cc14880610006161412a8d9d0e36366c23b84bd03de194c32386751f66334c685858d1a52070c4ce458d83de22522c2c30b1089153e343844d81560a4a148c003023a0c2c030806b000e12cc33d880504fe35dc7fb82551a5a3f3c1308db3072e0b5c38d81cb1b6236d43c6880f0a3a134c26d8dad0d76199439c830705220a2435342c180c203d4686871d04aa36720e5c05b01f1028e001811b000e028c339806100d6000c0e582c11ac21fe41318cd30fde3202160c06b096620146b282630fde32120e5c00700c201ac001809101ea35843fc8cd3127d028e030806b0ba6028a07ac06100d63a8a051cea31ac101860518cc900c2072a051c0a300061614003811b0582017c28284970ff61ff47478f690bae147c31786311aa212e46a585d10a8a402c00080f48583028c00184a10ffa3da408d805f0a0a0b0400380a3000612843fe85d71ed21fec74780610236017c2828585089a359425c88011abd1136051896d00050e9e4ff81a8869f0b6408e805d0142137407b878d101e1472051c061000e000c08d834f1a8e35343ec8631096601b4051851f101e1e342a7871d0baa35646ad805b0e8e03e416e8d54869f0184003834f10ca12cc226434f80c2001c2d183a7069e12f403682710e3a3a9c6b643a7874e0184432806104e21c743918d6d1dae35aa2c2c003000e21242c280071a9a1f6425689c11a951616003800310920e9c0f78061089a0e9c0f1806113820d3c1388d5e874f01840b542c185b203e2030c2c11992001c001806119aa12cc25c8cd1199e16342c287ad074d0ec630f8582874f)) (q (ReplayFast.packedGroup 6 0xd6415782eb08160e5c12e40f58012317460b80f51c4a09d4141828104fa379c7088dfb1b7201e433d8f5b03a30aec1b18246826f01cc0048c5d04ea0a046f38dfb05e6041e33d826081eb002462e8c1700b633ec13a8283050209f46f38e111bf636e403882f304ba09841c883970c8e09341258363055e102a02dc02b021a016a061c0590056140c0908033092d03060048c5d018209f46dc405b80a6016a060c00918ba030c70880c104ea379a061c00905063172060c00918ba305c06082811bf5030606082bd04963d74323864906b23d6c175801504be0a4c1cb840a80b7122c019cf130105002660b80091bf6157c7088033007609e41388db91bce030417c805a81830d8c0e8405b8182016c00484bb0da5016e019803b0182157c70881ef001237ec02d8098806700246fd803300b701ac083403380b638bc060855f1c2207bc25d809b026e33ec08580f51a8a32fc0048dfb1fca026468f803f038600cc6dc405b8012143c060855f1c2207bc02d804109723c7202dc0091bf632fc09380f51a8a3884235803509ba15f41b28cfb0142016c061806d00d638946f38505069d030e07a8d45197e03042af8e1103de00246fd8fe50132347c01f81511b7208c414c84a50f06030a1b2c0c10abe38440f780f51a8a00240338fe50132347c01f81c306ca36e22bec0c1001237ec2598e2504e21fac6f385030a0a01ac722806119f503d665f855f1c2203040048dfb00d23a34710857d096612ec7128e2f024e13740d487f10bae09c428e8de70a0614141ce8e4501ea33ea2bec0c1001237ec7b8803f04f236e22afc00904fe37ea250c8190b1511f6336824c88db178c2cd437f885639d21b8c1871ca103ce0d6815c8067028414c803300b6081c05f87830f121e342f080f3062608ba1b2c50f1c4208f46fd8cbf034e068c14c84dd135107461628246834b144448e410784e2379a060ce39001237ec13f827903a100de337824c806310041684009806e379c6818e4500d6041c67d80091c4a017c24585090ff61ff47478f690bae030465f80a1006238bc08980f705ae098432381a90a3a38842698041034a0bb2018c0c1197e041c67d8141006238e425d810f127500c601b8de700d605040e58e2106ca347c0608cbf0062041c67d8d031c8a0024712848b0ff63a3c7c141cb808212dc04b40c1820e33ec01b8de71a0639140048e2509161fec747806b06ca347c01d813b012e030425d84b71c72067c71040c1827600dc6f3806b0076025c0838cfb1a0639140048e2509161ff42eb85091c5e03040d2c4b9107a38e20a9c66f0495030600480371bce01ac131813b0076025c0a980c11a8a079425e40c1820e33ec01b8de71a0639140048e2509161ffc1bf83651a3e05440604153827600dc6f3806b0076025c1318009097a07bc1e18e108183070402f81a0801300dc6f38d031c8a01ac1b28d1f020e33ec33d8fcf04c20b5c0048cbf007604ec04b84ad096612c47108e391c5e067c28387ed0f1a1c9c708839d1a8a046c0e54009806e379c7e7838100d60d9468f810719f6028401880c1028212c43eb8097013615dc020803f038206cc7108db91a8a11ac118805b02a200240d240c19c5e00dc6f3867b00d6030431881531c7103061b28d1f040e041c67d8e2f022600dc6f38d031c8a141c01880a1016a01ac06084d309ba388402084ad06e21f5c246847d141d0e2e15e824a85ff15fc3e84037806e0bfa0e4c151014200c40e4438380d2078c04941c988da07240a74037820e33ec1b28d1f070612e425984bb1c423894717803709421fec7478efd0352134c65f813b0abe06f40f7838a8abf0af42be438386ca347c1c1813b04e638440f7855f038635142c28f708abf347c65f8207130e09ac1088db9086210b42adc03f048d0e0e1288f951c22026c0f28d45075e0e0c53143658ab63894036803d06ca38e40f584b30131156e0838cfb00be156c0858141027638bc65f85050b1a379c681855f091639122c6c55b028238bc0838cfb0a0a04ec65f810b00be12842afc0a11b09156e1b28e3903d600f42af8de70ab6026a2afc06b0125156e1b28e390972388425d8e2f020e33ec02f8505092e1fec74781a9197e00f41398e1104d636e415e8369048d146e3618e4886cb00f41b28d4500d2077c049810719f600f41b28d4503be146c712810b028238bc31885050a92379c681885b1c89146e03485a30126042c0a0813b1c5e32fc31880991c5e041c67d84ad1c4206a426e82ff0fe2379c2eb8d030a36141c722436586ca38bc3668e4886cb041c67d811b00b6168c1b2813b197e02842ad8d971c49156e03682ff1bce19ec1958260871709cc7084365820e33ec08d81cd06ca245a083c067026a156c7108041012e024c25c8e39020e0d9468f410780ce04d42ad8e21071632fc0208097095a389425b8e2f097238e40838d450b3a15fc0af81250c62081c4be881d1259041e03381350ab63884020809303c638441398de705e6041a2adc13500ce156c708855f012607a40f781e31a3e38e46a2858d0fe63a443e2838b197d16362ad8e1100ce04d42af809303d2347c0f7819f1c71157e2af8de70b0b00fc2bec26b1b71157e2ad8e11026a019c10482f30cf609747128381073a35143bf806308d607a40f78d1f1c7215fc3e9455b826a) (ReplayFast.packedGroup 6 0xf24376815f02e629fc01380851a6235d45b7cb6f0fc2114c1f683eb1b070aa41aa8d778ede1ee25b7c7b70f8e2dba6bac68b1aab1d643a14d3188220c2c1878a4101fa052c2878a810c4a132431988390f8e1db41ab829b09c534a665c8a871a5e08944f2884303820e6451784110fde217c43187bb0fd234a45298e5f02fe10b430f821114fe02d4346831908220ab4154823d07da114c1da83c106ea0cf45314d29873228bc2088d2f0fde218c3f4885d0ede34a41cc8319145d34be65c8a87044a279442181c1073228bc541861b0302085472f8213086a02d406c8a8914fe17fc3cb868d10be1eec18c84111c9a398a694c411078e08fc377845307d60d4a693c45307d60d52669c4c909c532e61cc8a2f0822353430a89e50c2229fc05e85f90c262a243d188610eee083434683cf0632218c3f4885f0f760e6451784110fb6114c4f283ed040e0aa25dac5370b4e16225b7c2a907e20d52421c44b108626641158a870feb18546a647db8822217442f88630ede1eec3f4845307da0fac15480b50b0a2074216815f14a61bac1aa43999a62112c1cc8843108a26645b787da873334c40e08d29073224ec72d822d13ca2a1c21887a11d62185453f8a831c96397c301815f03da334c54486ef081e0ed46aa8d2e873334a469887f5150e08944f284310f423ac435580d7130e29fc54185f904222a2437485b102be05fc0f68399082a1ccc3818e1f10ba218465c84dd1a4d1fd66948d3116de27945da8a891aea0bdc42e87750fe935d63748a830c1e35323fac33116de27941da87f514a60f5c5318b730b46170c394870b15091fd654482f710c21ddc306853508262dcc2e481ef150605340b487f490a30d54394877910a135c640c85549ac7095c79f4d29976a34a45444bb59a6210cc5da8a87044a08b44f28987127534a60e08d31082a34a449d8e5b045a279454384310f423ac430a8a7f1506397c72586090dd20f243cb815f1aab218c4e187e907d60c7c2294d299a6222f445d83311a5227941128a870a6a35343078a830dd21f4c42e877516e61d7c2d185c3150a35543948451078237fc53186d91ab31c3c38a86938d361a4c3314d558e121c2c7b08a629a9f022c0a64d4d8a6a3f82694c4150e5a22f445d84311d622dbc35580d715062a1c2fc82110dd216c40af817f0e66294c573870307920534705850f1a51352e1e38f088d0710fc3414d458dd6333a699cdff203a3742698c84f14e134be20d86ef0e6534b61978767013934ae221845e9a53168c42e88611a4f20643c985550bba18ca573c43101ae08440b9817d0d56179c04280271c822b9c09a80b29a43034c6904d25879e114a690c0c9004d347e2f684fa9a1f15ec40c8d0d89aa154a685c667091d15e62bc88609a1339bc3994cfb8ef2207a673c33919bb1bbc4e147738c0a1ca43b9873299b3114c730873499af184c669c62b0eb618fa668c4331769333e19c89c2871f09441c749c38836270a5dac6131769331e33582ec998b19d412f4cbf8d6e11241818071060d32363ad874296df10c45b74c858eb6190a639c53d02b931c612b80fd0601319640f877906ad31763ca881e976b1d94425492d8eca24b25b9c535193d2dbe30a86aa95cf035c10882d1059605f44e249cf85962716334824c93870d543b7885d0e652706212832f08c926a622184250eba1194741862105861d0a4c3c0d71d0525f6129838e92ef035c108496d82be392a496c5350c8524a604281088a1b132428649099a1e13ea44ac18706f1219603880268fe710943f9485b80ce042242ac10519d1213e212832f1fb5212e34f8742909321843c98632908f18143cb48459332089c49d484393ca29c410e8998907b3d441524815884a0cb43f948098672106c375879702c639fc1aa480588020b32400c0b5034d1fd605a820c8fe7110c3b184648fdf18143ecc6e90e651f4e37482f68fa3063472547c58886118a3d6c327088211923c6c6150b051e2619c8fdc8b7718a42dd4783882e180c05e877d82d208322ddc5bb0c7d1dce3ba885c8e431e2c43046df8cda0922356c85f0ee2138a355c0d7042d1a1e2b5804b105919f621f83d51c9d178602482468b271a34660458f8c2a3a1a2c6c249048e191c00582608b0b185410b457d887e0f64231455f9e26126228dc1df19cd129601f824a88d701bc72942bb8576102a1c8c5370aa50d96315875280c301c40304363808a092a0e8c66f03a10d6636f8346869f19bc026835c85f302b41d240bf895e128a004c0bf1bf600241408c5c85d70a4c20542bb8d0e0a4a05fc51b017d0abe32c86490e0908c61b5824c83a30134247413786d2093207ac4cb0d11030619e83ac817f391405f8029001600340048c5d04ea0a0c140827d1bce38446fd8db9009a01240228e211a3e32fc0608e2500b203d46a2839d04ba0b5c1798cfb014204347eb40f5801231740e280c300b638bc67d82f30272040a060c00918ba09f46dc82811bf60a0c70882751bce305c09b8ff70cf633ec6a28f5b00a604340e282bb06c6020c124877d0cda3a3c8068e46817f39140608cbf0012317407a8081038200ac60b827505060a0413e8de71c2237ec6dc81d1002e01e403a80711c4a351467d81c50142122c68f87fb06d2163c123818f052a081405f41d183a23d6c323824d0496)))) (q (q (q (ReplayFast.packedGroup 6 0x3b0e1ce8f669d8309e45a94eb584ee2d12759ceb305ba0b645e84eb38bea17bc2f485f316ea0b6c5c148ad87fa102416885f5040217a410188ad17c22d647598ba91d6a13f42378027046e3ae61358bc29d6b2ea414f820104063a8426f84e117ba2f642378027046e193c5e182ed096e09a459c4eb387fa10241688e9b8402080c75948ad9d360ff420482d10402080c456829b053a3acc5a948ad87fa102416888ac9d67092c11a864d004d3a86100820311be238401348ad8402080c4568ea09d4f09e41388ba49d4322ac0134e9b87fa10241688e9b0402080c5e78ea1004e08d47534ea187fa10241688e9b179e3a84753c26717713a86326824a9d3708041018237004e193474d827904962ee274dc5e90bea11bc27e82790c9a11bc74d829d11c213841258bac9d37092c5a940ed8c3210bc0764e4f845a393a74ac36b04913a4e34886990cc53a4623a84710b313a3633386650ad51a1634285f69d033a0c0218dac922b089411589149cf70dcc6df4e69851e0c1a72fc46f08e613d272dc5fd19a5396634b868f0cc5395e37986f90cc50f9e32986470e090ab62f885ed0b350a9e15683e7054d394e2df8e1e9ca324e4727c22313c5393621a87409c4b14dc2d485548d5b18243568d2e9973188465c4dad8c4236b26a9c411061e389261bcc3704ea354a724c85d1c8f1dbc5174e458a5a068a6aac621086a35526dfc66d049d0c263108dbe860b0c2420083049c7306042464999885a26623d1c5fd10921e8a717c30d1c4b0a1c1544e218ebe37fe35b8dfe9b271c5c6c94e1f830215b2708c1b103ed37fe22487549bf71adc3848edc9bcf185472e4dbf82fe36b26dcc0d91d0536ce309862b1ead36b621a8e4a9b57184c6a64da98632114a6d3c0d90425369631485c30c79368e22187631b311b8630986e09aef35dc1514da18cf2097a6cec5ff0f2d05b6214844302d91ec614383110f61366e21487429b33108c1ed84629b2f01c412e4d958dd61ca26b8cd7110b9364e0d983ac9b1b18ac31f4a818ede0d4a53fc44314c71d742314a418c5a3baa517c417047e0f2c1ab432788820c9c22f499982fe084241ac66904951e5620e87830dde1e544318d2e8dc31da43a142fb82ae1b8417d47db8c2a109c7768fdb0d8a3f823d6c7631fbd16ee3348248873316ec1cc83d313310e662dd83b5073228bc3d68a890fb629c45318a87106a0c2c19983291276290414387b11b19298e0e085bb073228bc3d68a890fb629c4531830b06660ca449d8a4104460a1c4f287b114fe187c1e58e5e94c70ed47de45bb8fb629c43b08399145e1f6c53887ad151216ec4cc8a81150e364c04e8333065224ec520822313ca109c2be8a6304a6375c12e806b00e2315408a8cec9b2717fc20f83db07b2294c5318339047e1bac3cb8d919cfe0d4a540c999145e107c54083db07b2294c5318339047e1bac1a9876f10ba34bc6c6c85114fd2a063b5883506660ca4520893b150204140788cec8b771f6c53881c10b763634543883506660ca449d809b14820204540810501e2309a6c6c7db14e2087c11489e5127634ce2138c6386663f6a541cd2f1cf60832428c5290c223f822ddc399145e1eb4544841f0fb629c42dd8a6307aa36346c98a530ede1bac42e87ef0e6634bc17b8a830bf217fc53f89e5150e14a474484270ed6190c06f8f5d1e6a392c3d58dc28b771f6c53885bb073228bc3d68a89083e36544288a5308461d844218a4104a6318c18683331a65318e0e0893b01360204623901d18c521466c886eb067221426cac7090e162a1431684430ec21d4a6c9c41f07aa36345298d910dd60d5a2ddc5b70b5e16d45438a8515061dac30785ba9b23057c0b1816713ca2a0c2138f2e8bbf138c2ef86329b1f0fc41a94d8d87aa08fc5294d8b86720ef41a94d878f7a1ddc10647ad873228bc3d6841d13ca105c52986210fb629c42148e4b0ece1d041b687c48f5b1f6c538875d0f5935d62fd85b10c6534c633686690e891eb63d687db14e210a445ec69d08d1211606c8e888f5b1f6c53f87ad150e29c445d88bd0f35210e220832908c91eb63ed8a7108521d7422184650616118c3d68a83073228bc4228d3107b6294c376823f10861f2c3e687bb0eee0ab43c1868b13ca18843a14d318fb629c4214875d088611944cc8229066624ea3d6c7db14e210a41cc8a2f0c321eb44f282150fa2392c4cc8a530eba1d0c3a086650aca092411f85b71b691eb630c8399145e21143ed8a710852088c10f893b13321eb452082870eba1d0c3a0868b0dce110c23284630616210c6bb82a88f5b10a43ae87ac908b02d405e8e8313c9210e1da857d07b6298c5298339047e0d4a3edc3991086211449d8e5b038208b44f28a870c2a397c1e487da9a5f1a343048736997310d43a14c8d8c121e8a3edca2f12760c74697861508221f6c65c8c8d14fe14a47f04cb99a5e02d414f8e83103a2a240af818106ae2a0c3b7885d0fdd1f6e65c80b51d061f6a697c6eb0dda2a245418d29886a085265cc61516de057c72584350fb72a243ed8efe991b185465c8a89086a392c10a815f150632343768b6e991b1a2c6464b6f88222dba65cc6090f2e1a343ed4843873228bc20888bd1176210c0e08cb9150e08944f28d2f0bf616c46948a890c4210d47418e5f1c9602d406c80c701a2) (ReplayFast.packedGroup 6 0x50c22c807504e22cda22cc5a3092617bc2f98b330b3215fc4a14129806604a45ac811f021e2ce40338b76825304a40918119165a019c5a742999ca225aa093c667008212dc77840338066049c22c8299007a00fc019827916a62e241fe840908b200fc16580330246081c1cc808d022200cc00283fd03fe100c49186c706321194493429988b200cc1008203004e1934472809310da0c7c14c88b891cb044428ec53307310a6676783fd080639e4341824d1f3e3a9a093c235046e3a9a088c12702222dec002412791ce2f64088867504c20b5c0198299024e1aa422c82371d76094428e8bf9139a017c05085051f891476101820117b208dc28e8027006604440308299024e17d42f484591d7613dc26e814910f91476473803317b2116411b8ebb0222018414c8127007e239426e81a90fe2175c28e827916e214145d748e780662f6422c82371d76044403082990402080c2388027007e00f447281a90fe21e1c13c8b7110662e22472c03f16b90a660198bd9022201845a7811d08b208dc10082031d8200fc013847116be14140a4887e822311645ec8237006608041018299022211c4013803f04f2000a088c299180e11645ec823716c200cc10081ff04062ffc0888b7f02020e6404680911d9e009c7cf889b040207fc1038b91031e19f476f429988b22f6411b8ebb0402080c14c803f004e11c447288e709ba2cf446248e788e2239c46248e58bea17a427b88c0853300cc22c8bd9053217d42f482371d7613dc002840907fa0b2c472898b0cf63b045ae894d011a128a4c5c5f50bd213dc4c58abd16ba13747604b5d84f22eb24c5cb3d11ce137474848e797f2140c5fe48e58402080c0138ea10c9a196c35388e50dae14443b288e685330a541d382991cf50e9e01f8e9a853308dc2f785f3074e3b5c33d8ec1053209fc5d58ff71f323a9425184b30b350e9e75d8b5d1d82049c14c84dd17760e9c4c54e7b96c20a640014b5d9cf62d7276fc8b9043a222a76bc5f50bde17a42f98b5f053220aa75dc201040611bc02080269d232ae4046894c9cf70a645d64bd997b23a9c01948f18a0a0b644784bd997b2080c1008ec90bea17a427b8459006639ec1388b569cf7080c1008235007e009c7648ed704e22f1a605c235007e009a5eccbcb04e200ca5bdc6bb18152cf65af850316c927365fe8b7b00c22f1a4c5c5030a39229e7cc8756912308040ff804906d207b40c74483809239ea22cc0330502001422c86c7169911662418b470066224459e8b2d168206a426e81270fe2175c28e8507165e053474241118142044428484588907120c002489380be3f12448c0330402080c764855f84f22cd2241c6bb16990dce02c8498839f0dcc0cb40638cfe3c82019c03300c61c9c5eb406380662d6410081ff0406018c0e7871d17ce120c5ce8891112609540f48bc3171a081c2af802708e2229c2bf8bda912700cc0e783990b4608041018eef08de11c4261489196b2018c01981cf0e3a2f9c24185a3040217bc1018e911ddd157e11a898a8907070410081e307422ce40df802b023e15dc2ca8bdb00b2157c04141cf8066120c5e18f99039d018e019820100c606d41d081ce80c700cc1008203173a018c448846f139a009c11b8bc29123168c10085e90be6080c5ec8785171a15b42a581c7112622440134785840207fc2f485f303221e140c749cd8402080c764898b84d62ea2031c03316b2018c5e1848384d609d45d4803f1671073e38e8be680c7018c5ed867b0b4617bc2f980bf9f32166c752406380522e742d181ff0bde17cc249857f029e018c2cc87fb10063a3c3c080bf1672073c7ba898b0106130c24180b9139902fe020803d17b2067c5c6403396b22f7c76f80bf17b600cc59c8041007e2f645d4827b04d63c4c5eb8bc317ba07bc12a81a91d862f9c3f68b9d1e06018c3d44033805209f4141827500b22ea45eb8bc300923e645c68be71d7607040f38b9d023e00cc3d44ebb80b200a408f8ec3173a1ea40e28032817f3b7c0148bdf16b23aec59c827d017e2ea40248b8c9d773b7c5ef803f09662ea41358ebb178502fe100820304fa0a0c13a8ba917ae2f0c7648ff700ae19ec5ec8b9d038a02fc5ee81a902423c5a770c2410595015e02c805700aa2f6c5e18ff717393b7e10082031dca009c3268bdf1dbe001477a8f13167217a42f98ee1050609f409b8bd7175208c42b94137850609f45eb813717513b865ef8edf000a3c4c59c8ef91dfe2f94141827517ae2f0c7cc8ee09e2712ec1cc4eff8dfe1ce45f44ef98402080c32f8f249deb199c25a8ef189d60bb276fc20104063b7c777c0271dcb08d411b8eb99d722ea2770c71b17cd3b7e5ee8b590bea17a42378bd909ee3b5e26e88c09d9f08041018fa6915b19443534005915a3b5c0028bd900822ce4026839b84fa2ea2002ced716b22f8445684e11d9e0a7c5d48049171a00fc59c80291dfa1fc43fb87870f023b7c08f8083000a0e6a76fc049171a00fc0e98b389db719b474a4ecf8bd217d423b84fd1dae2d645f083fd08120b44767494d824e13744a64ed79dae22b41408b45007e09e45dc4ed7915a0a0476f85f50bd23b5c23b84e109fa22b414083fd08120b4476d8edf965a00fc7604edb853a28c276bc2791d893b3e2708a309d8b3b14026804116693b1659e803f1759)) (q (ReplayFast.packedGroup 6 0x2494140828317c22fbc4488b95001230441188c15201a1fb4781848b05322e02118c66d046100260e78bfb0ff219d417a807504be40745d08381001205440e28f80839f0e6403d8c05096e2d140e78b63071604fc1408be0839f01ec60283990952300425b8b4500b212d460782010bde17a42f9820305a62ee4764804d0cde073c5ca8925050601c403a8bef17022e842cc82310afe072460a856f0a9a24420e7c2d31772013403d8c05073212d4607820103fe1c8c60a8569039d22963918c1490631c9c5f742d380f630141cc84b705a513b67428b808717011c2768f28823b1584382407f8076025a03dc38b00fe01ec5dc88311d7601ac08e483180f62ee411b811d84d62f3a089c201040608dc03c802680ff01ec5dc807f16c6143c2fa840907fa17a427a8831059a2f84089811d1d6920c628785e90bea13d403f8b6303fe080c1c5803b027603921c5c07b10610b4e13e8b44823b10241fe81ff040600ec09d82cd01d5044e2fa81ff0bd2080c07480e3008e13d203dc07f16c6143c2fa820103fe17a4101804502262f3c03d8ec909ea3ca407582bd17c204740978970823b01fc5b18203008a07fc28785e90bea080403d8ec909ea03ac15e8be1046a009c2388c0102262f3c204840317020c04478407b80fe2d8c022894d0cde01ec5d08a1307162f8203dc2d31802044c5e7807f16c61024201819b15aa2e0403d850516262f84180811d114a3c62589c04503fe080c15e813b01c52b5603f8b63008a07fc1018ad517c204c415e80e295ab019c5a2811304de2f3a4a6c07f16c6011428785f503fe17a410184f501d60af45f08a13129a2e82509c113179e01a44b8c26f1689253603f8b63040601140ff850f0bd217d427a80eb057a2f8479482d31802044c5e7819b114a2e04097890b89820e62452c409080603bc28282d900f60c040438ad485a701b45a28113179e01fc5b1850f05a60af41378be0822701fc5b1850f022601ac16982bd17c20a045a242d3808a17d40ff85e9040603ac0a984f48227044c1018201046a01fc5b18045004e11c46008b810a0a2312089c07f16c6080c0228201046a009c2388c0100c2304428188c480ff02d403f8b8102260b4c5e7411382262d14128892490631fec5a242d380e2001414cc2f30531044e03f8b81016a080c0338e97000903de1008203181501fe100820301ee2d145098bcf00fe1414600847100da044c01382351299044e01f894c80ff03dc5a281130a1e17d42f480b509f610241fe81ff0bde17cc452806d00d230045d0890b17f624344a782d300fe12e42cc8831181d24360438398921713744b880871625229607b8b450a1e17d42f480b509f608040ff8203114a2fec26e890b1219229605a840904020ff40ff82031d763b24452890b05a602f44714a1381ee2d1428785f50bd202d427d820103fe080c11b806b1d7600145fd8d0309ba3044283890d921a284c013803d040e2e5207bc11301de143c2fa85e9016a13ec20483fd03fe01f449280f700660b440a3807916c2300207bc0f716ff0a0c5f740f781ee1fee13e8bb881ef02d40508113124a03dc747850f0bea17a427d87fb18222e0c5bf81a917f52e0e28380531802361424547fb8bde17cc33a82f507122d7c80e8ba10b423004004878f8a0a174a07bc0530ff603dc608867505ea0e245af901d174230043d4800881ef1fec3c780530a0e03dc16b8b5f091630025bfc5e90be601fc026866f069e12ac118824d06d215ba24fc5cd0b86127a5bec1ff16f727a453a821d13392d86282894e929b09ac5dc492584ea2f3a473c1251315116600581088533080c363411f84060a6422c811f05e61b1e0388108823f11643648299023e04d43638b4c823f116436586c90532047c2f485ef0c82262c492812511ce2cb2492c20317962d0403380ff064a0e9c491c26b0005047e2f485ef0c82262c095811f16c1239e0338e848d8f09d45ea445991ce0a6649184590d961b1c094839908061024183852f0a660a6460c8b85124a0b745f4492583fe25344924b3d82362cf22a4c5491153141c2828c02914308041018399011a024401381ff110f2dec4508887045622a25bdc8b716cb08744444b5f80f2041a4aac7bb0fc9116622c892312a92d762838b64969f17bc2f980790cf63fdc75284a309563e642cd4b3d83fe253c2838c18966309f45dd494f9256253c05e8970939b2734598810d02262d02598cb2d022e2d824aac6c912a927365978b4f02422dfa4aac4030bde1d522a4c5f50bde17a42f98b7f1706140c5be4459924617bc2048403060e116480e875688b310244918403060e04a42a48451028e11645bb8bdd17c62f0c28382df12a911661378eb316ea2f4422c8bca8a9300cc03684091246100c18381290292262c31785491d6624ca491c6bf0d7a248c0a489cc957b09c45ba454996ee2f745e1854917b5273635d86bd0d7e04a42f785e90c82262e0ff8299124225361128944853307fc14c49238d7e239e019807100ce1144472c27505022f0a228c03308a22cbc0388b3704e22ce222cc50712a911460198451167e2ce403c8b3705b2100c077840906022392228c459168603bc5968b3902520ff40ff84030286248413c8207166a2cc4448845f1676114449c48e581de04a40a1893288b303bc59c81290066) (ReplayFast.packedGroup 6 0x73a050c5ef0bd2050405041e5840613fa0e7c27b0bea17bc10085e90be6080c5db882b16e22eec0ee850910fe08c448e41278072100c1fe8009024d041e681806b046e07fc25d829904c6041c0f2826d0c8a17140e7426d8402080c4368027007a023c088893f03aa15245c8426380d607940a88263131505460358237040207fc1018f2b02a208c6047802683cb12ec2e081cf84f6000207bc039001203dc11b806b1a063aec5f88399039e07945f586cb097a2fb414c850316f22df408d80910b9a262a0f2c5ef0bd211c425984b1022618f45f6803b011a239c5ad41cf88060ff4093c6c908c5041e03583fd064e0234767826081ef002401c823300a1028631e826280a70b0c07140398012102420180a100ce01ac1808039010a014c5eb8b79178a046416c893280a7028401c80850012101c20181e500d60ea4033800b07fa117c09380530252046c08c80f717b9014e49c83bf126d00e6050806d00d6019c201800907fa117c0298b7d020e00e4118850904e62f4201cc03917ad049e5ba826d16ed014e35e80a100ce01ac005805301360524093816f8cd20b241254053880600241fe845f0bde0284036806716fa07fc795806b0bd2021c4c5864100a6041c35d88a881430794201800907fa117c20485ef0bd2101c019803b01423b3c0e7809302de04f41318641024e3e7c13083ad0e8e0c1a131c2631141073e019803b0142080410182d3039e009a169c40300120ff422f8151041221b20a8c1ff02a10796201800907fa117c100820300d200cc01d80a1024e08dc1678ebb004e11c416981e504120e6407b84bc85a711c403482010bde17cc0db80990b2e1704131c1ff1172226c11288d084632f241368bda80a3014413d8273174901465d5826b178900e613f827117890026004803900a20e6411b820103fe080c048808f1d9e009c7cf83d910da054645c8221113503de2778f2880a300e40a88471001207bc02884b10731014607b81c9040217bc2f482030c7a0e640478027119e18c4028420981220e620e4c231176d05be09781350065054601c800903c607bc0f481c10732023c0a8807b014200ca0a8c5f50bde17a42f9816f173220ac5c48151176d05be118826b17362f245c5815182a20bfa01cc00901120e62004c039001205bc0358069173609c45ce416f801200e4019803b1d9e02840938389173209e45ce40a185920e9a004c23300121b245e04009807217d41fe81ff0bde17a4101820904c61b2c36486bf023e19040508333065e210c322816f0012024c07f81c900820b4c27b8b3d16ba24fa104c03900d601a41358b9a82df17bc2f9826b17363e642d0816f0b3502861318201036e2d441358b9b1a062e8c7518b9f0412097416b82f301422db2104cd0317462e7c1cc82f5041209845b682d701430284087850911250bd65cf8ba303fe080c7678259007a023407f8b8716da081c0878509125508ce01f807a83f73cac48b40398072002c01d803303f61b2c2f785e90d9219020fdc399001600f40468111038607ec25984bb171e3a145c8850116d507ee0e681c3172504460ff8645122d00e6088803904c6024c052c333023d01460e480028073243408880a5007201b4035805104660724169850103f62f22169c26b16e908ce2f785f50bd217cc001882b0a022dc2118c26b179907261358bca822301440e480510072024c088812f024e066c10085ef0be6080c11b8f99004e11c42d0800104f217bc0cd85f30b422f745bb8bdb0f1e2f9a0e7c237024d072603581279d4e3ae2028c0390cd2093403d824b06d20b24094803300d6049c48b805103862e32093cf1b0065041e55e8b7680a72f741388bca80a3070c1388b8a807300e409e8141121a00ca01cc1270136024c25d84b100a2019c035878500a600e4334807b04960b24119827116ee2d645ef8bdb03922e3201cc5f30bd215b42f7819b0b32041c0e781fb007209ac5db41fb84d62eba0e7c26b1759041e1358b8880f70afc41a40538be617a42b685ef033616645e68bc9178e2e2c01cc57f0a96071c4e9400983c63b0c1c14005873201ec6028009168a12c460084bb181e080400287ed1e06053c38e8ba1182e1c9c0348bef0742078c0da4005873201ec6028009168a12ec60781cf17f600145dc8039040207fc8058f830a8a2e5401e819103d220c2004c7fb000b073c5fd839900f63014004800b0052011401f8049000a2d145ca81fb180212bc60781d9033e0b4c3fb878104ea020c5e78053020e0bcc5c041fb801201245ca803f168a00a40e78bfb00b20bd4806900b182a1514336838b0ef63c0c0fd87a9182e1b6c382836b16fd07ee59581fb001201245ca81cf17f608c4607802905ea402c2a38efd0c0601145b184d9007e2d141c5877b1e060dcc02c84970c4e150c4118577001608045d08589036e079c38f8bee87170b4c004803f168a01640248b950052020c4928283038207145f78ec317410bd61698009007e2d1402c8049172a00a400582010fda1fdc781878106e615dc04181c1038a06dc5d042d3801200fc5a2800b008a2d8c085810d09d908c60048399007e124c0e785a30985002603d8c05073200245a284bb181e22941cc807b180a00245a284bb181e119c4184009801230042388113124900260e78bfb005e01f41cc84930986))) (q (q (ReplayFast.packedGroup 6 0x37441348d6e8e7730bc1358c3c871b1cec1c6492584f230ea48ecc4704e2314248ac33d07510626215818901ba0842488c03b0125243637f837691e3094c1e18dc486fb1bfc1be48a19142311a473cc2504f6309a472c67900e209823bfc0670efd22a61e289be914f33146d08750831b186c0c648a59b42058412e80750b3922861358c3a9127105439948918e2e1d5a43fc413082227d207ac69101e921961eb803890631ae476e482b8d42069a411c62d0e31200e0cd81f08ff708f41bd47f7847615323f5c2591cf91f5e2f18d1e8fa30a3420547a9850e0a92370c73b0f82094c1df86e08f1f16fc29c8f628f0b080419f8e648ee71ba42da87728f0332343908466871f0c0c39d838e8dc325f41f882e08d6301d413046ab8dfe0de2352c1790312009a2d0c3d1078226e22cfc4810345119e304868d08cd101621d8a4a86bf10ac202835f059515be1e08a6c8ad70d04372456986ee0de4024824a8abf18243068a188a9b0cfc01343ad8c2e12041d6856a88d31c54234454985fa002c0208ea5098913be18184ef060d151e26584cd0525146e2608fed0989142602384c689db392c27682168a0310e453644ff862e0c7455644e78876139a278c0711f3113be0388f9e89db010c07344eb842e392c0218f3889cf10e456644d988923aaa25ac341081512a632586470e31127e3918dc88487090c0d3448b808e0d7217ec4c705fa12f223dc06b04b906360c6821888d31c3c3314467817611762898cd288a317ac3ab43a78d1a0e9a203c5cb1c3d038621880e105a1100e3dd8d5284db10b413643ad8be213d21d3c0bb05510e6e3c587bc87171f043ef4383885a392a1b9c6b10d6a198a1b0c12915cd0c9e2238d9285ff14e472942f58a22396a179c22d12290b4e2148a7e859301a428d42bf883e34ba148c4310d5509b630d87d084c7105473142319c1a1c6c38f871d1c150796213821480af0d8402b40538cd6014a0a9c04d02a5076621486e083ab188472641cf80f21f5a0e2c04d08f505c66c782a282df085c74080e682a310bc0c386fb06f104e63158f5e826f1844294863a8253035c4cc41278ec23baa089c0d91c7104462168214821b0cb423241078ece3a6207bc303060e02a443240c3882a1fba05fc61f042d0296352846880f7112435b875080b7139c27885f680af05541ac405380960a42004c20104060022015c06f021100a61128980801308d40228026800b0014014800911ca014c028803300f20024140800911ca014c028803300e201d45ed8b77005614242828be30d7a2f72029c281073500260048451167201442af402b80a62e745ed805704fa2ea424b866900a2200c019812916b21e04005802b010604dc0e28b8c80a70a0c1408bd680a301140b74029800a0294004805100a619a403d82bf0092011474a8029009a09241a4805b017e2d0c3918b48817f02fc13a8b5717162f4c5e3859f03b2152c0b840bf84ea2f3202dc00500a6014403d800b04c5014e02880a500120284029805b017e2d0a02dc051001202840298299014a2d0c02d8b330bde17cc03c8b3f0b3215fc3658b3f165e2d042628505162d02fe7cc871d1695014e05280510012028402d8053039d016e10085ef0be601d4167839d1fee165c0df4053814a09f45db80090142014405f80f717120764029800b008e1fe45a98b3100b62d3c5d7405b8186016c0018b7102720792029c055014a09f45db80090142014405f80f717120764016846f046e17d410085ef0bd217cc1018113004e20ac03881d5029e200c3c08083021604340298b5281ef199c2378bb70096044c07b8d0b06ba13ac26240f78ad21c8c5df40bf814217bc2f980f700f219ec7fb80be81ef130c1cc4051801203dc083805081ef002411e807b057e011402686cb01ee002c3fc8299024d029600480a501ee0a6408840f781ee2cdc1398b3a82231b2c088807b009a011400582bf047a029400487f9024f049c118815105062fb2118c28317e10546118850702a108c61418b7882a327342fa85e909ee07fc1418b5b028a253a093c9cd00522d047628b2f165a2d1c26e85070fd504460528009022201460288b3a82230294083c283024d02963658009014a041c00482010bde17a4334807b057e0124022800b04921b24320811f07aa0f6c0da8f010221041e2f785e901420a6413687f9020e1174320815104622cc40ea82c9022e0b4a118c1ff16822d1c597864505a50546050829904da1fe4083845d07b23f3c0a88b4c820f0284083823116822d1c597811b05a7141c49f423183aa0b240a881170cf6127c4c5410784622cc40ea8107059109b6050807902a22d0459f8501165d05460ea81510a020b22029c1ff0406014a052c6cb001207fc101826d001601ec19880a501420e6407584f300f21302164c27d000509b6136807b008a0292161c109028909b600480a104c71fe42f78403114d08c65a08b2f168e041e2838b7c8143041c05041d584fa2dc20e7c27d1731054613e8bae81ef0a0c07b412784fa2eaa083c27504fa2e9207bc2751789028659b826b1669014613d8283166900260048398807306cc0fa4009807208cc004805101ee17bc2f480a108e212cc25881130c7a00f4046808f022207740ea8b92814300e4681806b046e03dc1198009020e049c0a880a103ca) (ReplayFast.packedGroup 6 0xedc2294d7188921d4261fc23f00052eee34e87590e792cf642386ef1ae1239e4738bba880f186c203455f8bfe157a204c409000a1a2c1fe82d081ef2cf407b4171882e05c261acc35187d382e44d821f111536664ca821f13c1364e20f87329b0b08ac4444c25984a22da6b1c015001603aa6a8c5b113d503ce0ba80f29897312c1348dc69a5f089444d4d0b8cd60d72279c0150016038a245c4f3091533e63468cb086ef0ffc1fb837699db007400780e682af055c0c84c4184ce09dc6204be9846a2fa2671c6210e8930162e584c497db108c70a418d885a063229dc3410a7509fe13f8c0497d308e41664b0d8bfa17ec57f46f597da0c7c37a41d183a2068a2a0c68b000903ce2a080f292e717f42fd897296132fa449849bd8cca3e24353498b885e262a4ddc5ff0bf62c322d9c5b3137616b458445b38b6616944de4a158c0217f42fd8a14989b18bc3228917043e2482621c5ab0b622a7261fcd651b9209a4626427f850209c413f8c3e8d4b10b43fb837906ee08d43524c3599c6310c1338c3499c709dc1378d5099bb02e44ed4cd38d161b4a624c2ed0022198a623ca37154a1a3454740d581aa009a61ec64f0cba1a9a079c33f01e522b632388ac97c72f8c11285ab13d9286e2ff86010bfa286a37ac93106322fb229dc6f50a7530b61ff853a984f3a343534c25844a226260cc5ff0c0217ec5114c1794e608944f340298052265c10f89e2805308ac014448b8cce122a5f5c3cf17d52fc65978bf0982b16dc4e94c119816303e05d80b713cd274e2d585b113a5302e49e80bd124120be19e882e94ff07cc1b481f6924f301c493826b04fa29fa603c28304e629fa493cc3104ea352248cc91904d609f46214919986a09d46a842f38c5e0bcc4c28927043e2462602cc051b8a0a0c61e4c0584ea09cc6244c038b5616c45844c019c9e24e4112892097ff17fc2fe8a9297df104420a88e892972fbc4a54aa98bfe17f45824953885a07fc2a6ce770a9a102a4a5c94b15520c6c4a9490d846a08ec4864bfd8b6e16c44cf4bfb8b622a825fcc31f062a28fa05fc0d9017d2436330864f12192c5e14386e90d1a2c5a5f8ca3f061a28b25f7cbef14520c5c4984bef861e0c744994bed945a0c6c49c4beb878629825f4cc8d128d2f9e3d88a2c964317fc2fe85fb16412f8e2d58a7897c316c45464bdf8c5e3cb448b822b12712cbe189831914511aae1bc86db165e1aaa356c68d083e1ab25edc65f0caa1c624a5c315061a252a5ecc61b05212f5e32f864d0e090436221842502192f5605e8b1697a7054c2dd8bd19eba068a5e7c3d901392df62f48b7d00092f3630c8ef30e812f2e7ae85e104212f267718bae96872d0c5364bc7884e3ba25cec1810ae52ca65ce8b2915e12e763758b9c85ff186c17f4bc58c36085a3e2c4270f892f0e67c872719d92d0e5a189a2857700741a182ba96ff03740be821087a32dfc1e88ae2978339ac78548e78506239a5ddcccd04fa239a5dccce304d633321a3c34708152ede513822116212ebe37183468efb1064303877c975b097423d807503e12eae0fe89ee9727187c0be8b92975329ec11089ee974b39847844ba38a6e15e25d0c6e70e792e7e13a8dd09707058c5c14b458dbe16ec7ae81c50bc22d125cec6e915dd2e6e36f85bb0e7d2e6616f8dd087a3112c1e84b95881e0d525c9c0df04252e4620a873481c31a84070473788361cda268cdad1d0206521a6c7b709a20d3415240a5886602921e8cb7f07a226d25c7c433081503fe00f801901fd2e2e38585a70e512ca63768b2897131a2c0d34789887a1e225c3c7171f0d11f634f847d0e7d2e1619c835293871bbc302816713852e0e0b38a2097031adc1814a8195020fd25bfc3c9079a26fa5bec68b1b352246223889096f305a4376835496ef1dbc1fa42e98cd20ba25bac34308150ba601f824c85cb0ba41f682e48b3f14942cf4b718c1a05a466e4b6d807a063a026cda1198a1d5a01bc04d006d2dae194844108c12d8e7368352877f0efc56e83c715e50efe1dc83bf15c511f616882cd008a11f25b0c01f002203925aec4410652041a5adc42f16b31d6445e4b5787b60b4a5a9c411055116d62da8d3896a30de40248376969f0c1c18180711e4d2d3600a800b01cd2d2e21786fb0c321d125a2c61709fa17c42b945a18b422d121b1c42d06c52d2659c803f06e90d8e0bf83631331271e4e385b5163122a61948fda8b4316844544b478652117a5a2c5a115e51cc61398c468937126c2624297852e1cc25a1c19d15452d062de8539167f12047544b07960e1e045814b3d847208dc1814b3b9ea21cc259cc375165e092a59bc6171d8d2c9e2118fda939b27340ea48238b6a2c9a32cceeb0ea219643288822966b181437480b5162d0d8e597836306e92cce42c87ee9663215c3f74b2f86ea19b41bc4b17883e0aa47a8873689ff13fc58b8ad0965b057c6d64b2b81761a3415345478a8e102a58bc31706222ada589c06f03691fee3fd82a295cf0a1c15147fb82be1fea56ac4430ec23662566c41f057e3d441d34abd8cca1b3a53fcc3f04f630b207ac6af01e9284e211876108c527d63dd82a2939b0db46d6498b8c4236b41b687448e771cec13a827d1a8d25f615e837492e306bc6b1494f856e0dda4a6c3cf07a626fa402c7670d3e2014230492b98a2)) (q (ReplayFast.packedGroup 6 0x122c1ae866b0e891a0634080ad070d11ae3a88ed908860f72009c01308d51fde0098c488d4b004c35247e580261fda2a6c0130a991f0e00989528f37004c5e64469802611a238dc0131ab103de00980f68d27004c349437380260dca331c0131d59174e0098e5888ff004c74943618026395a172c0131d5d0a860098d2084ab004c1b0424b802639020ccc0131de5017e009879a807f004c0cc40358026198a013c013004d00be198832b005e050462c827d04ea0a0c01a8dae805f00bc71a86c91c7d00d66f18e09203a3b6c71e871b1c7500be017868b06660cac19882551b5e054c150402f86560cc471582551b5e054c70e802f18b204ec01f8cb70496091c5d880350cda388c71d8b5f08fe378c68d827306d23822017c275005e378c3f68b5f1e06017c71142a19c6a38ac70e84db061633dc09a813118b2131c65b81a304ea0a0c55c8ad315f20b94150843b0f861f9422942559c5609ac13e827b1bc63164704847b16be095409a839d1c4623542ce8e3d0ba63502470c32b0609235646a8cf70a0a388a46ac5030a0e33ba04fc06d013d234629b88cd8c0a2cf2464c24d147123163b38b7d0815230621080bd150522e623a8a38854f08fc15340d58026032c06a483f8026034441f4063802619a403140098026002401948b59636169c58c48b1916222d465784db195922d626f84e11c3122c67148cb509ba386a419cc17152111d64ed8225145909364ed821f131d004e009883308e9004e1cc80130499226e2e68e9491170a241918306910b18ac3a7487d81da1742438c4470ea921b66748b991bf91fe622083211cf91fc606b82ca85a70f54169465f8eba3baa32dc27d11411936141827b187505ae0b5863784f209ec43e44738f2e16ac424446f88861d42072c6c901c9059e2208b4681cb109c34140259b36178c775401388ea004c7764021800631046254013804a234441980128037181429b81671679004e01288d1002614a43088e250d1611ca009c01b0026230200dc02511a23a5429a86370c6a1b1474b8e6a80270094468888b0ed6004c1978f328027226c458888b0cb6193400d801308de008407586a7116a22e43fc824b01ca02e43f8865f09b621b23f8c0130c9a092c32d86a7004203ac23787f119610396009864d0496196c353802101d611bc072888510e21a343f848b9804a23443b586d8916b0094468876b06661b62458c02511a2222c0ec84290d7e3f6a445c399049b00944688e950b9a093243ec26b1b8921b664a826b18fd21a609a80008fe31fc41358d8909ba321a3f8cddb09ba326232fc0130c9a092c001846f0cbe0a7c47084e104d6376232fc26b192d0396434802100260394442887d0cb6193443886a7017a33e232acd6f0a1309c46ad4475804a2342239c0050a110d1e0ea85651b59093676f889a804b009412683470eb210d40ea862108e608ac44544739cba08545eb4347849a0d1c2398025045a21b21a3c8c1004a09341a3861b08de11d41158ed7173a222a1a3c24d03fe0d1c735862d118a144446a88c909ae23321a3c24d068e2312238c4491d750d1e30d85110c4a009446a88c91aea3a2c061424d9a5e0096012851d1172110c3b0802506663a7c7058761179e11c2012c6550c9a006c009802110da040445c88c5004a34ac13088b1062a03c46708253116a19f4126826b199500963b0865b00420cbc194829304460094114888a804b110c012865f11361fc40ff842707b60f641a34d2b8ec2110c35b807b1d760c147cc83fb1a553b8e34e8cb888e311c41cc4bdb87aa118a238c3330ec2006c01084710122052c2e28bdb00f6042276ec44308153b5e326865f0e0209b437f4ecf884e3f6a764c0d702913b1e0ea86c90e89181e3038ec58dda399a27bc621086a32e445e84f6909710cc4254ec3847e0c646ae44f78d3e05ba239c47308de187c29680d909ed3b0634f8d9a96ef2ddc1a84ebb8d6e0c1a75cc3db0846117e221833308bd3ad63b380ec9d6710d410c4eab8846318a6d3c61f1b4d3aa63748d089d4735ac6ab826f1871342620a8d089cdf106c73788469d4302440fc4e9b8a221e8a74cc4330d3e1cfa3f8c7c5113511c6238846f0a661fc264fc52f193d3a5e00d80131e5200ca419c1ff10653a563af86431d2314bc1cc4e8586722dc25f6c3db17d9397e199809c979f0ccc5e74e258c22397a419c6150a110dfe192837e8fe3024425f478788461192284c62b1cd50e5e01d8508870b0e5c1c247398df622522a8c6650e723d2223fc551106613743c387f108fd1246307863c80bf017c2484b15806a3a12250c53709423892322c645189a25124c2cbdf1e5a2512179c98505e6247c4b5821d125d00be0178b149d0b138477e4e7b98022ea44a24e658052268c731ca7b043a27ba72dce5b0a6a14a407486c11846399429a852901d2398c36085350a5203a41388c9a9ccb14bc29a852901d2398c360809704f2323a04bc06b007e025a731c6c50d82329a72dc5350a5203a436286c10502329a729c4270421073e14f82df11ad01de1fb83f900ee073c1d44bc5884e2f12728c5eb0c7501fe279807e9c9b01ac1304e1f81b60cb40d34895867a0f5c44a472f909a224a26bc5b10dd2182439585370c4635d441b8839102e21642a987330e5e0fa426b857a9c2b10a43b388bc9c1b) (ReplayFast.packedGroup 6 0x1b82402c43310090e9e20f83a68fef0ed4603465f9c9e2ea232ac62d11161d4a31bc43f020d123e316842908861d7455c865e81ff14f42b640e185120382019c03301fd0466112888081ff18dc4574033861600cc11a80ff0fee08e432a811917ad04b606d882a82330c2c11a8239006603fc32a888f0fee334425b85350c86123c080c5cd11fd03fe3fb810110f20464096888f05ae08dc18580ff173a21b45d841018fee223c16b823706160c5c2f480ff08b6040443384310c2a2fa435e8fe0911f1fdc4478313062a21e2447c7f7047208d41858655111b1d7c5eb486d82021af467a41018616040467f82d91bd51fde212830b17d21a2c00287f1847208ec76e465588621fc2019c30b0066236c18984f511ad123e24788b68a8308dc32a827904d63742294c5410065029629480a5021617a23adc3b706722e5232ec43516b118de18584f5846e08e427a4529814a042c00f861d0a52233a30ec7671c2a10a43108ec109d914a6111889882df10d43108ec6814b042c00f8613014a10d46688765117a05ba08ec6130c9e198434e85291226068c08e873c814b02945ce41d98d7a1b2c18240a5814a076430e86bf1dd9187611c823508520b2c01940a582161d6c05245f38eca2d822f4c8b710d608b4467459b9b6612da2c9c1e303de166a27ac44917010a761ed829c896f123c44c84b70b862dcc22d44b79132004400f88d3096e1d7c4288c3d01d622fc45580bd0b2512de44c848f046e006411a801f06ea116c084853516e60cc40a581ef0c6e0002247cb651131116e110886a853b08ec11a829c826f18ac09b43758c56388216dc6050dd2169c397429d86ea061c48641378ebe04da14dc5c10c85099e19c89c2839717fc44941c98c3a2eea0c8c75b03a9063e3108eb2827b08fc1868d6e82031aa443682dd05b63392019c4430065025637588b28067004411c80190476007c04a842911de102c0198e1501d5025632786610202099c7de88ab0322108c213845b03961c040088235003e025414d80e3027a072204ac18f0d16004400c888f113e234c34686d9053a02542968535121e087c451429d896e12ec2b841cb84ce3ef40c884270846063c22d88ab02021a2c32e86570c9e19840f78701053a227c2b881cb0fee12dc36c429d8c9e1984380868b002208d400f829b01c604f436c41cb83223ef422d8267020200640e4852d0395072634586d883233ef413381010d16193c00882390032198411d801f081617cc2f481ff0bea00cc61280eb027a13d40c8818f0e0207240f780911fd2123a0e4c64f0cc21c040ff868b0bea309400c8033027a17a4008801f01d613d444681ff031e223c11b8011003208d404c84b91d4e07240eb8b8c8323193c00880190046198411d823507b60264240819106f9063e008802303d2063a14dc29b053e0a746b5429b99160a6c652426782021d8479b842304ce08dc11a889712560a6c61d826f1ab5223601181ff0022063c11a8be5172e2efc14d888c913f23ec441c6eb11f104060028e7702021d84211889f11b208dc11c8883061a2e04475489f84ce225c11b82390dd6220c1868b8111e9220e11b82351255099e32786610e0208dc11a81039d46099c6e68269189d04060028e770846109c0808fbd08b6040c441889f11d2193c11b80110046198438086eb11ba02440c7888d11e7344c1388d16913f08fc32ac237046a1952441c4231165040e081886e824709c46ab410390ea193c33082350e0208fc4418dc28203001411b82350202040c6b3826b1b95040e73b84270022007c08580e3024604940878103046e371c11a8922820708dc11c8019046a007c35e83030206332c1358ce0824708dc11a8c7b04d63242080c0051cee108c21381010022007c08580e3024604b408c889f11e608dc1388c9691e708dc11c8019003e1af4181810304e2319a44fc12d024632c462082370246326411c8303197a0b6c4798223113d31063608cc08203004400f810b01c608dc11c801902023104091812d023232c46368e5b0606040a080c10b0032007c61e8529020231aa620c64f0cc21c04008801f0216038c6518df9024a225c6f980bb016e14a44514c258022006400f81ff01c600ca2a0c239047610945f485410815220e44186eb10e92f5e61288ce84cf09dc1338c4496a7217c43187bb0fd22d4c1f68452979b10c40734b9d973a22da5d8c43117d124263088908973b088444c4b618022007c66888bd01cd0296008801f01c602945b049138c2604dc294869d1a3d23be0ff84351ced227616f88ee912f236437588e8911f223c3758896911b2364446816311391f2600880230c3e1f2247dc8fb0dda244a47cc6e911f11a263478b9d0eaa178c2f6874307f61a225cec3f708021d0c2f38688973311a476c4b7d8e2617525a3c6b70ead0dc637d8370967b24fc288893c8a871cac302854296370c3c7844b199a1a15ea55ccab90ea52be60af86ed0aa9222e389870d0069018e144888b06460c0473a806305952b4e315876308861d4a2eac62d0e9d14c637583c90e5d146630a8d8c858f14c432142b7856e0b1c2054089811e022401340438baa1462009c0a90086004a55cc6710e8619fc01f4a8383460714001452b8c2214ac3204953835606bc06a48d5808a0b141b78dbe8e3320bc38c4745808e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6a150c01108d109a6008871a84ab0044349423b80220dca11cc0110cc508de00885d2846b004423f41cf80220d820ccc01105c9040600882a081c7004412a405f80221eba01fc011033100d6008805e8067004401f4027802200d2011c011004d007e7d0874080331124223825e802300443af8268802300640808011039d00660118237046a05aa008c023046e08d40b58019046a08dc011801109461cec0f480e30c9e198411d842d061204441be40198202223413440118202038c1eb88fd004609a400882390032007c3af84f511da094c01983a30e961f0c5eb4033861a00ca1d1c023046e08d439d8dcf03de1c746e440e382020e8c07188b6820309a401184570a51038e0118237046a1cec282844b07ba07a422583b504d2008c3af84f5088e17a44698bd7115e10540718f091cc2369c08088d28a0b1d6413444b7840e3272251c31900650e8e011803306320c3427a88ec853f14bc3214269804615020e7c4b7116d0266293814c812b184c29a8f568047025419888ab039e026404a832b115e0a1c19988b700460c2c469826904da0a7c59a88c6853f26642168585096d09a6469809506560ccc45b886b00460c2c30e41cf8132025419988b708220cac4578023046e08d40b78e831b5a1b9c05a813b02be38bc3fb89270f720db43b788b3013f08fc1ab4099812a0ccc45b8bd70a6a166a011c0230eb2027a011c68b012a0ccc04f86cd0046073c134813b013223fc048859f0f92221a04cc1a30c9e004400c89091e1a12e42e4809884d3025419586cd0032007c13482c2853b18c40014269812a0ccc06c888c8047027c011875f012a0cc414e80d9094622aa011c269013e008c14f83a3096f361446743a3812a024445d429d812a0ccc5eb40238d9a08dc00c8235096e161440e8615085a18f40118fe7124e07b41d142698d16027c366829d0fae09a4251c8d30d1a22fa14fc095013e1b341958019003e0b0a14ec095013e08dc11a813b0fee249c14e80d910790a7604a8333096e2f5a134c095066222aa0e7c09506660cc446d89070d1a240204fc68b012a08dc11a81cf04d21b1408e813502760a7c0018cdf013e367c28288c2813f08d414e80030cae0064251809f0966068c32188791b690a7e04a8235046e047409a813b06621c040d188c3013e0a7c2e3850504d637822e3c26b19c90a7e1358ddc84d31a2c04a8331046a37041348141026a04ec7188cff19860a7c26f88e311be14140d1809f1c4d073e04a8331065608dc43d8141026a04ec44085c719ea32cc0e78de08b8f02540a08135110204ec3458331046a171c637870709be238c46f85030346027c67845c7812a0cc411b850710ea171c4714881846e08d40018d5b10ea337a43dc237046a047243cc631121d21d604a832b10e921de21680be90eb141c44e470799fa0a7c66f40238022008c38385cd0329027e32b809e8e0309ac11b870090e7375c1358d8090d710ec457483d816a1b2404a83330662193c0088661003e03ac43588a3131636b441e81810e0921ae04a833306620cac185886b17de22ac46988bf02021a345a9486b91da236c4838901050e107c3468f53191920f6364898b07c91c066f48de119360a7c26f88de84d308dc11a8deb1b8209a462f465b883e3234346883c8b8f0a7c64d429d8006323c26f8dba823b196c45082751ab5040645f8c8d1155038e0ff84311ced0296307852f0b8e18ea04ac101023a029443581010cc2193c1978011046a007c07188d31156226410d80b711120a744598095047e1c04645429d8202029414e48498bfe2124423486f816a1232402c3cf1d51040608085e88c5310ac4174101814a234c0808f4310d5040643581011bce2e72080c0a5020212dc31488830b92219a314c0a5020212dc30a8629100a219c2e488c690cf1d7c28c46298c5236942e1886e900b232c061885d1032181425b8e6702be21444024101820221ac47b86eb10ce106c5ce8851100a24040af81810c12240c399885d1032399c48286291b4a21be366863e90cf18545ce48058c2a004400f8e4b179a20723f8cf8f15a50a76211829c8c3b098c45945f390ba218c3b787e91a4d116e1298ce4823b109c0ff87f082330f2468440a5823202940088235003e187443c845b086610bc21a886f01c621d443383c7047e31f411280bd110221ec3b2811c88b7116c30e85e888b7029430e88790be6161422d88668c3b04640528237002208d400f8329100a10a43b38e150c3a21cc43780e308c621ec433843f017a21dc12983c31925046611c823b023210a422a88c482330464668837506690466052887911b2046443348d9803e18747418dad086a05bc2f9836d07ca029444088790c9e19841128867061234a4382816e91af054c02485708e9f33146d0874e8cff1b5c33f86d889cb02d40a143a5815a13941d245659b5a06442b28cd691830c9473a48bd8bfe1bac4268796914710d4671440984020a84204489f806e068a031c44505120c0412b843300c60a841008b7480c710cc222828908123b540314897966620e2447c69f1aa920ae316882a8dc310f437043718b7e0dc2436c60b1181181e0b48606905706cc5c34805865e2012096c33102591a263ac86888e7311245a34681885e1ce2274c4e90d010d3620b834c8577080415d46e18626) (ReplayFast.packedGroup 6 0x95c2c28009081516161a282590b0923a63768aa08b372d7c45281b30b35238e31688908b33010401e856c84cb09942cc48738f2e2a8213dcdd104d635ba139c87304e609ec6ad47318e62315413a8dd685e3080417848df81e2267246ec48b098d236e4be821085970b4433482ca84df37841378c5691b31a241be80270d66175239bcd910e6d0dc630c837091af18b46ff48d3830e2d02467c28d01e9232e33b84c4918f2a540618a9a918b1c5c1d748c38c5a1ce232ac62d0ca922fe312893e91770a247cd48b78d82082a459ca510f2e29f2457cf4f15ca1ba457048ab8b6e245a0d2c1a51235228645082fe88db179423648a1998e1e3a44ec9411272030c4a348998b622502446c33d0765222e3748554911303c4680453f8a7e1b92442c00d032a063a3dfc1b10f7d037606680dc910706c42cc806d03e521ee1a18b8e90f3145c4e4446f851211ba43ac5150a2e2bf2411c5b114ed207e2fd85fd1519202e3778a8c8a17142c317884f1cf51fce3b18a748a1710c42858325051218b422486b70e721c34389887a8f7f06b401144bf893a12fa3d6c1ad02e607d2351c5c50d45142e427850a8d47008c0448e108a1710c45ef82150f42142c4b986a3061224e44a0893d128e1ba444988610f261d9649f87638c4a14446ba46a3911e10c45ef82150a16250449a85b10f4224f44a3893f0d2b189428888488c7f14444b4450b8f4208b4539843117be085453b8a3f10f218b431f8e5d01e626642f280cd004606c453a85170c4a03c42648d75106e203428584930d26166231fc22d0c7e223c53e463f845a29443d08a73086208b45ef821514ee211c43087930a2e35d42eec62514e911be19282ca85df177446642678776099a02bc0070a320a9c31f81d50c42366c33281e51cba1c1436d8dad085215f402b8e8703fe1a542208465003e0bbc237469585723b7231fc0070c4207fc153842912863a1c6d6876709ee366c0ea80ab0d2e18fc21f8ed508ca118c7d986cb0c860e94551463f800e18841538dad0ece075474384f7015607fc214855980ae3b7228cc2a70eba001a22ec70900f50bae150807a82ab00740aa82ea862b305441189d6854f250c153851914f10a9e43a800712863a0c05a83150eca3b8c65c868b14f2089c51b8a97151e268418e8de71a52296c54e860308ba202c3df82a6862b21d4668800681bb037401142fb8d461a5401340b9962a1562003c007128602e418a837505f50c5605c800706161fcc18a4519844227b218ac31506ea02e218ac00712860c7c18a8ace8173001c4a180b90a320c6c56345199286001c43a888106163b3a05cc84f10e9001e55287ad06ea02e444287ad000e18444a1862b0ec6368c441863e81731eb44428519040a250c776884f020a207c07480b918d21afc6238c6c8a331eb41ba8518910b1eb41ba8884910f0c945a7488594f2146411089428923172424845198f5a27b43af80071286379c28c88838b92220c3818105103e34023d6c7ad1545220e37586e915d91eb643a844b1286088c3d6883f13d9220611189ec90f709545a788c090eb2a8c43a8a7890f310c45bf4875845a250a3d6ca791546250c11189ed1286001c0f2884f149228dc54e841f050e1fbc3d6885f1d1213e43dd80b514b621ae11f82a2907f0ca4767483d8ec237fa190c32117d9207e52480f1152d1cc614187308173207c05d80b913e5207e55f80b7142d1eb65248a8f0f6228da38cc17d01ba394a003c0071341163e0ae8022800f001c1138942800f268400389ed0436250a003c58f000e29e21a6c8590e562e4478385db0699038619280e0896b12d438c478d8c4a2a5a2c7caa312860e9611489a085f70c5418d8aaa82331bac08c40078f1a163c30a81ff0c563bb456987630f5a14641d2800705f617da3fbcd2903211c8639082f48b0b09542c247c987ca0eba37bc6e71fd11a1612386df11ad0ff631685390c321cf43a186f707ee0ff423f86850ea91f0e37388948f5f186401f873c8f37172c04884810a4e131a3bcc75901d91d2e223870f0ead1a2635786888e8b1d84105471b9cda1d6a383c53909022cfc25f818502ee127401180d5099a3bda06fc0cf01be008a203c525080d1c060bf80f313320dcc0d8808503e51af621889768d2717141cc468f903e1de451746638eb232e40ea868f007e19863598b7c8caf189474d46558e2e1ce2327c3311d9118f6646830f174906be0d581af06e5012e21a86210e8a063c025805306ba199c451463582be369a30ec3331d3d001e31a86150b06163c0ff8eed074a001a2f4c6e910d9132e265802685db002c17645d9862e1bac1e486091a1106463af86151fc207fc315819119723a0c1f386650d1e1af4274836111090c9e19e83d7064d174e3748f108b8f1a2c4514011864600422bdc57b1661167e04881f28b371c5c2ce45578aae17642ac458585120fe41a182cd1182011401144078902172c30b8181080e35fc29e80cf0112131a2a0c43101ae2302294c377122914160b98372874f0c44143846707360e9a251ced9094513d622483231cf9128e2ea81b880c704bc48840118022018a204c0110811123e008848e88ff004432a40138022004a234c011173102260088088874700444a9437d8022222a1b9c011107d035600880d486c300445e042e58022)) (q (ReplayFast.packedGroup 6 0x13844ca463f9b56269430483751a9a2644307863f079e1342387c3191a491bfe47d898e8da31a3464680bd0807100c42f46c188760462301c6031ccd0bee21f87610d6e0bec03d46b181de052a352c75905763992134c75f066214d409c82690db119d61898dee8ca70a8409c44ed87f60a3c2764179885a0e0c0bc8373042d18fe39589a7130626ac4d789ad03fa13243138ba301850da63ac83688b8f0a843ab45b78512111443d45b39c0232ac26e8e068aaf07fc21888ba857732e434b888f0c421a2421a81ff088e150c12d82ba8a9b1c2c45e4541812615041158a728a871d64344863f05cb191c17245418a82024c69989048a83024c33a43e98e1e0a8411b855685cb1acc23442bb88d21acc15d82e5046e3b542a7888505250da634486b706560bac34b86d0869f0c3457342fb908602741fd839f06050b2e42b8d0f10b90ade11f87a884b71a243ac82eb0d2e1d0a0c6ca970cae2a92049c22b0125062637385c705e9024e1148189012606340148e83016a093c53c85ad0c461d6465c868b101a17f448a8632831b093c0c4809314f216b4311880d1211024e127818d0b5a096c15b8d3301250ade127818d0c4616b412d8d3311f9096e10f892111f2087c17d89f0831b250c69983fc8313213c12d8939049e00a44c3818901ae29f453c826d0662090c1ae818d14c206e40ce8a7714f216cc31785d109ae31dc26e8d3e831b0904127802914f2188c4c3826d0b6617f40c688390595096e42780291272093c5ec898714a229e453b801b14f9090619184490f0a0a242158471197e03ec20481011dc215320c6c5fd14fa035c0c68a770a6e21642d68623049e18bc1988241034e1a2c39a83e90a86132453a4241888e10ac19e81ff0fa2035c198824305420634205828b04820adc1a7836901823b44358825b0ca61bfc3524369831a111c1b485d1043222c42f18f610d821d5a25ac67109690d46147890e836f0fc41a840939d0633b45a68dad049e015c0ff862f0ece07542b384830ece16b40db80931a86067449b43fd843e27b20ecc1d90d8232e2127c24f133608ac455824f14e50f3630c8e8d07f9027e1e68417013d093e4558bdf049e18b42db88ab132e235c32a87390eb226543868713134a10e41e08415005215044c78c8d10c61fa46d449118cae23ba0c5c533029105ee0c5817b122116de2db824f0c5a20f45ef491590721db448d490f888a3c8a2dbc22b0b6d1fae32b8a668b6f093c455890f122a16dc2fe880d0fd5245641c88590c5a1ce446b870d0e261d642a0891514f91fae2ee863285972034319423b865611140ff84310512035c73a82cb1daa095411d87ea92370bd453a4915991a28b20bdc17b122703ec07e80228a8309542a04911888a0cac4708e6904ae0662487c8ab005124363ac88d6921329f43d18a2c920f195c52b48d9884e2f1479a83729157093c247c62d1079093e2478905049e34cc24786759336087c4f3448f849e241c626848f084e142c316878b1156263c4d2868d024e3f6c08286750d7e1b1446c8cf2915708a449888ab128e195c49f4907849e23e4483824f1a6618bc199884f1fb6232421189a5130226744c980bd09921444356c6eb0d59241e12788f9049e34cc10f89f10b6e0bee42782fb0cae276a482c93d0452266a3c5c933045226422efc5fd0f261e2c2ef490385ea2912480c6571489024e6268e830ece13dc05580151d0210a421f846301260e1408e48ff8a222a6a47ec94712622cf43d147218d1a02f439048fb930226944c98795133d23e62148c628ceb145c0d2448f8c42123a2cbc54f1f5d0bee69989e8821b1d84086428d81763372121c69b0485092e33a86b0848b040417d82d1034e0a341258245004d099613285968ebb1d7408648d991be245a43ac411082a2b0a0c7c875031d16163b085848b531d6446c401b8b52006a47bc10b0a15018e033806291eb10445a948918876290a127c891049e08ac4cd48b38eb21a24459424f9122093c28888ef84562672459c42f0c7e073c2f2873f0d2e08dc1be856a9123203412742e185c6141c170480d94e6144453a463f885e073c3a0463d8c4a29122fbc5fd0bf6272a2abc42f0df21cfa17cc4111635093e127822b00522f7c4cd899d13220be44d283c5133e2f64136898f132614361e484d085f3261c4c8898f061e10444ce8625133617f417c899507823c243f387930c66198c5fe44e18782134620a863c878b030c7458762849f0f14554824f00522f7c316820b11221aa436186c1132e29d45398a7d0c4a16dc3d18633145a20dc06b880d029203bc28643c5849e00a45ef898705f33a0c21a862103fe111c316889105760be42a785f7105e14e4268424f97be265c1278aa914e600a45308a7d14ea0f142db86250f4618cc51688390862035c5ec8331102e21641088a771166057c37485571e0a13843458a71034e14cc1b48ca8849f1d644cb8bdf049e29cc554802914c229f453a83c50b6e189431987a3107228b440b88590862035c5ec821114ee057c37485571e0a13841f18caa849f18b401481ff0c423a0c65c81d50cca13a477d88d8831f18fc4b34049849e0124022818e80130a2400448ed887e2f6a475c27d1add0106020835c8b0b1abc2c2426f84de37da286c6250a19118621f83d908c11616221847e8013) (ReplayFast.packedGroup 6 0x314c7268dd483bf0ab40ef80110b761b24365832b0d7e22b415780190412249a157c7550ea217ac2f182af0122022c416832d0ae50ab600886c90e060c1422382ac860b0cac36486bf0d961d4410482af8b760c120efc6c90d7e1b2c19581df002216ec45682af080200644938085026a07ac11c80b3099e17c42f38c26855f16ec36486cb06561afc3aa87510bd6178c157832d8cca3d22157c305012207ac34341df8b76004445682af137a1d443aa85e300220c14045808503be098415683a907f20d0c10b8196860b05144728926855f111c4de82ad877e2ca470b42498ce2009a019c1c10ce90046019875d00220924731424b810a14cc2e284be839f07d40f880910b9d00460088033109e29ea0d3c32d0d0501763df82ac8023004402e80330eb23a64344869f034e29740e786b307990046019843316b200cc008844b1522092c1574249930e00ca02ec249006700cc2178b5911f2017453d42e391ae19e418240ed8a66052a03dcb4903e10176019805d03820c24171405d9cca017427085a100661d6407681d50df21bcc2d4887d168606e44e685b5153d01761f4803391f2017401981c100f636e445c407b956e01ec560405d91f229ec019805d067614b41aac69d0eb21a243d786b30d9d0cee69481c105c701ec4194245838a2f420d0c0fb1cd105de0d08ad882df0d0c0bb8c728267156c434405d91f22974099805d14f61a243ac89ef14da2a7c12280b5017a20cc34e852d03922d641f383f700bd017652e805d02dd06862838c3e82df0da4525405d85ae04cc01981c10eb21a24223820b05ca05bc269869d0a5a07245ac86e700be02d446a83a303b21aa402e8b0b0f3e283202ec3cf061e10ec143841707020704085823f00060a8c3da87b90f821dbc17382e306a603bc02e833b000214844078fb904ea068461441d9957a11a202fc7d70346017c3a9416f9066092c5858a0d0f521e7a099cd33006636e4102813315c62bac47e8542826704cc01981c11b7205bc0ec8339082e0efc74180b51b5a057c102875903aa32e4373868b06aa1f2c3dd866d00f6354c56b4133806605bc1df8e831b5a141404280b5065603f40a583dd0a6604cc57d41d995e601ec57b416f806607643ac8447115500ce47c8e65147218dc1ef85a10092128c741813f027605bc21a80bf09c218dc1ef85a10eb21a2465c86bf0066198c1a38b43037234e40ed8c2a8947203453d4033886a18841f3804b0066128c2ea85d116860bf44e38d388c6f1a941998636807f1d6434482e5007d20367618a5c9003035416842bb8eb20aea0a1cf5d0ab6050a3e6c0910b9607e23c8c1690dda319430343ad8a4e172c1d646758b5e0c52336ca7b1a6627ba27ec1c50b7613f227dc0910a4e051223fc60719f62032168c1a309f612242668022809310d43108d3100910abe1f48a5c849701ec40087590cea069e425861906923a6415784330d3e0cc45368a9f049609143e680b50f22069c16886070cda100423f8aa28ceb261c1a483bf13f20cc41ee867490030d2403d869f066209243ac884b1d3218641578a9f04163d8455182a10d7219b44004249930e1d6434f83310db214cc507413386320d247618f5d193901ee51c803510fe22cc12488fd14ba02f4217832b121a1d6435b807b11ae2a8c076867906322a7c36b88e10b4e14cc09985cf194123f647e830913dd23f650088fb8eb234a421a81d507ce235a124c24911720cac31084351c963a0c282808501fa052c2998aba91af1a2403d8dff0bc600ca124c349077e0cac1ee890d0eb201ec18c823f095209246ae48b386d221fa0ecc32b0c4210d47258e830a0a021407e825702960764470487f8a8600d2435c75b0e7f1f1c3f082f88de3000c26f8d7881471a243ac80a2879b1d64367837d8a662a1a051c3cd0b5211fc1be86f1185900fe34487590f5e00fc34b80a3046d150e525886b0eb222cc2a18a390ade19843ac80ed085e0be43f087e30f6e1dd44f780bd1aa61a2c39f86e714da2a7c5c58aa28a8729743ac886b116621fc51c89ef017a150c3f083bf05f1150e143830f0a8522ce3108309086a32e472581d51d0628e45368a5d0d16057c37380b5076e22ca330c7590cc122ce1878b6e8cc31984459486b94960fa42238759115628e452e89ef10fe0c3c14383c9017a3c243f085438f6e21aa1f4c6890eb2150c7b0871507d122ae0ff8e831a520c2421a8cb903aa0ae476a888b8d2e1c121b1c3d706c5221671c8b1e90f7032408087bf010a07da406c41916f11e7e58786b98efa317430345b7810a008a1b1c33d06c50916125879f0ef900462248323051210cc00880fd081216dc76a824504b21ae427a424b82d22032060c4471da203041258756830705d40c18022901b1bb43ad43cd8b7e14e41e647a9956e02f450640a38542028a1d9c3f9076500d64d184e10dfe00d23c2c8df132100d64cd8035109e0dd448b8991131e0e9c4ce4035806a269237fc4e1109e266c4d184e1006a0ccc3c28d4d1fb6183c21186fe8f0b268c3ed84e08c27184c3b486408e6b14dc445457b8a6e15ea270c997134613840fd86151d223f82270c99b1346138466889a50c120dd46a689910c1e10ec1e7899f0c7f1ba41898d0889c313844d144038d1a100c64644e18fea263c6d589a50c7e1d7c1ba820b1322))) (q (q (ReplayFast.packedGroup 6 0x2a221cbc36b14e6093c157866114fa0e5c22f846b0b7e061c4328a61072e117c4f180f314ea144453880910a6607cc45281b104a637846888207192e040423a8bf10d1a371c3648dde88d7278c5398a770fa621843c987f288bf1c042e28a70872f142c5f3893886d70dac1574381844a27b20e8c52d01b60cc404c81d086d70dac53c8225072e27b21b5c62f0cc20dac1c08225072e0c144f88459082a11ac29c81870b7e3fa4373845f112511ae20a8397044a27ac061845f90c61fa43178381060a10ec1938beb0626114a22cc5ff0c0227c21e8c5b114690dae3178381060a0dac469839886d70e643178381060a0c9c530866114fa29dc3748823012217142cd8beb04a637946e9836b12310f360a4885b02990ece30085fb13d50ea62a089a0872f21dc1c043958bfe17ec550438197be13e460042af855e28f21a6c761179d0266048809886770cf4216817f133201ee0d7807a855f0cec157834d1d720e0427c81e51266290c52385170b62135c524863d11ee1e8c51443858ec2397a1a6c2af067628fc11289dd022213e45238a43078a2912157c33b055e0d321c0c9dd044624ca157c3db08462d5c22f83db12b21d843e282ae869b0cec51f8a4d044a0c244ee433b947a0cec4c8878b0a82211410f89dc86772f7c196854113210cb6317830590ee399216fc5250db10b0e1e082b283a3036c35081d102590ade288863285671c2c16d42af844627ea152c52d01b61a8444f812c853314b406c8148848b0ce420b87e1048a1f1c5c24297867210f45bb4273882e363c0504263896e3452122c72b0fbe1f847ee8859052d084e2968bd2841f1d8435b8d710892397c7ed83fb197e3e6418141df9c72085406881af07f605bc07b41c5811607a42c7417d9ade156c2c68b9f123905067ae84fc80330ccc00c413587963332099c0030b762a0a00cca5d003229ea050cb3b0549006600c852d0662071412283c703be1b0c0508a3911c6111c00c852d066209141e38011156208fc099817d041e0be43f087b7069e02d43eb81a30eae1d2c7a38715073e04d45948d5704ea30e209ac1a31da6121c26540a186560064296833102160f7409a89271b2e028209ac6c3065614b4198813508f605020efc1c50662077c51c820b088e00642968331048a0f1c0088ab1047e3604099820f05f21f843db834f016a1f5c3a9839f0239083e1958a4a83bf07141e38331055a00642968331048a0f746c041c5878e00441988ab106560064185868b0d7e1b2434c869108d2139c22987e10f6e071456482b715b50716185832b00321a6436486bf0d2211a4273868b04c506fe1a687e082fb0cac4938b5f021636046188003038a35cc36486c311ce01646bd81310a0631f43788042827f1304602881082770fe42c0400f801e002c0df40af80a607ca00cc333015e04ec09f81310022042c198832b1eba006414c83cb0143249c4738b5f055a071200cc011015e02d4198832b076a0a6410983e51eba04ec09f813100320284361817d023902861ee844707ca004414c83b51eba02d410980a103be05f65af8399180a2ca4381820f02fa28e2107cdb704fa316a0efc01105323d7410781df035e0ecc10a40a187ba238c22383e5073e1c541ca83a10141084e5608b0310ea2b5c11f82f902ef25541a740a19eba00440508299041e0e642e58176841f2ca438182df147105de10b84c503e60e5c7528d630302083c1ae840b0c92113200cc01106620cac7ae813b0d7e1b244568019023901be0378ecd0055047e2a48d0a815f14741958331042602bc19583310022047c09a81770d86340c139417785320f2c0a0847b11c60ab40004141977228e411f8d7b02ee352208fc0af06560cc408f8011124e2d7c0a2806102820a6657183cf065905061e58a39047e35ec0018d79186235cc0a080590a06010a0e2c2af0005050626f868d191232042818b24815f0f742238331015e14cc36686c50282082c3aa8ed90bd6178c1d0839f07ca04740e28edb0bc215cc2e781f2815f0cac19880af0427091c2ad800d00160b0a057c3dd076a0cac1988011015e04d410986c304160a14000421391c60004156832c815f0044198832b07ba047c0a280af0d86018408e40af87ca111c1da830b11c60cb418282b30532407436380710eae003405782610bc60e1432384371c72084c1ae81ed098e22d4458432d95e22abc5758acb09a22b8a159c305055a0aca182cb23160620cc4488e6f11090b7e11f8dbd1aae336c0bbc2df02ed0ace0018c3709be31e413a8c1e850b28e411f8a5c84d7003422c41df917220cc11f8c3702fb1a34553411f8662047a046c08d010e008a08fc1df023e07041f24019803240743a8411f8dfe00440ef811f0d921b2c35f85bb0d160c2c1ee846b088e082c3aa85eb0bc605f4048808b026a07a40f78001105a084c2b6843711722ca47a2823f050a2bc45758a010abe2f520bec01107ba047c365817d1c72051421b82b31e8905f600883dd023e1b2c0a282b31e8a10dc10981ed02fa204410bc4c70731077e19881de80d73604139827d04c201ac62a41df802222b40ef84e100221afc19586c90b7609ac3658216855f214c6b942178b76085c130807100d6051210bc9271cc6297430d821707ee3e8c09982ad847e28e2135c70316520f446be827d04d6) (ReplayFast.packedGroup 6 0x1df431e43c1874618bc45c8bd3187d0e8e528832d844a277a027c4850ae21b7c02742118cee3fd20c4c5110c6620e43e3876d03121d6a0d1c6ed034505e62d58178811302242e741a3877a2e2a0bcc3bd0a9905d61de8ce682a31694468408d861e0462022c339077a11fa007c0450c0217ec2fe800f011a05441368877133e08a44a04151808a003c1d984590c5e3ad4732408d8a82262413689ca801f01142fc8e5d0bfa023450a8a1b182e0f6c0c38b4b0df61a040a8837b07fe003c73c408d808a17e472e86010bfe2d6c4f84045846601145ef8349008a024c119862f011a1504127832b132e263c4cd8e65085a09b44e98911134a18840bc80fd05c502360228233065901162d0804504da023472e85e3067613e41848233069205d45398a9314ca2a341e086e90e5e1c243858739042105d61198045061209b427c85a1067602340ba83a30cae0e640d18a67152a29d41618a96874708cc022830904da13e42d0817514fa0cec1848a6f087209b45508a9b0ec621041a8c7e90b51068e2e2870082eb28b451d8a35146203ae1e28a32811b168c3808c42808b0e642d0823301d60fa42f3862f11720d2402283a5011a111c31b8657182e14b420f83d70c4615dc04880fb0c7a1ba429b87ef10ae217441088190e6a154c0af847703e2066c1d18bb50132068c38483510d7e3b62075c3990466032c2d08349008a0e94046862f1172024429980eb16b6179c0ba863d0407172c24084c682eb1c2c37483c3097d03ae1198c17069201141d2808d0c5e22e40758233069201141d28c170c461de43ac863d0a6e18dc28884c90ec63034604847881f7061c3e6408d8aee2f8a022c62f046622e42d08045011a0f5c101842f0732179c193838107ae0cf44b880911caa07e431e81830c6e16940598657182d0236046839881d7179c32b8636811b011411985a101220cac29980fb07aa15b45f14045873201141eb833d12e2168c224862f046622e42d080910d6e0cac1b485330342053431b85e70306195c0f883a3182d01161cc82330196112431b86250b420cac35b81a10b4618bc45c80910b96171431e8381008a14dc3858b5b011a179c0ba841f0fde1ba442b84bf10420ed440185888197298411289e0808b1684048832b0a66053411984490c6e1adc0d0862f1172305c07585110cae01142f38759019518f64f5822514ed18de4f4822514e90f5604883d481f70cac04885330296053407d84ef01d601142facc350a1318c40104203840614240fc45f19aa2089441145e794fa08944f84381870229e22eaca73045a24f22dac22d126116862da830904da13e4119858d8b3a16ec2c685a1045a22fa2ddcb3d045a063a2dac233180116a6208870e8b4316742ee858c8b3b226411688228b1b18cc41c8859113a08b453e8a2d0b1a29da2cbc0b30119163e4ed82231261163620f88970c6512fe4268d9284670d242118ad51152024a06ac0b3097e03f406a8d4f0045003e119800e8b0328ec3e98a348a8f17d42a3457393b60794516433b87ae0cea171c6b70eb20b8c6b8456d8c5a1ce438688cb046a150e35b86d28a130cf41eb8203169113f60238cc689df3f3c26244e78ece2daa22dcfcf08b63e7a270c4e10c9a3152270c64d04fa3602101c33d12e2080c0c143718c5a13bc18186790e71003e1b8818716961bec0f8837b001e20d21a8c6cd0982129c8078ed08407080c1a843a98b8a3fd426042759b9a09d4627416787b6059a147c24f0b560ea213bc99b134a32344c740cb9bee000c13b8c5681670a3c07d84cd019602ca046c527011a052c0a680fd01a9137e311878c88b719e42ce427b84f6142413c827a87ab13142638fcf02a630d2140c3d5050224921eac8eb18a10b6e48e8281173d06960d288790a2a0692049c3a5055e024c16d842308861d847ed846306660f5408288a708b50b6e2d585770c5e2f7c0148997060a09b44cd85d1133e0b6c4ca83e9134a0f1447742db84da267c38583c105b626943ac89cd1c1d024e04984230b5a08a42bb862f08861d847ed846306660f5462689370372229c136819d04a6174469a4093845618bc5ef8305012629ca267c785122d132e21188ec88bf0f5421f8a12874b084422f8ad508460e94631894287fb0ff44d044bf8296052404280d4896f03cc0bf8999018e03441b987bf010a07c222fc21115aa117a251c08b0b6d004e00981f6890f14e42df81870ded0e5e1cb894688bf0844755845e88eb269410f89f088bf093c211862f0a16191474481ff0c3e392c21184430ec218b4775859708c5116e48b88df08b626521cbc22313e10dae4d28229128d0846108836b055e117c23a8487054e08944f681290612266451b83971549121e04989a088eb084453c445f84220dac5474397816a100a132c16104c908461cb836b049e0abc317845f044a08442df818704da219460b89e10782134445c862f1cf60cc41cc80910a6607cc0a5814d015200aa108c22d044a117c3308bff042211ac60b4211849e10b40bf821108ea121c06b850a890f10b40bf8211016a10ec079848706e602140d881f1076a13445f88ea91469121e4a58941162e24c223ac42d02fe08440798a8d127a030c094837310c628c404281b10fd207c41da82f888d727ac1e289e888bf19841278225045a27c44a387010b8a)) (q (ReplayFast.packedGroup 6 0xbc6948dad151a057c1e486ed0262290c39f8a2e8263243407740f78e360722077c099005e03bc0c08145026203dc24680b5154a311c646885f0ee20bd454b40f78c4604c40a285fd0132003c11680f7128e24d42dd847281ef00bc0778181091a02d40988145001e05bc07b85ab07920574201890082bb17f452682f90fce1e4c15b8a9a81ef003c0a28131005e03bc10a83f707f60604246816f01a20fe435b832b03be03dc181853d02ba09440cd85ab079206240bc87ea831317f454d8a6f056e10e419c838d106d05be52f85ab120d051604c8a8f026202640078145011b22445ff8a55152602345214145801e00bc04c80ef026206045ff8a55152616ac0bc85310baa29943848215091a028c0d7837304ae04ea098c02f1a5203be007802f0132080c621881f01de296c0c68dad1d06057c05a86890eb2137c54b8cb903121a2c34b8a6b05d614440cb40ef8132207c0b7858d02de0264007822f05c6144454a83990a22003c311881f082214dc07781450e5604c4374868d10ae217442f88190f76154c58c84dd07e62cbc1544145882229341e486ed061e0a1c17c87e10f6e205c2a984db09ba0aa2077c0910a1e1adc195814d016a051446386e910ba217c3b787bb01dd0b8e0078099045e1c0c311881f0f4618cc55088410dda0f243f482f9149a0e641958533063237d2117c623103e297c52c872b02621ba43d1853710ae217443188190fd22c641f785a882df08b404c881f005e003c0258dad02be05bc49a89411d8a205c41c876482df36b40af8623045e14441cc8a570eb205bc54a81ed079214dc7628bf717ea380440c84d50b1508be74180b5086a188c3ac8cb903aa1a2c1f388d7032d080e52a83c9151a1bb454785370c46310c40f85d504061c0c549813110922174431850f10321fa42a982f908ee290c1cc832b01220c6413a900f0981080e3768dad02be072e3478ec4839310e470641978c66177c41c87bd0eda354c481416f9d0636b428280850a66131a0a2c8ff152504c664681cb1016295205cc23f14bd0176316865d03fe16fc3c782ff166e12247a384cd00b902863f78a5e8133026405085b51459028605085dd005e02640078a51127229d428a813114fa02e453b8407073102e62a280b88263197401740b98b3a2122050c22d013200bc00789350cba251c20886f5047e0f1c05080b501722504203893a817310444238e6f10be0fb44fa40a19c7203144a0815f0dde17cc4234099805e36e40898145137602fc1fd840d1b4e05cc0af8b9301b2042c10281c1001e2944516822f14ee29f43d286ef108e3a3c42e885f10321eec0988099122628fc1438bf1047e04cc1a780a10c6202e20a2c02f017e0fec2068da702e6057c5c98db901b2044c007852d0132244c597816f145628ec0a28a3482df0e540b78197165e003c52c86c1148d065e5978197028b1bbc0a28846832f0abc21d87d906a2218a0b7c00f14be2a84526823f078e0be43f087c70dda0d5a0a2c3c90be504c6293839881332ecc2db8144805f00bc0b786010132003c31788b90746305c05e86370782017e1e2879d1072208c15b402f980214b401783990122080a017c16f001e0e8c31788b90c7a05a401785e7108e1bbc724402f980214b4007802f0d3a1a243ac8b5903920fdc1f3805f02621b620bbc1f703e2172c0cb416f8132278a077c417047e0f2c1a983f119a60aaa04cc2250131028e0d5816e8133300404c89e7060e003c4ef89db01de277421d830f0792046417c85e70fce1e4c31b8763056e27ac0518be281df18dc077843901960da432a85e717c6195a077c41106320f2422981190fce179c3c9890d17c60ada04ccc010a5a18bc45c8411001e0e8c01780ef079202644ee843b061e3c243ef87e10f8221641738d9d0d52179c34e87590d122d640e4835502ee0fdc1f3813100bd02661e4852d06561adc0bb84590bce1e5c1cc80990da602d4345831911e905de34e87590da900be600862f1172003c1d1817705c600bc60b83c193c602f430085dd0c6e144426483b301461ab453e43b38a220e045f18473056e179c41c883b0c3200fc3ac876d0eea032c17a83bd0e161a2c5d08728805f0ecc171800f0782084c01783e98b960e62017c62f1172003c1d1823f0c6200bc6da417787fe05dc171800f0c5e22e41d18225182e104418389dd08760c3c1e4811908a6179c3f380a30f262f8c1f443ff8656089407689e487ab02442938706860f18042fe89e685c70c1c00783a30c5e22e417185f107fd0c1e00783a30c5e22e418383c10c62084c11f8db5076600be3188cd517e200ba1d9c32b01da0e62171c5f107aa305c31e83b30c5e22e42088225001e0b8a1eac5f1001e0e8c31788b9060e0f041098319047e36d466a802f9aca1b0c01785070c6d0c1e18383d50b46003c31788b907460ffe60b8a1513c618f43c1879d10720fa2183c3d5142a168c007862f11720e8c1128c17082e18f4171c2e313ba0c3c18383e98c6e0ade31282b6860f0e8c42087e91a950b8e60b800f0746112419586b7060e0fec17186370d2a179a076c09101d90f5600783a30c5e22e41ea8177801e18bc45c83a3044a105c29683c7063208fc1cc809109f6052c05a832b13ba05dc78443d5847e105c4f1863d07961e443498380878314b41e043c593c6) (ReplayFast.packedGroup 6 0x1a143b08db501ca03a46088c8e81cb149414e40b9809e00bc02581e502e90286017804b03ca0632027c00f00960e642e58091005e0ccc0768533029a03ac02783d909de17d204cc9df027a2772027c2471eba1784027406b8b7e07e2025c04b146a012c017800f14561bb404c842700d61c0c69989310ec222a45198105111228a2035c02f084e012c0078a2b009236b43b381d516ba15f41f383cb04be01ac0f4811c8133012c0078a2b07a217ec01789db083205a42c78333013228ec2c0817d10c2143c3bb820d016a08240a6409982da00ba046c61f12d9012e00780a10e0600bc04c804b14b20e5455088730dd621743b780b9011a29a205cca59084e05c2050c02f0132109c0ff800f0c4236b4741876716ba1d0c0b981d50afa0ae41ac8edc8133012c05c8941044627aa025c02f001e0e640c787030096039404c86ef005e171405040998b8a2fec376809881cb171452f87030dd202862d880998ec2390a025c18f017200bc00780070c461694025809901ca02840a8884902be145428b85830c3e2a2a050c41f0b4a188c2fd80a10dd2217443088190f26399c319815f0a2e160c30f8a5481cb1c0c52f84270dda1d844548a9b020a22245264099805e012c0c780b9000e003c3818947126a05440af85830c3e211c42e881910ae169431188490dde14dc2fd893d02f21a3404c8937028a039460d4171847e0f2c1ec8bcb1af9012e0c780b9000e16943118171072e063437788471092217442f81250ede1eec0254171801e05c41cb815102d224820c7c0b9005e10a43b3818f03fe36b474184f703aa15f40558558831f02e41cc818d005e38540748767031e303c5b38b690b6232ec2e284170ece10a4111888116ba15f44ee89e1050e0ce40d1843d0eea0fd20c7c0b9073206340178e1501d21d9c4908c0b113232ec35c85c5128506360078170831332e40ea857d057215620bec2ef109105d649d822313c905c649a822313bd03be2f0855b03f102e601783330172168c0078399012214cc076814d01d60f642778f5d0a11004e00981f881d702440098ea0817300bc077862d088602e43b08e5f0ea60ed438488bd01de18b401784430ec21d4c3848e5f076a02e42ff800f097e1ba452c40b981d6003c01780ef0666123c3b080b9149a0c340be416f8122171429980ed029a02a406887bf03e6141424e84c4828b1cac374853718262c62077c02f1a6600bc00780eb028a05bc0778a9d154205e41a68a6881df30641a680ee82df003c01780eb028a05bc5118a1f02f20d34501416f801e00bc07581450dda05bc5128171069a28120b8cd9d10ba1dbc046416f801e00bc0758145005e27c40bc834d13c105164ef841d14b6296452f80a110ba1dd40a2834d149d05163748b8b02630ed41c240ef82d203bc552817514d503be0b4804502a229ba075c8f9005d011e0b48150805f011c0178a2c81331bb42fe872b1b3a0b2c424404b879608fc18d8170805f011c025802f14fa02640a28a72805f011c0178d2914ee16c404c8047009600bc6948dad14e6003c0c785dd14ee057c2fe86331072294437687c7145d012e023802f001e012c396816f0d1a03ac1cc80910b8a03bc38188af026218c42998e2d1c661b2446e814c826303bc45787030b8a024471b8e430a660624364817301da0534262807306e503ae023802f001e0e640988c0301d504c6048818c81d7003c023804b0e5a05bc646885710ba206409887a310be1eec45781310d1a107c2ff872b14a229e453b80eb0a6e137458c83f3047e0aaa0cbc15f145d06262e2809103f207cc0d983dc82df02640238a728097011c53e804b008e0264017800f02de062453e418d830212342e587cd03e606bc1ee413f827e1b4a0c4c047005e34a46d68e831806057c05a875914ee07543738cb90d1629e42fe85370aaa206c3b8891a82df2b7c5828b011a5236b45868aff02be1bb40e5414592721e0453a41318c4629e2075ca5114f21bbc2d28390811b105c11f8d8a808f011c2da8047011a28dc04c8a31005e012c51d839901de03ac51a40ef83020bfc0c4848d090a031c3df404b805e02640258398811b011c04c8a310bfa003c515802f0c46023451d84730a2228ca046c5fd001e28ac6948dad146a057c762881710721d8c5194047811a011c007822d126a0f24077894716121a34375885d0ede1bd409840ef811a08b40078935005e188421a8d291b5a3a0c4a0815f016a1bb4007822d126a104437a80ef01ee10ec49b825b126503be20886f5047e0f1c22987e10f6e1f1c0db82a2811b011c04680ef191a21743b7868d07921bac18c8131847e09ca077c08d028a00bc077813103122a8400780b902dd06260c085bf0a72085424681f503e60fe40638085038905be00785450b621bb438183990b8a02440f985e11b6105761a983eb0b5104c60a2808d005e03bc00781ad036606c4537837308720ce471c8aa10dda0f2420880b916c616a2046c145008e03bc0078a5f191a218c3f483cf0b52134421c82af0caa293a025cdad1d061414694804b0495011e0778099005e003c09885d5011a06042df82ff091a011c06388a10f7e167a046ca9314aa2ffc0468be10a621c244614145801e00bc31080ef013207fc6948e83018e18b43448759070e32e40ea8efb111504c604c800f14aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1bac6ce83c902be0c640254171804a00bc4d28d9d10ba1dbc37589a702aa00fc3178e65032e369a0aac02f004a2f7a0a8c0f113d1050e2ff8150806f39c43c48856804b05c40bb8233006e0aec01283e102a900963b0817702e200dc6998e15023a05d408284cf19ea00940b64037909e05dc2138761108605c40bb8d33046600dc4c98229126900de0b88177084e34cc3b08233088618bc23183e117961d1402b8037023a08a42d6861f06d6050c2c186eb1b6a159c6e14037820a133c01b8cde82ef1d84221817700420ccc02383fd013a119410582d482ef31340b8c84f005d03ae4e0832f080203aa0accf5d0bc208620a1c23f1261009636586c5004905061928e7c81eb0ce4143823f04a60ee45d38a8081db091c1358142806f00dc11f898e819708fc4ed4099888e1a243aa81d908d2178c34b873c80bf0edc6d6815f10d5011e02f8047007e08ac10f8099108a21dc5284099804218bc732823313bd011e01f80991b4e057c3d08d3300be08ac51680ed008d026601f862f0042017c0238e6506663f6c1fd80f5109e09343b0821f069227940bc818f1b320bac0c68098808f017c02380cb1a6604fe1158a7c8197011c0108474808f00fc0108e15008d03266dc803e80bf008402f80c90466264a064c03f004218bc182899280cf0364296829900ce053202fc03f0042017c70a83330ec202741da89a50b56032422e88bc8193008401f857700be38543b08349054a26940658617066602741da84430b5622f438487510ea61acc2f6803f028209ec726828080bf00fc02f8da702be008406489a50f42263c076c6eb1c923672065c3490c5e1c0c60a85d10dd6390a064c03f0042011e6dc8028807f00fc199805f007e0084127811d06620cac00780370192266c4cf89d30196264201fc021049e047401f8171008e267c4e981590042047401b824f1342267c29b89d3133605c409f4047804204744c0824f007e267c4d0899b01da011c4278b5d001e263c4d287951325011e4c0899f006e011c0b689a481db008408e803f02e2093c3178e65133e274c0768159804204740ac89930482003a0acc021023a093c4d08537133604fe4ce86950322269441c8dad102e2be2076c021023a266c127899f13a6264401b80930197267401089970d2a06444d28841130e0aec3f4898f1e820be201fc11d0042032c01f8b5d133626944278d33131e09dc0768980807f008408e862f1cca266c5ec826d007e09dc4308793051e06444ce40cb823a00840658d3302da213c4c0899b131e09dc4d280ed8e422672065c05f0193008408e803701262f6401f89971336263c4c8850d134900fe08e8021007e1d6414783df1e820d1c707405f804200a201bc093132500ae0fa81f7010a08e2010c02f073200840158321027d00ae01780210056017c1208a50805700bc01b834900be00ac53e8e7110c21e4c53a80c914ee1d8c1528a7281930e642e5802f0042017c53a8037005629f473888610f261ddc42f877110ba1dbc37584190646024430080c914c20ef40bc8d8b199e29e411e815f040e18b429c81c503e6220c53981ad020214442648b8909c5032605183990b9600bc0108323012200dc30082050b2e29cc53a819117c606cc0f9815f030a083448984e480bf089401b402b805e008419180cb07310086017884f005e0cc41cc805f006e08141d181590bce00dc210872b027a08942ee82050c6e024430081fd005e14cc076814d02920324539802b0d8e132428880210af629fc2e5863c82b300bc065c5330195017e017884f02b200bc19883990a660d240488037040a0a94076814d016a034c064802b0212005c0bb83dd006e180410282250702305c31b882b00bd05660178331073214cc1a48091006e0a940a680b50d72188c2bb8601040a18f460b83b30c6d05463118472806f00bc198803701c6035c07ec51d0299032e34f87590db100de0178331073214cc048814d01b618bc01b884f106500de0178331073214cc048814d01a6032442785fd016a03b401b828904821adc07e891309ea072c4f880cb0bba281c4fe851108e6282c2e286550f7e116a065c1510bfa00bc0e589f103a211ac2d180a309dd00de0178331073214cc048814d0192213c2fe80ed0d8e042401580cb0bba281c288826f00421d644f8803713fa04f453f84d70b96282201bc34908e600dc1258a0a819717f406581518a2227a2065c9dd062600840a88bdd1b8e0ad4162832d04a620bc065415188760c4c13781190eb227c209fc33101da03f420485330122053406989130512036c21281511086110409f86b50d760b3420582f1006e05641d481f2827f1fe47e7813e83a327c44ef879710c2334c2ef41cb8eb203aa0e4c40f0626352a0a4c3310d42074406d852d03923b4c0a4814d099a24a20e4c6a1025a063406d837e838b16f41ea41b78c2e0b420d3c61710010696194820e8347181439a419b8c0a339a0c8c5fd056d063e34c82de831b0a94109417d86520bea0bac1a5006905ce094833a82e317dc01a41558852139a0a8c425034d051632882e481270d24049413d86920e9208ec1c10a8103ae219847c81cb10c446d40a184020552027c5650321012e20785f2805f0284025802f03ca013c2c740b9889615ca050c04f014208fc017804b03ca013c05c800f0b96) (ReplayFast.packedGroup 6 0x78406680df018903360b381970096003c0668aa6823b003c55b8b07162103be007800900ae17140f9815f01d62a9c54f819b14d9023e007819716521c0c0b3817680d7186c0c085391c7216fc2cc88a10f5a07d40d880de80bb065c00480570c5a01ac04780ef0c3614e42df805c81df065c03581670ab60472047c1670012015c0ff85c5011e1eb435180ef023a1e3c71c82ff015a157208ec00f02f21c0c59481891af901ae0048057023a0604035411d801e06440048057032e059c5948185077e04720c2c00f16521c0c32a81848323003c0048057032e059c2e281f703f206cc0c083bf0e062ca40c88c52832f3a0c00480570eb2022208ec00f15f62aec574896f163a2bd4280811c82ef002402b865502ee166c19a827480bb166402e88a0832309f42f08d7c811318b4331808882ef05dc00784fe8313003c142418582f2252c19a8dec82f3003c1e783cb15c505de007896b12a20c3c4ab4167909e024e04980f78012015c2e188668127024c218800900ae07fc45d862d0caa0c9435b873917921362049c88f0f42024c07b80468127003c2188215111e25844ab896b12f225fc21d809281ef003c2028a5d14962a9c2ec8a90803f103c07b4009801205c400f842d02cd05c60b881770012379c017826d06c6003c53d8143153d05c6004801f02e226620bbc309001105d62e6829e823b0c740ba4009803e0dd4075801f107e0022070c46707362caa066c00f14722a443c08a988013003c023811d003e00241df80cd01c214040258151063a050437581758836114c0ba8d088283003c53640cd823a1bac007811d008e00241df80cd0282003c20d850102a20c740aa8d0908a62bdc0bac5db048905060078009077e011c08e801f0862106c2ab833702e211bc460823d0d160d4c73f8f06819b003c20d801f12ea03344b286eb0c12186c19c84390e161ccc684885706163ac427684490d6e0e3a004c11d0dd6007c0048047023a012c1e480e102a2003c18e841b055a2a1c2038a9f1cde211c1f58d9080130504023811d001205441e4815502bb003c5484155863a1a3405d88f5191905460078a388283003c023811d083625d437586090e662174431876f0fd200244a8813f879208fc0ae4029883618243468acd07e21cda004c01f0d6e07fc21882890aae0c940048171068632fc014800d138a11ba044c62103fe075465c83e709d2022208ec00f154e23ec00f404b801e251200fc01f009604746f38a3c823b012c3ed804b1bce007c3fb813f14be04746f38a50823b04744288a550f6228aa08ec6151bce10c47588e4b02be29642d3811d018504fe0258de70fee007c4ad813f10a2257209fc04b1bce007c4b18415027e25243048403191a02d442e881d1c7220640af897b1cce257a09fc04b1bce007c4b1861508621e847588e4b12ba25ec4af815f0c121ccc09ec5a7023b3c3c0d140cd801e25ac0a089788097007c025800f01990396007813c819b03ac2168215153d012e00f804b01d604fc0a18ad5008d012e025801f06c603aa025c01f0aee04fc08e8143008e110c38c80eb02fe0f6c73c8999175a039415e80cd067e1f940258069124d050e0078a6d0ade0aca0a0c00f0586259209fc00f003e03ac09ec309154d047621881ff01d605fc4cc862907ae0ad416040eb801e2972044cefb046d007e044801f0e5a0d24075811d0ebe219c2e481050e061bac1e48e171a0207bc08a8c60823b03ac30a8fe10a5e24ea075c00f0112007c2028a4b128a0c5c1e481191cde182454f8a91080e2a1a049c3c9062639ba044c0930fb60222049c089003e24e451f86eb0126252c5168287159a21445394093803e024c044c047001e0d2400f884f03ca1cb45948a4b128a2a7c51c8311050e2b34548861f0112160a064c00f0191024e30a84311d62392c53b808982be017e29b85a71199012e0f28e5303ea07c40668088803f007c526804b003e013e0078a4a803f007c02786151fc214bc544404f803e012e1a4804e803f003c553804b003e003c447865d0eb228e454881d5197202ec373868b1aa61ee440c800f1a5236b40498a9e803f012c44786890eb2003c0ea8cb90cca1b9c4a884350c420d240ff8d291d06017c382844d12ca111c00f40c9847e2aca025c349009603243ed802e8193109c0ff8e831b5a1d9c0c4404b809629f2049c15f0c05012e0278047801e29ea017c00f154d00963b380eb07b634b2010c081186100261928289088a3b540a0825900120954166400f8c5e0094010800f005e09040b88e7b13322f7a017c02101260094317813d008e39ec184800f0f4210ac0178b210c4616ac2ea85bb0c6620e442c889d045a29f426b8a76805310c406e8e748043012c0108029019208ac4c940c980520094528404b80520094528822d126900fe490815113b900be10a8bde805300a4012862f005e0084732402f805200946004029805203240128bdf111e00ba014c03f1b3a21743b780290dd608ac08e81c1004a18bc5ef8e651b4e1e840af809f145900fe0148025027d00a6012804b028600a43d0803f17bd00a6012802882870094010804b0a16055415381750f42050c01285ba82eb00940108c0082e30a2422486b7110d05564d28155004208b44a34155804a29f2025c0250c5e00bc4d28155007e05c44c78e651b4e)) (q (ReplayFast.packedGroup 6 0x14c0b342258a4a1f5400140bb816a3a2405d41e38e5a10a42be801483a3214401a41b58bca39420adc15b041e08a40b4824e82b70aec11281d0823f047c17e40ef843a248203ac23d073a078c077862d00ea09940ad81b481df08f431680ef0711078e11e862d073a01d40f182590466165439c4273829639ea12cceb709360e6211ed00f0ce608ce262839883671cac2648579057d065e42781508063273c01841678852298a04bc76b02e9012615b8232804b06cc38883451f0e065a00fc415083e07d200ac01503aa00bc012803516b600d470a823d0216007c18e80970501007e01a8e15047a08a4109869d0092083c45186e7165a007a024c0351c2a088411e4025805e07541398049004a0754017827300920c1c08581670cbd0126183832102a20c1c02482590392042c074876708522e6c18d818918f509663b3805301390126183810b04b2188421a80c51d0e13ac6d680490ece2d745a6805304ba07dc49381eb17850966183810b01d2072412c8320848b09140fa425986161d9c21482a917360a8a064c0c904b10a8e0a882ab03122d540bb8287083a050407582a30f121ed2183cad50612197a139c02f03aa042c70a830703aa00bc70a865e848b08844ed41f7809e03c40cd41c982160722047c23304420762035c06b011d075611c802e802b00bc008804b002a3b9a0e4c28d039207da00ac761002a00ba05dc0bb02b90056008804b002a070412284291086385410d815102ee03ac0a0815d009e0a1c18880bb082e32e40ea8dad06720eec34586e702be360a00ac1c1048a08e410d8014848b00444d48644802b10a4421801102ee075427b8dad139a0054241857504ba249a11cc0110095037644180dc845f08e411e417182e2197c13941718bc61794139832d018a09bc0b8817f048a03cc19a80dd11061714117433584e6187c08e403987ae00e2196c23d1dce09ca115c22d191a08aa17cc70305f10c961e583d304510c8e2228c708643042c062865e84df042c4cc80c483930c8413780bd03910c8605d80b703b1097e26e81a913fe097a11cc223047209341338256844b05941124307861203120cfc54b033d0be61578dec837f10ec14381bf05f10c1653b821d13d50bfe4f3821d14e50bee2598c8285eb111c150888d0f910bce21d82ea85e3111c2e342ef801e0bae302880485cf0a7402342e582ca17a2101c1f90022080a171c6e90c0a1cba009c12f00250aa6194804e837b046c0014107883a361c154408983d23ec2029cdad1c2a109c31087670e82014c044874305c63a047418ced037a0f843d5843f020e1b2c10b40898ece0b8c0048e830112015a171c7670c42004430e8583125a10fc0f683e0807b00f401d8e5285bf169c12740978f420bca03dc33d133205fc094842d00f5017616a809703620ed473d803900b90b3602e8e7a83630ae416640979e5a06c201cc33d001205fc216826d0612015c16086ab036600e41d781f10b8a025a16ac1c1053d0b4633386d8859b0f0c12b402b8b7e00aa165c00f058b105466c42c381b61a84722419f833e209c13442bd8c5614aa007c00f08090aee0078b82855b003c1564019801e0062008c00f00210ae6007856e806b003c01a42b7801e1ea2021c00f00850ad600788528567003c5a142af801e2ca2155c00f17550a9600783be853f003c4a6429d801e1402147c00f0f310a1600789a28503003c4d8427d801e2ab213dc00f136509de0078ada84eb003c5134273801e25aa137c00f12e909a600785b884bf003c290425b801e147a12cc00f15b9095e0078af284ab003c58f4251801e2a7a127c00f13a909360078b0a8497003c5514245801e2c3a11ec00f137d08e60078b108467003c581422f801e2bea116c00f155d08ae0078aea8453003c4da4225801e2bba111c00f15c5087e0078af08433003c4eb4213801e26e2107c00f1319083600789d88407003c4a84201801e2aca0fcc00f159107de0078ac083eb003c55b41e1801e2b120efc00f141907660078a1883a3003c50041cb801e28820e4c00f125d07160078a1c8363003c48f41a3801e2b420d0c00f13a1066e0078a98832f1c0c29f419194fa08744f841798ebe082a09fc6151cba0312080c7fb041903be389883081273974049403187ee00c206fc00f176d033e0078a7b0047008c080800f002203ac0bb8aa708221bac738885d10c61dbc3f4813e808b01cc3ee40238046003c5518b730b9a2a12011c00f019e008c553802301de033c06f85350c56124451d8aa1008a09a453740df96e61734508402381de05e40c8800f1ce2218c3f4885d1032181c3b7860d14722a7c06f800f00320df401140df801e1bac207850114da046413c8d8a8047111c05181970d6e0a2465f81a10046022c06f4197801e0724525419196e606162e6839882f304040bbc00f13dd04063af80f782ea0e62077c00f01de297206fc33101bd03be3af817514a5037e080814c819f003c6d58010819b003c5578ac9108e2b12062c0f700b902b60568a590dd2297a056c6eb11d1023e0c0878f1c7216fc17f84fd172607cc06280cf0f7d01761cc805d02ce002402b81ff0c5a0334047878f1c720bfc20384850aba02b407340cd8b8a078c0f483dd0caa1c5c2cd846d0276392a047c1970012015c2e2805d076a023c07781b1035a) (ReplayFast.packedGroup 6 0xaa404d80cb004200a407b832906660d2407a825d00e213cc4098133027f14941cc40f582a21bac20d8141087a03d2083c2a901ee106c395830b0c3e07942c18e8902be02d408383cb052e0d5c6bb8200820f0d2415740f786920aac30f842703ca056438182af177900a6065832f0559008601f80f70c3e160c19780f7019600fc04d815f00420a0411f82a908363a2405a834f0f721bac7234021865e03dc21380cb069200fc30f8159064a00a408381890041041e07b802901960d2401f8325065e109c30f815906520ccc3bf818903ee3332014c0cb069203dc197802907c103de199864481970ccc0658645065e03ac22f8423007e0ca40ff861f07063a24221876108c63ebc226854f0cb1032e56a80ea813700fc70a802e807f032c3b5832f027e054c146833301d205d4611832f007e032c2ad8da3065e156c3b584cb094a192c199809b0a5e0a6c3f8403f807e0cbc09f8153051a0ccc07480cb0ed6323a065c30b065e04fc0a9803f06661d84322819b02a2078c070802e807f0e6409f8333065e054c074828d02ae1dac2978cb30a2600fc065803502a60ca410d89f68197041c0ab403f82ae1dac07b815702ea1dac197813f02a60a3419980e9065200d410d80cb13be132c4f08253007e14bc14d81b913da067463a8443114d00fe04d8c211b2e00fc60e41758ed602041cc81750069055e0a987a7006a0cbc047818882a71f6c0cd81530fb60aa20a9c13f065e1f6c0a88029074e005209fc13f0fb6057209fc13f006a086c4f3413f820e057209ec53b06f2055c2b54123889603e44a0812304a1043e07c894104a2043c53b81238442089c4f5813f133d043e07c8941021e267c12887db043627aa087c251020f025c1cc40f984a214d431587f50ebe27ac0838a3501f229dc29583330c26110c546878715422964056886d02c60e6444d899e820f09443af810701ee267a083c251102a1fd418240f984a214d46d9825106ea291c187843b0fea27ac14a80f910a22a3207dc6b10dc103e6550860d146a1a341e782c481cf00440174077817a100c027401982ba0544268804e8017004401783330656002c185801905de068a024c13d0fdd0066199800b06160036179804680170944199801904da39941988333003209b407c832b001620cc024800d1171012619382e680170cc4199801904da03e4195830b00160122006c011005e007c646868d10be218c3dd87e90b520032024c0150362007c2af883311723234346885f05961eec006c1a3009238ba005c2090032061c19883d700160dec0a983e90ae1002e00c83d7030e0cac19880fb0dfa111c19e807701ce2ce4006800b021e030415087150d5e0d6c0838870821f17bc2058ebf052619441308731020f1b3448540778dfa111c19e836f00ee041c1d58b5f09c21b3411985611215041e3a484e080ef030403b82a10d5e21c449386cd05620bb448540f9866600641368e650f360e62073c33d02a603e416040e582ca041a066c6db0491030e2e980c2817312d43aa4091873202440f78c9e806310041fb8030812300f41eb83d90732024416640ab86e61232049c279024501fe189804e807b00f4104804a807b01fc01e8093011e13e432f407f807a042c0e5807f012700f41ee407f852a042c07281710126065a01ec141076a213c1ed803d063608b400a841b0dd601fc42e876f04f22e1203fc72d109e08b473880b9019900f61ed884f0ab6042c111803d0156039c01d8f4b00fe089407440e7909e156c0858c7b024a043c0e481331996149473940ab82160f6c427855b044600f40a081e906520aa423d82531a0a02ac63c820702ed02ae085803b1e9601fc0748cc90a4a06f201ec3db109e07a40ff84271ca600f40f28dad0b0600241d88703055e17942f1805719da039c6b58593175e02ac22a840a84470f6c4278188839707a40f7822301bb112c025826f0396002472e84f9054e17942f1808f01e60372111c44b1cf5077e75e823c807305cc01c4197832e197a0e5c44b0189024e148809281331d6404c413f821604fa0aac10b0189025604a801081cb004407240d381a621ea08ec22304ae093474281de8203181430681ca81bf0c64189827c811f2b54085808f02fe0e0c0808171005e05740a8805d02a9023e56a82450216040456a80df011e04743c08221038903be79580ef12710aee33d890a802f007400b8108856f00443b482c6854700440804259889622e211ed00f1fea0c020b3c3e103261c0c157832502b63462094c3d3079e0f0c4db41018e5a005407282d3130903961848b571cf5027e062898480f71edc3ce810080a7014c04f815080a7011c0298011005e003c027830f01ca09b412886051d520ed415c807b053d03960238053002200bc0278e6502ee0394368815c81cb0044017860d009e0c3c00783cf05d634242438250813f014c008802f008e003c0278331011a39940bb860d0856003c0278313079e0bac68482510dce16fc44a88a50282094c24f408d808e0044017826d02520a44128829f0bf218fa029c047001e013c0258e7b130a039418b826d05d60942014c45f005205f4027402982a20a1c075843f0312014c186802f0052211432d815c80530c3420b843f084e012c05d834f0f721dbc3b084630afa0ed414286eb0052027c046815c80a7))) (q (q (ReplayFast.packedGroup 6 0x13c1898e650cbe012c008802f008e01ec0bb8025106601dc45c804f0c1a003c08c80eb085600341e781230f86342203dce650cbe012c0088025008e05dc32a8023048200bc45c88330d1a02f46468319079e23d2012ce7b008e399401280b30caa008c19e83d712e2060c29680a0804b3994008804700f6036c29688cf0d420b0c09687d70cde0bc415086b3004e029c0128022814f0f5c060407b82ee011c0088e65001e002c209802f117218340278287061e046407583d7079e16a40068d090fc2048c373818700f602d413140a18016035405181ab039d027634683190589024601f804a81130c340004083816e02ec0bb408184ce050203ec70302b6064c1578d1880f31c0c0ad81931a3901d63b0878680db025c33e884f00da083410c803504521bac0be8079108a083c17b885d1032181c03a824e80f309ec0d08281012e012c18880f10ec2215203ac229050200d411f8b4500ea025c0004075861a05f413d406d9c2a00d2034c38b05c101960598da700ce0662031cc33079900fe1cc810b009600fc32f405d8ece10a4230403f807e1914427804b007607240748761194d015e11f800080ab015401f80570a6614bc292805d164e066c427876108863a7c025809d07b200540cb815d0312038202ecb27009600d410d80eb109e3f6c0b68151084e08fc0e281d901c209d202ac5330a5e012c292805d00c6089c01a805502aa17140bf80dc80c7012c79680038096000c0aa405d8a6614bc73d40598abe046202bc5330a5e015c025803b06163b3c4c240578a5e1494299804b007600d43d3804a807700ec427831b02a1015600480568087194c35788708077010c01d865f02fe0552021c37517f100ee085865f063e055472e8dad02e100b615380091cf5000e15181711cb900061cc803b000630bc0168d6503b6000201dc003185e00b46b2805500b2348c6b0871d00750006001802d1aca1c9c38e8d5d1ada01f40168d650e3a35b43918d6b0002000c6178d61098608cc0318043010100ee2538d6c8007000c0168d6500d200ec036802d1aca1c8c38e8d6b1f3a35b201dc003005a35940ee8d5c800700b46b280e500ba348c1cc806d095a358403c8003005a35940488075006a351c2698065007635bc38e87471ad901761cc806d095a35840008079005a35940a787230ffe35ac414866b04d21c742a28d6d00ba32143e7406d805a35941cc80830e4635ac6b7871d1ada1c9c6ae80011abe029c69180af1a0e0db42a8809100da0d9c0448575056e115c1f08f490e0605f432488d9039a2db401a8e1f014102be0e3819e810701e41cc802d097901e60168d6501ca024409f8035005a359403c871d1ada0e840e68d2280f3024409f8035005a359439183e11ad60db4034c1d71a0d00062bb802d1aca0e642d78d6f01061c7439187271ada35ac6ae8069012240446a38747006a134c2918003000208446b08065007501a62bb802d1aca1c746b687271aba020c2d783990b4e01e412780350902185c0348d230afe358433b84b105f901a603483a103763b2c07f4083805a35942bb871d0e461c9c6b68d6b1aba404439d407d9ff61cea03cc02d1aca15dc39187271ad6357480880910e75018e1cc807d005a359403c80630afe348c167873a80c701e40318d5f092601f40168d65010608cc39d87230a460b3c0578d6a81cb1c9c6ae4083838201640318d5f00f202046b5802d0e463592040c02d1aca19ac02e854504d22094781849880bb1b6c02e87ce80f300b46b2871d1ad9018e016849300fa11dc261405d85461c12021c523006900b66b78399005a12ec61780430102042c1418d5d0e7612bc6b08525006a17140f385191a4604542c38ccb09e235b2021c399005a14cc01680f5009500b60218c2f073200b42e0800300ba332c08b82b51ac2403c39d405d80c601746b0406380861cec0308d69185e0e6401685cd0006016401d850309a6125c01a80e50ff90176021873b073200b42e0900e80870e6401685c1000212e46af85cd0006018c63d825f00c6049463d403b9ad2140c021402d873200ec6b084b3005a1cec15d8fcf16be01e432a8ea4807700b46af80030926242c041800101ee31ec01d8063025e07bc0f58d5d00ba213c7b783b11e9503de092825e810700b4249890b1abe000c0418ccb01ee046c02540f782160ad2041c3990b8a15dc0318c7b03521ecc3f680651e06351c24a80610a0635a2016c399097212ac6b0802d0106041c61780031996045c15a4083873212e461784ab1ac201642bb84990ffa175c2de80031ad2140c369825b0916048463d402d805a0e6425c8c2f0956174428d8563006a074c683402d873212e461784ab1ac2016400181c10b9603dc0f68d07025600b4025808302961dec78184970a0635a4083c0610e7503de6ae871f0e4a35bc6b68d6b0e8e3e5c36940f58c7235ba072c5d70102096a065c0bd01c9026e31384a0812f0e6401fc3330052012c315803f066600a4025876b014a025c297832f1eb2012c3208615006a01c60878947127a24841728930807f0ccc014804b0ed614bc4034029807e2144010c2a9065e0084143815080430ccc194832f007e032c1a4802100e203d41ec8029020a07dc09a40718052008404d80cb069200fc70a832f020e01c407ac13f17a501c6197803f1c2a) (ReplayFast.packedGroup 6 0x10541f480070896000c025800b1172066c0a0828704a6114c0348dc68003000c025804d002e0064006801b1c7206040888003009e112c025800b1eba00941ee8001175a23c4064401b801e105422580030096002c008801f014638e410a8181022602ac06381af07f2021401481f302960ed42d186c7004a04ec38484530fc21f8c42c87751b2a08aa00cc44b0006012c026800b04720054006801f0022028c5ec821f1c7208540c0820301560fec191801b1eba015a00bc03d0006012c026844b001a39945ec829f02a2005c00c86b700760574227829d191a1a3447a817b10dd0066015803c802f000c025804d089600347328bd902a209b4075829f007a002c02780df003206fc14c80d900ce1a2c00b81b6807b000c0ea402b8006012c026844b001a3994136823917b22ac414f800b005600f42298d090fc2182442c8f070d16057414c80670076005c0d3403d8006012c026844b001a39945ec80628077002c032402b8896399401e86eb00bd0076001804b003a03cc0d680eb00560ce45b881228043002c06b80e30299004e001804b001605340098272800f058423d8232800701bc0bb80030042086c142803b109e001c56a803f03120182037c00300423b3a001c10b000501865a2800080bf09b4075405d812e05b2024c0b101523a72020c6670081000e025865f0006027a019c0ef006900be0ae81510dd621b2016c209114e0b6a014c1f118e6128a00dc1f9061e09da004c5cd03a1001e016801b0886025c3b0878700121cb4014800700963f6c213817701d609440cb80830d7100b6014801b005a261200fc1730021006e026800d80ba01d400f801b005e002c004867d001a002c2a1401f80520024019801b001619f4008802f02e60a7c345810b003d00ce00d803315aa01d2019c04900520acc0dc85d1006634e4098829e8093012402eceab003501263458009005201bc0178009076a006c005810b005200440b9801f808e00cc2e8810f02a2092c3028b91063223d429b8df104be030a006c04701be0944006804e803700a4125819b003e006c039806100121cb438182af005e189c087815101d6181429b805f0792057c5f98da70366057200fc05d00e5006e017800900e634cc00f80290092043c125801b01d5012610c824f006a18d4024407380121cb40148073055e1744019807880e700a40398385019d01ce104802f0016002439682af0e0601cc2218761179e069407688a7020501ce00883dc80c308240058d33009a05341ee81af04120134004872d055e00bc381800b029a01cc0f680d1018e052c69983dd088e091c0058103073e1b1c489834b00c21142039c00b029a052c0f9850500e608ca03ac009005201ba019c03305be0c52017c02f001200a4427806f821e011c0a1824a805f00bc4278010805f00bc02ecd33008d00be014844b002200bc35e805d009a193a02ec23b00de08ec00b826b01ae10c40ff8447001606541af862904861f4414586c705e900be06b800b01c603f2004c04d002a039c004828f005e111c0a2804b00520a8c3448099073201d434e8697046e1afc15083450ea617ac372811f0ba2017419040758db232e40108010809b01541cc4009802a00a42258011054e00244c24029805200541058759005d00a6014804d00ea05dc0018047011a00a403e808100ed0236007865505390206120804e80ef00a403a8177085a02fc0268077082a18b40408035021e00646fd8772810300a403a8177085a02fc02680770c5a1c0472e85a30bf202040f0809d04a9020675482e31bf6037a03ec02900ea05dc026807700fa10ec046407d85ae10b405f801880ef0ed425b829e80eb0134023804d040a00a4008860d053a00f415c8d0900a6018e18c815080a7081473d824100a501360148443012e01d201ec6e9021d00a63968029007218b4093858500c602443a281670c5a20f43a28761012e110c38182af109e397c026803d01da040a031c761012e063c1cc40398ec2025c5e34029805200e4008865500ee082c47186c30d7601f404f861f00c501f601a807d018900e60148039054a02040bb810101d6047409181691a8a0502040c0c5001601f60b7839880730a943968035049e08a410983df0c0a351403e8635130900a639681c1005219541178123010203aa014c72d055e1c0c773804b00160b540e0802907be37b401c8ceb009e0b6416e8dd5198a384a01cc1c104d6005c0ca8b131a32070c69d40298e5a0abc3818ee70096002c16a81c100ee238c01483e500c202841388dd480531c5c38182af07ca381467582b51c062d7c46285910461000e02582a304da029c0148039011e00ec427802f00060a7417581228053012c2168f2d1fb6012c0148f2c814f012c27c8f2d0052012c27c8f2d085a3f6a050c3e505f1025636b80451215018e06c80628017029c05780950656002c29a80a1061602cc7f180f88167087417989dc812b002c3fa80a10666002c3158095032102be1998331145a0cac51f8287001614d43af87f513c6002c3158333066228b4050830b1b6619042958a7d0bf2183c53980f90d1a032a053c7f500150286005875f00160af401a80a1030a002a050cb730015026e264872b0c1607f40b286e910da026c55a407b81721d4a03bc8b711c5009606f81a3061a07d2008c07b008e)) (q (ReplayFast.packedGroup 5 0x10ac0124039801602540a34031802201ec4a785688057007c00580550dad0096012802b0d4d00be00580410726122c011c26b028d0076011801f002200ec02e80390886025c0078055003a00944e0800901d2041463580708047007c04b803100aa00740108023021a01740148011005e3cf4254838507420e7c3348043007600e422187870326002402480ad012623cc0e18d368067010c025402980aa00cc00bc017005100ce0128055003e1b640058097008600ca023c055008d014e2a4839305f9013e00f802c8087010c1cc404d96a204f200dc04d002e006a025c0ef03f5012633287ce808f007c00e400180920002022c1790001002600480008087226c000403f8086000201ec1b5000100ee0528000806f04dc000403195a60002017c52b000100b609c8000805736cc00040299fc20002012c8510001008e776800080431704000401f8ebe000200ec6430001006e3208000803318ec00040178c2a000200ac6110001004e00582fb008a052a008c62b0001003e1ba8000801b0d94000400786f60b24294400382d60ba413f4001800e000c0258001001a1d840988013001e290415981b907c234f2007c0130002001c001804b001a04c40078177002a1adc027884f11920a1c00b8213002208a200bc1770c1a03ac40481408027000c0258eab0019003e001804b1a660032000c001001e011a008c42103fa1cac01b400f8006012c003800b0ec2110c0d2802c801b000402340078002011c00380030096002c0be87611a6619f43a2804f179e05dc03680e7119203ac0b1802f031a06240444007909e000c025804d001a2f6400840018006012c026844b002e000401080110006012c00b80010292112c000800300960134006829d002e00840bb8019082a002c0d88141001e0f7401180eb0b7e007402c801301a601fc0458031000d003e001804b004205dc0a0844b053a002c1208053009e01fc12584530e16082407d87de800f0a2435b83708003005c00c844b0002001c00d801f0896005c0038019001e09643468832801f112c00b80010036000c025804d001a002c088800f07ba05bc035401f889606c4031829d058a18240ae401b8006012c026800d001600440518215030202ac1fd8cbe801f000435b84490006012c026800d000e005c0058e39042a03441fd81df08e20c0c097801b001e242a00dc5cb09dd003e001804b001620b43694007800e112c00b800300960134006811300220a7400c81770c1a06c468482c50dce1a2c1d68398800f112c00b8003009601340068113063222e2000c44b004a013c00b80030096013400680010032006c15c801b001e) (q (ReplayFast.packedGroup 4 0x19fc014868b000a004400d8001003a003c3a68007002a1a64350869d046a0d8421b86e30a8d001e003801f001600a4008803b001e015400684b90cce122c011835c801b001c0218055001e007c014801d0002002c36b86b30042002c009890b05d239341f2816a800f002c00f80550dae1acc0088001003a00a401d800f008600dc00c803d005e014c10b804504ca0ba41ef816a80030154000800680130154003c017003a00ca000c04700420074014800f003e004402a80430016006c0008647031e199416886690d360024726800d0952001c1da801f005200043348647001e015402380210022006c005818f05a21a6c0048e4d0d2e0092006c02d001a0f8c1bb4025808600d4008801f0036002c01085a3003a00ec17f8b7b01f206440b583e3009e1c24171809b13c5002600586d7121600e46b187dc800300a40058011003e006c0238021003a00ec0078055008600fc1f1802b0d5e1acc0138341004a00341fb804d0dba00040a5868b000a09ac04a805b06b9000600f8043003a0f8c09480110036003c02a8f7d010e00c4084812f000200242d982fe8063007c008800f0e9e010c00e83e3001600a4018805102d500c6005818a804b00ac35786b3004e0d04014801f002200fc021801d07c6011c010868b000a01543a680cd0062) (ReplayFast.packedGroup 1 0x7320024021801f00220004005801d0052003c002802d07be1d3c00140058016007c02a86d70d66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30321 : (runProg 6 (evenMask 217) (s30321,get4 s30321 0) p30321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h79 h80 h103 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u52 (R u20 Z2637 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2643 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2648 20) 52) 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30321 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5122,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z6582,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R Z7696 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u20 Z158 20),Z4030,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u52 (R u20 Z1008 20) 52),(R (R (R (R Z5269 u15 15) u36 36) u79 79) u103 103),(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,⟨Z1749,Z6950,Z1749,Z1749⟩,(R u113 Z2713 113)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4518,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1195,Z5719,Z1195,Z1195⟩,⟨Z1978,(R Z7171 u64 64),Z1978,Z1978⟩,(R Z2994 u124 124)⟩,⟨⟨Z498,(R (R Z4904 u15 15) u79 79),Z498,Z498⟩,⟨Z1360,Z6150,Z1360,Z1360⟩,⟨Z2199,(R Z7521 u64 64),Z2199,Z2199⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u16 Z791 16),Z5173,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1510 29),Z6718,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z7761,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z195 1),Z4146,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1115,(R (R Z5296 u15 15) u79 79),Z1115,Z1115⟩,⟨(R Z1813 u103 103),Z6975,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2776 120)⟩,⟨⟨Z366,(R (R Z4751 u15 15) u79 79),Z366,Z366⟩,⟨Z1229,Z5800,Z1229,Z1229⟩,⟨(R (R Z2056 u36 36) u56 56),Z7307,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z533 u15 15),(R (R Z4931 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1396,Z6274,Z1396,Z1396⟩,⟨Z2241,Z7539,Z2241,Z2241⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R (R (R Z5225 u15 15) u36 36) u79 79),Z926,Z926⟩,⟨(R u93 Z1581 93),Z6810,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),Z7830,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z269,(R (R Z4220 u15 15) u79 79),Z269,Z269⟩,⟨Z1135,Z5476,Z1135,Z1135⟩,⟨(R Z1867 u116 116),(R Z7030 u64 64),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u120 Z2874 120)⟩,⟨⟨Z398,(R (R Z4777 u15 15) u79 79),Z398,Z398⟩,⟨(R u93 Z1287 93),Z5998,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z7379,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3207 u125 125)⟩,⟨⟨Z565,(R Z5012 u36 36),Z565,Z565⟩,⟨(R u60 Z1420 60),(R Z6398 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2273,(R Z7563 u64 64),Z2273,Z2273⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z985 u84 84),(R (R Z5247 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1654,(R Z6882 u64 64),Z1654,Z1654⟩,(R u113 Z2519 113)⟩,⟨⟨Z293,Z4336,Z293,Z293⟩,⟨Z1169,Z5601,Z1169,Z1169⟩,⟨Z1943,Z7095,Z1943,Z1943⟩,(R u113 Z2933 113)⟩,⟨⟨Z463,Z4833,Z463,Z463⟩,⟨Z1343,Z6070,Z1343,Z1343⟩,⟨Z2176,Z7503,Z2176,Z2176⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z594,(R (R Z5061 u15 15) u79 79),Z594,Z594⟩,⟨(R (R Z1463 u84 84) u124 124),Z6474,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),(R Z7611 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z683 16),Z5141,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1496 93),(R Z6625 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z7714,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z176,(R (R Z4054 u15 15) u79 79),Z176,Z176⟩,⟨(R u93 Z1070 93),(R (R (R Z5275 u15 15) u36 36) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,Z6955,Z1756,Z1756⟩,(R Z2731 u125 125)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4557 u36 36) u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1199,Z5732,Z1199,Z1199⟩,⟨Z1996,Z7205,Z1996,Z1996⟩,Z2999⟩,⟨⟨Z502,Z4912,Z502,Z502⟩,⟨Z1377,Z6178,Z1377,Z1377⟩,⟨Z2212,Z7526,Z2212,Z2212⟩,Z3376⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨(R u16 Z795 16),(R (R Z5208 u15 15) u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1530 93),Z6765,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z7798,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z221 65),Z4170,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1119,Z5420,Z1119,Z1119⟩,⟨Z1845,Z6984,Z1845,Z1845⟩,Z2787⟩,⟨⟨(R u16 Z370 16),(R Z4758 u36 36),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u120 Z1236 120),Z5845,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 Z2070 120),Z7311,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4957,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1407,Z6354,Z1407,Z1407⟩,⟨Z2246,Z7544,Z2246,Z2246⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),(R (R Z5229 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6818,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),(R Z7848 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,(R (R Z4228 u15 15) u79 79),Z276,Z276⟩,⟨Z1140,Z5501,Z1140,Z1140⟩,⟨(R u45 Z1873 45),Z7082,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u120 Z2881 120)⟩,⟨⟨(R Z403 u80 80),Z4800,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1307,Z6018,Z1307,Z1307⟩,⟨Z2150,Z7490,Z2150,Z2150⟩,(R u127 Z3243 127)⟩,⟨⟨(R u16 Z570 16),(R Z5021 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1426 60),Z6414,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2281,Z7571,Z2281,Z2281⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z992 20),(R (R Z5251 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1658 u80 80),Z6889,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2555 113)⟩,⟨⟨Z297,Z4362,Z297,Z297⟩,⟨Z1173,(R Z5612 u36 36),Z1173,Z1173⟩,⟨Z1960,(R Z7117 u64 64),Z1960,Z1960⟩,(R u60 Z2958 60)⟩,⟨⟨Z478,(R Z4851 u103 103),Z478,Z478⟩,⟨Z1347,(R Z6099 u64 64),Z1347,Z1347⟩,⟨Z2182,Z7508,Z2182,Z2182⟩,Z3306⟩,⟨⟨Z605,(R (R (R Z5065 u15 15) u79 79) u103 103),Z605,Z605⟩,⟨(R u29 Z1471 29),(R Z6490 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R Z7626 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z718 u80 80),(R Z5155 u36 36),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),Z6674,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z7725,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z185,Z4094,Z185,Z185⟩,⟨(R u93 Z1083 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,Z6959,Z1763,Z1763⟩,(R u120 Z2763 120)⟩,⟨⟨Z356,Z4649,Z356,Z356⟩,⟨Z1204,Z5745,Z1204,Z1204⟩,⟨Z2032,Z7219,Z2032,Z2032⟩,Z3041⟩,⟨⟨Z507,(R (R Z4923 u15 15) u79 79),Z507,Z507⟩,⟨Z1388,Z6202,Z1388,Z1388⟩,⟨Z2224,(R Z7530 u64 64),Z2224,Z2224⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5213 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z6795,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2453 16),(R Z7814 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4200 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1124,Z5441,Z1124,Z1124⟩,⟨Z1851,Z7011,Z1851,Z1851⟩,(R u120 Z2817 120)⟩,⟨⟨Z382,(R (R Z4769 u15 15) u79 79),Z382,Z382⟩,⟨(R u120 Z1243 120),Z5962,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2074,Z7316,Z2074,Z2074⟩,(R Z3180 u64 64)⟩,⟨⟨Z547,Z4961,Z547,Z547⟩,⟨Z1411,Z6369,Z1411,Z1411⟩,⟨(R u60 Z2254 60),Z7549,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨Z936,(R (R Z5236 u15 15) u79 79),Z936,Z936⟩,⟨(R u16 Z1623 16),(R Z6828 u64 64),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2511 113)⟩,⟨⟨Z284,(R (R Z4236 u15 15) u79 79),Z284,Z284⟩,⟨Z1145,Z5537,Z1145,Z1145⟩,⟨(R Z1920 u103 103),Z7086,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 (R Z2888 u116 116) 120)⟩,⟨⟨(R u1 Z408 1),Z4808,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,Z6038,Z1328,Z1328⟩,⟨Z2156,Z7494,Z2156,Z2156⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z575,(R Z5031 u103 103),Z575,Z575⟩,⟨(R u60 Z1432 60),Z6434,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2291 u124 124),(R Z7577 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u52 (R u20 Z996 20) 52),(R (R (R Z5258 u15 15) u36 36) u79 79),(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6903,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2612 113)⟩,⟨⟨Z310,(R Z4392 u103 103),Z310,Z310⟩,⟨Z1179,Z5645,Z1179,Z1179⟩,⟨Z1967,(R Z7144 u64 64),Z1967,Z1967⟩,Z2978⟩,⟨⟨Z485,(R Z4868 u103 103),Z485,Z485⟩,⟨Z1352,Z6114,Z1352,Z1352⟩,⟨Z2186,Z7512,Z2186,Z2186⟩,Z3320⟩,⟨⟨(R Z612 u80 80),(R (R Z5071 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),Z6518,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z7660,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z722,Z5160,Z722,Z722⟩,⟨(R u29 Z1506 29),(R Z6698 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),Z7741,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4122 u15 15) u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1107,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1107,Z1107⟩,⟨(R (R Z1789 u36 36) u51 51),Z6966,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,(R u120 Z2772 120)⟩,⟨⟨(R u16 Z361 16),Z4740,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u20 Z1212 20),(R Z5769 u36 36),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2051 u36 36) u56 56),Z7245,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,(R Z3049 u124 124)⟩,⟨⟨Z511,(R (R (R Z4927 u15 15) u36 36) u79 79),Z511,Z511⟩,⟨Z1392,Z6238,Z1392,Z1392⟩,⟨Z2237,Z7535,Z2237,Z2237⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5217 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z6803,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2478,Z7825,Z2478,Z2478⟩⟩,⟨⟨Z262,(R (R Z4212 u15 15) u79 79),Z262,Z262⟩,⟨Z1131,(R Z5464 u36 36),Z1131,Z1131⟩,⟨Z1859,Z7019,Z1859,Z1859⟩,(R u127 Z2831 127)⟩,⟨⟨Z389,(R (R Z4773 u15 15) u79 79),Z389,Z389⟩,⟨(R u29 Z1255 29),Z5982,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z7346,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3195⟩,⟨⟨(R Z561 u79 79),Z4997,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u20 Z1415 20),Z6382,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2264 u36 36),Z7559,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R (R Z5240 u15 15) u79 79),Z980,Z980⟩,⟨Z1643,Z6865,Z1643,Z1643⟩,(R u113 Z2515 113)⟩,⟨⟨Z288,Z4318,Z288,Z288⟩,⟨Z1154,(R Z5561 u103 103),Z1154,Z1154⟩,⟨Z1931,Z7091,Z1931,Z1931⟩,(R u120 (R Z2892 u116 116) 120)⟩,⟨⟨(R u65 Z446 65),Z4824,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z6054,Z1335,Z1335⟩,⟨Z2162,Z7499,Z2162,Z2162⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z580,Z5049,Z580,Z580⟩,⟨Z1445,Z6454,Z1445,Z1445⟩,⟨(R u45 Z2298 45),Z7589,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u52 (R u20 Z1002 20) 52),(R (R Z5262 u15 15) u79 79),(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,⟨(R (R Z1733 u36 36) u50 50),Z6946,(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z325 u15 15),Z4442,(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1187,(R Z5708 u36 36),Z1187,Z1187⟩,⟨Z1973,(R Z7157 u64 64),Z1973,Z1973⟩,Z2990⟩,⟨⟨Z491,Z4884,Z491,Z491⟩,⟨Z1356,Z6126,Z1356,Z1356⟩,⟨Z2193,Z7517,Z2193,Z2193⟩,Z3339⟩,⟨⟨(R Z617 u80 80),Z5110,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),Z6534,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z7679,Z2329,Z2329⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5131,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z6586,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z7702,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z163 u36 36),Z4042,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u52 (R u20 Z1009 20) 52),(R (R (R Z5270 u15 15) u36 36) u79 79),(R u52 (R u20 Z1009 20) 52),(R u52 (R u20 Z1009 20) 52)⟩,⟨Z1751,Z6951,Z1751,Z1751⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z349 u103 103),Z4526,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1196,Z5720,Z1196,Z1196⟩,⟨Z1983,Z7174,Z1983,Z1983⟩,(R Z2995 u124 124)⟩,⟨⟨Z499,Z4906,Z499,Z499⟩,⟨Z1368,Z6154,Z1368,Z1368⟩,⟨Z2204,Z7522,Z2204,Z2204⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u16 Z792 16),Z5176,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1527 93),(R Z6730 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z7778,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z200 1),Z4154,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1116,(R (R Z5298 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1814 u103 103),Z6977,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2778⟩,⟨⟨(R u16 Z367 16),Z4753,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1230,Z5809,Z1230,Z1230⟩,⟨Z2067,Z7308,Z2067,Z2067⟩,(R u60 (R u52 Z3066 52) 60)⟩,⟨⟨(R Z534 u15 15),(R (R Z4932 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1401,Z6278,Z1401,Z1401⟩,⟨Z2242,Z7541,Z2242,Z2242⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R (R Z5226 u15 15) u79 79),Z927,Z927⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6811,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2486 u80 80),(R Z7831 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z270,(R (R (R Z4222 u15 15) u79 79) u103 103),Z270,Z270⟩,⟨Z1137,Z5479,Z1137,Z1137⟩,⟨(R Z1868 u116 116),(R Z7033 u64 64),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u120 Z2875 120)⟩,⟨⟨(R Z400 u80 80),(R (R Z4778 u15 15) u79 79),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),Z6002,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,(R Z7382 u64 64),Z2133,Z2133⟩,(R Z3208 u125 125)⟩,⟨⟨(R u16 Z566 16),(R (R Z5013 u36 36) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6402,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2275,(R Z7565 u64 64),Z2275,Z2275⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5248 u15 15) u36 36) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1655 u80 80),(R Z6883 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2521 113)⟩,⟨⟨Z294,(R Z4338 u103 103),Z294,Z294⟩,⟨Z1170,Z5603,Z1170,Z1170⟩,⟨Z1948,Z7096,Z1948,Z1948⟩,(R u113 Z2934 113)⟩,⟨⟨Z471,Z4836,Z471,Z471⟩,⟨Z1344,Z6082,Z1344,Z1344⟩,⟨Z2177,Z7504,Z2177,Z2177⟩,(R u127 Z3300 127)⟩,⟨⟨Z599,(R (R Z5062 u15 15) u79 79),Z599,Z599⟩,⟨(R (R Z1464 u84 84) u124 124),Z6478,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z7614,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z684 16),Z5142,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6626 u64 64),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2338 45),Z7715,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z178,(R (R Z4056 u15 15) u79 79),Z178,Z178⟩,⟨(R u93 Z1076 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,Z6956,Z1760,Z1760⟩,Z2734⟩,⟨⟨Z353,(R Z4590 u103 103),Z353,Z353⟩,⟨Z1201,Z5733,Z1201,Z1201⟩,⟨Z1999,Z7206,Z1999,Z1999⟩,(R u60 Z3009 60)⟩,⟨⟨Z503,Z4915,Z503,Z503⟩,⟨Z1380,Z6182,Z1380,Z1380⟩,⟨Z2219,Z7527,Z2219,Z2219⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u16 Z796 16),(R (R Z5209 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1531 93),Z6768,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7799,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4194 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1120,Z5425,Z1120,Z1120⟩,⟨Z1846,(R Z6991 u64 64),Z1846,Z1846⟩,(R (R Z2810 u51 51) u56 56)⟩,⟨⟨(R u16 Z371 16),(R Z4760 u103 103),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u120 Z1237 120),Z5935,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2071,Z7312,Z2071,Z2071⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z541,(R Z4958 u103 103),Z541,Z541⟩,⟨Z1408,Z6358,Z1408,Z1408⟩,⟨(R u60 Z2248 60),(R Z7545 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),(R (R Z5230 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1606,Z6821,Z1606,Z1606⟩,(R u113 Z2508 113)⟩,⟨⟨Z277,(R (R Z4230 u15 15) u79 79),Z277,Z277⟩,⟨Z1142,Z5516,Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z7083,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2882 120)⟩,⟨⟨(R Z404 u80 80),Z4802,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1310,Z6022,Z1310,Z1310⟩,⟨Z2151,Z7491,Z2151,Z2151⟩,(R u127 Z3244 127)⟩,⟨⟨(R u16 Z571 16),Z5022,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6418,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2283,Z7573,Z2283,Z2283⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3982 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u52 (R u20 Z993 20) 52),(R (R Z5252 u15 15) u79 79),(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6893,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2556 113)⟩,⟨⟨Z298,Z4370,Z298,Z298⟩,⟨Z1175,Z5620,Z1175,Z1175⟩,⟨Z1962,Z7125,Z1962,Z1962⟩,(R u60 Z2959 60)⟩,⟨⟨Z480,Z4854,Z480,Z480⟩,⟨Z1348,Z6102,Z1348,Z1348⟩,⟨Z2183,Z7509,Z2183,Z2183⟩,(R u120 Z3310 120)⟩,⟨⟨Z606,(R (R Z5066 u15 15) u79 79),Z606,Z606⟩,⟨(R u29 Z1473 29),Z6498,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R Z7629 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z719 u80 80),(R Z5157 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),Z6677,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z7727,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z188 u84 84),Z4096,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1091,(R (R Z5283 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1765,Z6960,Z1765,Z1765⟩,(R u120 Z2764 120)⟩,⟨⟨Z357,Z4666,Z357,Z357⟩,⟨(R u20 Z1206 20),(R (R Z5753 u36 36) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2034,Z7224,Z2034,Z2034⟩,(R u127 Z3042 127)⟩,⟨⟨Z508,(R (R Z4924 u15 15) u79 79),Z508,Z508⟩,⟨Z1389,Z6206,Z1389,Z1389⟩,⟨Z2225,Z7531,Z2225,Z2225⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z6798,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2456 u64 64),(R Z7816 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z244,(R (R Z4202 u15 15) u79 79),Z244,Z244⟩,⟨Z1125,Z5449,Z1125,Z1125⟩,⟨Z1853,(R Z7015 u64 64),Z1853,Z1853⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z383,(R (R Z4770 u15 15) u79 79),Z383,Z383⟩,⟨(R u120 Z1247 120),Z5966,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 Z2075 120),Z7318,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R Z3181 u64 64)⟩,⟨⟨Z548,Z4974,Z548,Z548⟩,⟨Z1412,Z6370,Z1412,Z1412⟩,⟨Z2255,Z7550,Z2255,Z2255⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z941 20),(R (R (R Z5237 u15 15) u36 36) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1628 u64 64),Z6836,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2512 113)⟩,⟨⟨Z285,(R (R Z4246 u15 15) u79 79),Z285,Z285⟩,⟨Z1146,(R Z5542 u36 36),Z1146,Z1146⟩,⟨Z1924,Z7087,Z1924,Z1924⟩,(R u120 (R Z2889 u116 116) 120)⟩,⟨⟨(R u65 Z434 65),Z4815,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z6046,Z1329,Z1329⟩,⟨Z2157,Z7496,Z2157,Z2157⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u16 Z576 16),Z5036,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6438,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R Z2292 u124 124),Z7581,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u52 (R u20 Z998 20) 52),(R (R Z5259 u15 15) u79 79),(R u52 (R u20 Z998 20) 52),(R u52 (R u20 Z998 20) 52)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6918,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z321 u15 15),Z4402,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1180,Z5658,Z1180,Z1180⟩,⟨Z1969,Z7147,Z1969,Z1969⟩,Z2979⟩,⟨⟨Z486,Z4869,Z486,Z486⟩,⟨Z1353,Z6115,Z1353,Z1353⟩,⟨Z2187,Z7513,Z2187,Z2187⟩,Z3323⟩,⟨⟨(R Z613 u80 80),Z5096,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1480 29),Z6521,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2324 109),Z7662,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z788 16),Z5163,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1507 29),(R Z6705 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z7749,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4124 u15 15) u79 79),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1108,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1108,Z1108⟩,⟨Z1799,(R Z6970 u64 64),Z1799,Z1799⟩,(R u120 Z2773 120)⟩,⟨⟨(R u16 Z362 16),Z4742,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u20 Z1213 20),(R Z5774 u36 36),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2052 u36 36),Z7274,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u60 (R u52 Z3054 52) 60)⟩,⟨⟨Z512,(R (R Z4928 u15 15) u79 79),Z512,Z512⟩,⟨Z1393,Z6242,Z1393,Z1393⟩,⟨Z2238,Z7536,Z2238,Z2238⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5220 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z6805 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2482,Z7827,Z2482,Z2482⟩⟩,⟨⟨Z263,(R (R (R Z4214 u15 15) u36 36) u79 79),Z263,Z263⟩,⟨Z1132,(R Z5468 u36 36),Z1132,Z1132⟩,⟨Z1862,(R Z7021 u64 64),Z1862,Z1862⟩,(R u120 Z2868 120)⟩,⟨⟨Z391,(R (R (R Z4774 u15 15) u36 36) u79 79),Z391,Z391⟩,⟨(R u29 Z1260 29),Z5986,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2115 109),Z7350,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3196⟩,⟨⟨Z562,Z5005,Z562,Z562⟩,⟨Z1416,Z6386,Z1416,Z1416⟩,⟨Z2269,(R Z7560 u64 64),Z2269,Z2269⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z982,(R (R Z5241 u15 15) u79 79),Z982,Z982⟩,⟨Z1645,Z6875,Z1645,Z1645⟩,(R u113 Z2516 113)⟩,⟨⟨Z289,Z4326,Z289,Z289⟩,⟨Z1155,Z5579,Z1155,Z1155⟩,⟨Z1936,Z7092,Z1936,Z1936⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z447 65),Z4827,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,Z6058,Z1336,Z1336⟩,⟨Z2166,(R Z7500 u64 64),Z2166,Z2166⟩,(R u127 Z3293 127)⟩,⟨⟨(R u16 Z583 16),(R (R Z5058 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1451,Z6458,Z1451,Z1451⟩,⟨(R u45 Z2301 45),Z7592,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3596⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,⟨(R u52 (R u20 Z1004 20) 52),(R (R Z5263 u15 15) u79 79),(R u52 (R u20 Z1004 20) 52),(R u52 (R u20 Z1004 20) 52)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6947,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u113 Z2617 113)⟩,⟨⟨Z329,Z4462,Z329,Z329⟩,⟨Z1191,(R Z5712 u36 36),Z1191,Z1191⟩,⟨Z1974,Z7165,Z1974,Z1974⟩,Z2991⟩,⟨⟨Z492,Z4887,Z492,Z492⟩,⟨Z1357,Z6130,Z1357,Z1357⟩,⟨Z2196,Z7518,Z2196,Z2196⟩,Z3351⟩,⟨⟨Z618,Z5113,Z618,Z618⟩,⟨(R u93 Z1486 93),Z6550,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z7680,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z671,Z5132,Z671,Z671⟩,⟨(R u93 Z1493 93),Z6610,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z7709,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z172,Z4044,Z172,Z172⟩,⟨Z1042,(R (R (R Z5271 u15 15) u36 36) u79 79),Z1042,Z1042⟩,⟨Z1753,Z6952,Z1753,Z1753⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4530,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1197,Z5723,Z1197,Z1197⟩,⟨Z1984,Z7202,Z1984,Z1984⟩,(R Z2996 u124 124)⟩,⟨⟨Z500,Z4910,Z500,Z500⟩,⟨Z1370,(R Z6166 u64 64),Z1370,Z1370⟩,⟨Z2207,Z7523,Z2207,Z2207⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 Z793 16),Z5181,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1528 93),Z6734,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),Z7789,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4158 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1117,(R (R Z5301 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1815,Z6979,Z1815,Z1815⟩,Z2780⟩,⟨⟨(R u16 Z368 16),Z4754,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u120 Z1231 120),(R Z5830 u103 103),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 Z2068 120),Z7309,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 (R u52 Z3067 52) 60)⟩,⟨⟨Z536,(R (R Z4935 u15 15) u79 79),Z536,Z536⟩,⟨Z1404,Z6350,Z1404,Z1404⟩,⟨Z2243,Z7542,Z2243,Z2243⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,(R (R (R Z5227 u15 15) u79 79) u103 103),Z928,Z928⟩,⟨(R u93 Z1590 93),Z6815,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2487 u80 80),Z7844,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z273,(R (R (R Z4224 u15 15) u79 79) u103 103),Z273,Z273⟩,⟨Z1138,Z5489,Z1138,Z1138⟩,⟨(R Z1869 u116 116),Z7039,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u120 Z2876 120)⟩,⟨⟨(R Z401 u80 80),(R (R Z4779 u15 15) u79 79),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z6010,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z7390,Z2136,Z2136⟩,(R Z3209 u125 125)⟩,⟨⟨Z567,(R Z5015 u36 36),Z567,Z567⟩,⟨(R u60 Z1423 60),Z6406,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2277,Z7567,Z2277,Z2277⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R (R Z5249 u15 15) u79 79),Z988,Z988⟩,⟨(R Z1656 u80 80),Z6887,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2553 113)⟩,⟨⟨Z295,(R Z4340 u103 103),Z295,Z295⟩,⟨Z1171,Z5606,Z1171,Z1171⟩,⟨Z1954,(R Z7106 u64 64),Z1954,Z1954⟩,(R Z2942 u125 125)⟩,⟨⟨Z472,Z4844,Z472,Z472⟩,⟨Z1345,Z6086,Z1345,Z1345⟩,⟨Z2178,Z7505,Z2178,Z2178⟩,(R u120 Z3304 120)⟩,⟨⟨Z600,(R (R (R Z5063 u15 15) u36 36) u79 79),Z600,Z600⟩,⟨(R (R Z1465 u84 84) u124 124),Z6482,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z7615,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z696,Z5143,Z696,Z696⟩,⟨Z1500,(R Z6627 u64 64),Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z7716,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z180,Z4062,Z180,Z180⟩,⟨(R u93 Z1077 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,Z6957,Z1761,Z1761⟩,Z2754⟩,⟨⟨Z354,(R Z4592 u103 103),Z354,Z354⟩,⟨(R u20 Z1202 20),Z5736,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2001,Z7207,Z2001,Z2001⟩,(R u127 Z3037 127)⟩,⟨⟨Z504,Z4916,Z504,Z504⟩,⟨Z1381,Z6186,Z1381,Z1381⟩,⟨Z2222,Z7528,Z2222,Z2222⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u16 Z797 16),(R (R Z5211 u15 15) u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1532 93),Z6793,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7809,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4196 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1121,Z5426,Z1121,Z1121⟩,⟨Z1848,Z6994,Z1848,Z1848⟩,(R (R (R Z2812 u51 51) u56 56) u63 63)⟩,⟨⟨(R u16 Z373 16),Z4762,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1241,Z5954,Z1241,Z1241⟩,⟨(R u120 Z2072 120),Z7313,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3158⟩,⟨⟨Z542,Z4959,Z542,Z542⟩,⟨Z1409,Z6362,Z1409,Z1409⟩,⟨Z2249,Z7547,Z2249,Z2249⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),(R (R Z5233 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u16 Z1612 16),Z6822,(R u16 Z1612 16),(R u16 Z1612 16)⟩,(R u113 Z2509 113)⟩,⟨⟨Z281,(R (R Z4232 u15 15) u79 79),Z281,Z281⟩,⟨Z1143,Z5527,Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z7084,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2886 120)⟩,⟨⟨(R Z405 u80 80),Z4804,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1316,(R Z6026 u64 64),Z1316,Z1316⟩,⟨Z2152,Z7492,Z2152,Z2152⟩,(R u127 Z3255 127)⟩,⟨⟨(R u16 Z572 16),Z5023,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1429 60),Z6422,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2286,Z7575,Z2286,Z2286⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3984 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z994 20),(R (R Z5253 u15 15) u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6896,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2557 113)⟩,⟨⟨Z299,Z4378,Z299,Z299⟩,⟨Z1177,Z5632,Z1177,Z1177⟩,⟨Z1963,(R Z7127 u64 64),Z1963,Z1963⟩,(R u60 Z2962 60)⟩,⟨⟨Z481,(R (R Z4860 u36 36) u103 103),Z481,Z481⟩,⟨Z1349,Z6106,Z1349,Z1349⟩,⟨Z2184,Z7510,Z2184,Z2184⟩,Z3317⟩,⟨⟨Z607,(R (R Z5067 u15 15) u79 79),Z607,Z607⟩,⟨(R u29 Z1474 29),Z6502,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z7640,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z5158,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1504 29),Z6678,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z7730,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z189,Z4100,Z189,Z189⟩,⟨Z1095,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1095,Z1095⟩,⟨(R (R Z1786 u36 36) u51 51),Z6961,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,Z2769⟩,⟨⟨(R u16 Z358 16),Z4733,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u20 Z1207 20),(R Z5756 u36 36),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2039,Z7227,Z2039,Z2039⟩,(R u127 Z3043 127)⟩,⟨⟨Z509,(R (R Z4925 u15 15) u79 79),Z509,Z509⟩,⟨Z1390,Z6214,Z1390,Z1390⟩,⟨Z2235,Z7532,Z2235,Z2235⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5215 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),Z6799,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2466,Z7823,Z2466,Z2466⟩⟩,⟨⟨Z247,(R (R Z4208 u15 15) u79 79),Z247,Z247⟩,⟨Z1127,Z5458,Z1127,Z1127⟩,⟨Z1855,Z7017,Z1855,Z1855⟩,(R u120 Z2820 120)⟩,⟨⟨Z385,(R (R Z4771 u15 15) u79 79),Z385,Z385⟩,⟨(R Z1248 u84 84),Z5974,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u120 Z2076 120),Z7325,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z559 u79 79),Z4986,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1413,Z6371,Z1413,Z1413⟩,⟨(R u60 Z2258 60),(R Z7551 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z962 u51 51),(R (R Z5238 u15 15) u79 79),(R Z962 u51 51),(R Z962 u51 51)⟩,⟨Z1637,(R Z6838 u64 64),Z1637,Z1637⟩,(R u113 Z2513 113)⟩,⟨⟨Z286,(R (R Z4248 u15 15) u79 79),Z286,Z286⟩,⟨Z1147,(R (R Z5543 u36 36) u103 103),Z1147,Z1147⟩,⟨Z1925,Z7088,Z1925,Z1925⟩,(R u120 Z2890 120)⟩,⟨⟨(R u65 Z440 65),(R Z4818 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z6047,Z1330,Z1330⟩,⟨Z2159,Z7497,Z2159,Z2159⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u16 Z577 16),Z5037,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1440,(R Z6446 u64 64),Z1440,Z1440⟩,⟨(R Z2293 u124 124),Z7585,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u52 (R u20 Z999 20) 52),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6919,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z322 u15 15),Z4414,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1181,(R Z5667 u36 36),Z1181,Z1181⟩,⟨Z1971,(R Z7151 u64 64),Z1971,Z1971⟩,Z2982⟩,⟨⟨Z488,Z4871,Z488,Z488⟩,⟨Z1354,Z6118,Z1354,Z1354⟩,⟨Z2188,Z7514,Z2188,Z2188⟩,Z3333⟩,⟨⟨(R Z614 u80 80),Z5097,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1483 29),(R Z6529 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z7664,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z789 16),(R Z5167 u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1508 29),Z6713,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z7750,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z193 u84 84),Z4130,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1111,(R (R Z5292 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1800,Z6971,Z1800,Z1800⟩,(R u120 Z2774 120)⟩,⟨⟨Z363,(R Z4743 u103 103),Z363,Z363⟩,⟨Z1215,(R Z5781 u36 36),Z1215,Z1215⟩,⟨(R (R Z2053 u36 36) u56 56),Z7275,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u60 (R u52 Z3060 52) 60)⟩,⟨⟨Z522,(R (R (R Z4929 u15 15) u79 79) u103 103),Z522,Z522⟩,⟨Z1394,Z6246,Z1394,Z1394⟩,⟨Z2239,Z7537,Z2239,Z2239⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R (R Z5222 u15 15) u79 79),Z883,Z883⟩,⟨(R u29 Z1564 29),Z6806,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2483 u80 80),Z7828,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z267,(R (R (R Z4216 u15 15) u36 36) u79 79),Z267,Z267⟩,⟨Z1133,(R Z5473 u103 103),Z1133,Z1133⟩,⟨(R Z1865 u116 116),Z7027,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u120 Z2869 120)⟩,⟨⟨Z392,(R (R Z4775 u15 15) u79 79),Z392,Z392⟩,⟨(R u93 Z1281 93),Z5990,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R Z7352 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z563 u79 79),Z5006,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1417 60),Z6389,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2270,Z7561,Z2270,Z2270⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z983 u84 84),(R (R Z5242 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1650,Z6876,Z1650,Z1650⟩,(R u113 Z2517 113)⟩,⟨⟨Z290,(R Z4330 u36 36),Z290,Z290⟩,⟨Z1158,Z5593,Z1158,Z1158⟩,⟨Z1937,Z7093,Z1937,Z1937⟩,(R u113 Z2927 113)⟩,⟨⟨Z455,Z4829,Z455,Z455⟩,⟨Z1337,Z6062,Z1337,Z1337⟩,⟨Z2170,Z7501,Z2170,Z2170⟩,(R u127 Z3294 127)⟩,⟨⟨(R u16 Z584 16),(R (R Z5059 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6462,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2302 45),(R Z7604 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,⟨(R u52 (R u20 Z1005 20) 52),(R (R Z5266 u15 15) u79 79),(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,⟨(R (R Z1736 u36 36) u50 50),Z6948,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,Z2681⟩,⟨⟨Z332,Z4470,Z332,Z332⟩,⟨Z1192,(R Z5717 u103 103),Z1192,Z1192⟩,⟨Z1975,(R Z7166 u64 64),Z1975,Z1975⟩,Z2992⟩,⟨⟨Z496,Z4889,Z496,Z496⟩,⟨Z1358,Z6134,Z1358,Z1358⟩,⟨Z2197,Z7519,Z2197,Z2197⟩,Z3352⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5116,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),Z6554,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R Z7684 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z682 16),(R Z5140 u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1494 93),Z6614,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R Z7711 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z174,Z4050,Z174,Z174⟩,⟨(R u29 Z1044 29),(R (R (R Z5272 u15 15) u36 36) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1755,Z6954,Z1755,Z1755⟩,(R u113 Z2720 113)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4546,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1198,(R Z5727 u103 103),Z1198,Z1198⟩,⟨Z1987,Z7203,Z1987,Z1987⟩,(R Z2998 u124 124)⟩,⟨⟨Z501,(R Z4911 u36 36),Z501,Z501⟩,⟨Z1374,Z6170,Z1374,Z1374⟩,⟨Z2209,Z7524,Z2209,Z2209⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u16 Z794 16),Z5185,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1529 93),Z6737,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2393 45),(R Z7793 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u1 Z207 1),Z4168,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1118,(R (R Z5305 u15 15) u79 79),Z1118,Z1118⟩,⟨(R Z1817 u103 103),(R Z6981 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2785⟩,⟨⟨Z369,Z4757,Z369,Z369⟩,⟨Z1235,Z5838,Z1235,Z1235⟩,⟨Z2069,Z7310,Z2069,Z2069⟩,(R u60 (R u52 Z3072 52) 60)⟩,⟨⟨(R Z537 u15 15),Z4955,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1406,Z6351,Z1406,Z1406⟩,⟨(R u60 Z2245 60),Z7543,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),(R (R Z5228 u15 15) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6817 u64 64),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2506 113),Z7846,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,(R (R Z4226 u15 15) u79 79),Z275,Z275⟩,⟨Z1139,Z5494,Z1139,Z1139⟩,⟨(R Z1870 u116 116),Z7054,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u120 Z2880 120)⟩,⟨⟨Z402,(R (R Z4782 u15 15) u79 79),Z402,Z402⟩,⟨Z1304,Z6014,Z1304,Z1304⟩,⟨Z2145,Z7489,Z2145,Z2145⟩,(R u127 Z3242 127)⟩,⟨⟨Z569,(R Z5016 u36 36),Z569,Z569⟩,⟨(R u20 Z1424 20),Z6410,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2279,Z7570,Z2279,Z2279⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z990 20),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1657 u80 80),Z6888,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2554 113)⟩,⟨⟨Z296,Z4352,Z296,Z296⟩,⟨Z1172,(R Z5608 u36 36),Z1172,Z1172⟩,⟨Z1956,Z7110,Z1956,Z1956⟩,Z2946⟩,⟨⟨Z475,Z4850,Z475,Z475⟩,⟨Z1346,(R Z6097 u64 64),Z1346,Z1346⟩,⟨Z2179,Z7507,Z2179,Z2179⟩,(R u120 Z3305 120)⟩,⟨⟨Z601,(R (R Z5064 u15 15) u79 79),Z601,Z601⟩,⟨(R u29 Z1470 29),Z6486,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z7625,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z714,(R Z5152 u36 36),Z714,Z714⟩,⟨(R u29 Z1501 29),Z6634,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z7717 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z182,Z4070,Z182,Z182⟩,⟨(R u93 Z1082 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,(R Z6958 u64 64),Z1762,Z1762⟩,(R u120 Z2762 120)⟩,⟨⟨(R u16 Z355 16),Z4602,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1203,Z5738,Z1203,Z1203⟩,⟨Z2030,Z7208,Z2030,Z2030⟩,(R u127 Z3038 127)⟩,⟨⟨Z506,(R (R Z4922 u15 15) u79 79),Z506,Z506⟩,⟨Z1382,Z6198,Z1382,Z1382⟩,⟨Z2223,Z7529,Z2223,Z2223⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 (R Z798 u15 15) 16),(R (R (R Z5212 u15 15) u36 36) u79 79),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u93 Z1533 93),Z6794,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z7810,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4198 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,Z5438,Z1122,Z1122⟩,⟨Z1849,Z7009,Z1849,Z1849⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z380,Z4763,Z380,Z380⟩,⟨(R u120 Z1242 120),Z5958,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2073 120),Z7315,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z3179 u64 64)⟩,⟨⟨Z546,Z4960,Z546,Z546⟩,⟨Z1410,Z6366,Z1410,Z1410⟩,⟨(R u60 Z2252 60),Z7548,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨Z934,(R (R Z5235 u15 15) u79 79),Z934,Z934⟩,⟨(R u16 Z1614 16),Z6826,(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u113 Z2510 113)⟩,⟨⟨Z282,(R (R Z4234 u15 15) u79 79),Z282,Z282⟩,⟨Z1144,Z5536,Z1144,Z1144⟩,⟨(R u109 Z1917 109),Z7085,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 (R Z2887 u116 116) 120)⟩,⟨⟨Z406,(R Z4805 u103 103),Z406,Z406⟩,⟨Z1323,Z6030,Z1323,Z1323⟩,⟨Z2154,Z7493,Z2154,Z2154⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z574,(R Z5030 u103 103),Z574,Z574⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6430,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R Z2289 u124 124),Z7576,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3990,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z995 20),(R (R Z5256 u15 15) u79 79),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6900 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113)⟩,⟨⟨Z300,(R Z4390 u103 103),Z300,Z300⟩,⟨Z1178,Z5633,Z1178,Z1178⟩,⟨Z1966,Z7138,Z1966,Z1966⟩,Z2965⟩,⟨⟨Z483,(R Z4863 u36 36),Z483,Z483⟩,⟨Z1351,Z6113,Z1351,Z1351⟩,⟨Z2185,(R Z7511 u64 64),Z2185,Z2185⟩,Z3319⟩,⟨⟨Z611,(R (R Z5068 u15 15) u79 79),Z611,Z611⟩,⟨(R u29 Z1475 29),Z6514,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R Z7642 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z721 u80 80),Z5159,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z6682,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),(R Z7731 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z190 u84 84),Z4114,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1102,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1102,Z1102⟩,⟨(R (R Z1788 u36 36) u51 51),Z6963,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R u120 Z2771 120)⟩,⟨⟨Z360,(R (R Z4734 u15 15) u79 79),Z360,Z360⟩,⟨Z1209,(R (R Z5762 u36 36) u103 103),Z1209,Z1209⟩,⟨Z2045,Z7235,Z2045,Z2045⟩,(R u127 Z3044 127)⟩,⟨⟨Z510,(R (R Z4926 u15 15) u79 79),Z510,Z510⟩,⟨Z1391,Z6222,Z1391,Z1391⟩,⟨Z2236,Z7534,Z2236,Z2236⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5216 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1552,Z6801,Z1552,Z1552⟩,⟨Z2472,Z7824,Z2472,Z2472⟩⟩,⟨⟨Z261,(R (R Z4210 u15 15) u79 79),Z261,Z261⟩,⟨Z1128,Z5459,Z1128,Z1128⟩,⟨Z1857,Z7018,Z1857,Z1857⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z386,(R (R Z4772 u15 15) u79 79),Z386,Z386⟩,⟨Z1254,Z5978,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z7340,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3183⟩,⟨⟨(R Z560 u79 79),Z4991,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1414,Z6374,Z1414,Z1414⟩,⟨(R u60 Z2261 60),Z7558,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R (R (R Z5239 u15 15) u79 79) u103 103),Z979,Z979⟩,⟨Z1639,(R Z6862 u64 64),Z1639,Z1639⟩,(R u113 Z2514 113)⟩,⟨⟨Z287,Z4314,Z287,Z287⟩,⟨Z1148,Z5554,Z1148,Z1148⟩,⟨Z1930,Z7090,Z1930,Z1930⟩,(R u120 (R Z2891 u116 116) 120)⟩,⟨⟨(R u65 Z441 65),Z4821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1333,Z6050,Z1333,Z1333⟩,⟨Z2160,Z7498,Z2160,Z2160⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u16 Z578 16),Z5042,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1442,Z6450,Z1442,Z1442⟩,⟨(R Z2294 u124 124),(R Z7587 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1001 20),(R (R Z5261 u15 15) u79 79),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1712,Z6925,Z1712,Z1712⟩,(R u113 Z2615 113)⟩,⟨⟨Z323,Z4426,Z323,Z323⟩,⟨Z1186,Z5675,Z1186,Z1186⟩,⟨Z1972,Z7154,Z1972,Z1972⟩,Z2989⟩,⟨⟨Z489,(R Z4877 u103 103),Z489,Z489⟩,⟨Z1355,Z6122,Z1355,Z1355⟩,⟨Z2189,Z7515,Z2189,Z2189⟩,Z3337⟩,⟨⟨(R Z616 u80 80),(R Z5107 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),(R Z6531 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7666 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 Z790 16),Z5172,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1509 29),Z6717,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z7751,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z4134,Z194,Z194⟩,⟨Z1114,(R (R Z5293 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z1812 u103 103),Z6974,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2775 120)⟩,⟨⟨(R u16 Z364 16),Z4746,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u20 Z1218 20),Z5797,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R Z2055 u36 36) u56 56),Z7285,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z528,(R (R Z4930 u15 15) u79 79),Z528,Z528⟩,⟨Z1395,Z6258,Z1395,Z1395⟩,⟨Z2240,(R Z7538 u64 64),Z2240,Z2240⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z894 20),(R (R Z5224 u15 15) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1580 93),Z6807,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2484 u80 80),(R Z7829 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z268,(R (R Z4218 u15 15) u79 79),Z268,Z268⟩,⟨Z1134,Z5475,Z1134,Z1134⟩,⟨Z1866,Z7029,Z1866,Z1866⟩,(R u120 Z2870 120)⟩,⟨⟨Z395,(R (R (R Z4776 u15 15) u79 79) u103 103),Z395,Z395⟩,⟨(R u93 Z1286 93),Z5994,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z7355,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3206 u125 125)⟩,⟨⟨(R Z564 u79 79),Z5007,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u20 Z1418 20),Z6390,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2272,Z7562,Z2272,Z2272⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z984 u84 84),(R (R Z5245 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1653 u80 80),(R Z6880 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2518 113)⟩,⟨⟨Z291,Z4334,Z291,Z291⟩,⟨Z1167,Z5599,Z1167,Z1167⟩,⟨Z1940,(R Z7094 u64 64),Z1940,Z1940⟩,(R u113 Z2928 113)⟩,⟨⟨Z459,Z4831,Z459,Z459⟩,⟨Z1341,Z6066,Z1341,Z1341⟩,⟨Z2175,Z7502,Z2175,Z2175⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z593,(R (R Z5060 u15 15) u79 79),Z593,Z593⟩,⟨(R Z1462 u124 124),Z6466,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2303 45),Z7607,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4020 u103 103),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u52 (R u20 Z1007 20) 52),(R (R (R Z5268 u15 15) u36 36) u79 79),(R u52 (R u20 Z1007 20) 52),(R u52 (R u20 Z1007 20) 52)⟩,⟨(R Z1737 u50 50),Z6949,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z347 u79 79),(R Z4514 u36 36),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1193,Z5718,Z1193,Z1193⟩,⟨Z1976,(R Z7169 u64 64),Z1976,Z1976⟩,(R Z2993 u124 124)⟩,⟨⟨Z497,Z4896,Z497,Z497⟩,⟨Z1359,Z6138,Z1359,Z1359⟩,⟨Z2198,Z7520,Z2198,Z2198⟩,Z3355⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5117 u36 36),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),Z6570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z7687 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30321 ok30321)
