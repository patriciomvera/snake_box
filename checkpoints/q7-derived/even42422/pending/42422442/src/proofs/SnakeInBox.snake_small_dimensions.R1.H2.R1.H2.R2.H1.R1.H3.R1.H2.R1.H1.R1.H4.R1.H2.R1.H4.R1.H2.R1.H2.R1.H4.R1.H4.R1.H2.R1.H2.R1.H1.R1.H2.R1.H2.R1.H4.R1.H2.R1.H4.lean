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
private def s34041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986913337) (lf 57349) (lf 57349)) (node (lf 532505) (lf 1008889885857701912) (lf 532505) (lf 532505)) (node (lf 8389107757) (lf 7379562419573154644020) (lf 8389107757) (lf 8389107757)) (node (lf 135804116066455) (lf 9002839851673342902292) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 4899086345) (lf 3244301) (lf 4899086345) (lf 4899086345)) (node (lf 11745452171) (lf 1008911876090232867) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 8265105231896812109908) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305037) (lf 7674674287159932289060) (lf 15101305037) (lf 15101305037))) (node (node (lf 95667109314694) (lf 3162439) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362477585) (lf 8264916043329066860560) (lf 4362477585) (lf 4362477585)) (node (lf 13758980235) (lf 7969876220142187741192) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 8707800042780114944038) (lf 16443613413) (lf 16443613413))) (node (node (lf 1677910035) (lf 3482023) (lf 1677910035) (lf 1677910035)) (node (lf 101717107957911) (lf 7527136356769936703512) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027399313) (lf 6051207674188580175886) (lf 14027399313) (lf 14027399313)) (node (lf 1958063) (lf 1153051259327840312) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1597579) (lf 14020088513050138345532) (lf 1597579) (lf 1597579)) (node (lf 6778429477) (lf 1135001675037114412) (lf 6778429477) (lf 6778429477)) (node (lf 516143) (lf 7379562420672666271798) (lf 516143) (lf 516143)) (node (lf 5973401625) (lf 1153011674626949142) (lf 5973401625) (lf 5973401625))) (node (node (lf 1138699) (lf 3227943) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 112155421147203) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 6051171642093026263048) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321431) (lf 8560181053094384680996) (lf 15101321431) (lf 15101321431))) (node (node (lf 97316511015053) (lf 3408207) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282405043) (lf 7896017190651223769104) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 1153040260990173192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927463) (lf 7969822198936891752496) (lf 16040927463) (lf 16040927463))) (node (node (lf 963870386017198226) (lf 3383707) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653868811560468630) (lf 7896161310237346398232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610195) (lf 7305658328797149446158) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248919729) (lf 1153040265016705092) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 13221568645) (lf 140753998954686) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652258) (lf 107214463942708) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1153027620231151800) (lf 9298059838636526469184) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709622493385) (lf 8560226081394077073430) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 9731940491) (lf 3506479) (lf 9731940491) (lf 9731940491)) (node (lf 26941189316623) (lf 963886874261880899) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 8560027915313891016712) (lf 57729796874249) (lf 57729796874249)) (node (lf 1153045214430691536) (lf 9002983975657512042532) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 3422740499) (lf 3424599) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593222676) (lf 8265006115321614434320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028331806791) (lf 6493992581253686394892) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 9002983982254581809200) (lf 7449976939) (lf 7449976939))) (node (node (lf 5972893717) (lf 900799095143424016) (lf 5972893717) (lf 5972893717)) (node (lf 4362543129) (lf 864785691690139692) (lf 4362543129) (lf 4362543129)) (node (lf 121510599237781) (lf 1153029266276384782) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880275) (lf 8707836094666878156880) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 7046832165) (lf 900825483422752832) (lf 7046832165) (lf 7046832165)) (node (lf 97926681115943860034904130) (lf 918844280381472840) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12765696389844770111562) (lf 9002758795676143108132) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1140973579) (lf 3473723) (lf 1140973579) (lf 1140973579)) (node (lf 131403384938639) (lf 7084234350616960499728) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 7674638242969750470664) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925283) (lf 7305703377987562766374) (lf 1925283) (lf 1925283))) (node (node (lf 10268876947) (lf 3440993) (lf 10268876947) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 8265096187314162008080) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535388905489) (lf 8707691942095406694412) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980484325) (lf 7969885253729721565240) (lf 16980484325) (lf 16980484325))) (node (node (lf 972861642219094152) (lf 1134986279256612880) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 417835) (lf 7527136368864564609070) (lf 417835) (lf 417835)) (node (lf 65426915254295) (lf 9003074035555431710734) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513849524) (lf 1153051262549065832) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7852597337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 794689) (lf 819749701120606252) (lf 794689) (lf 794689)) (node (lf 16980123837) (lf 7896071253637961613364) (lf 16980123837) (lf 16980123837)) (node (lf 9076770979996205891734) (lf 6125057705276382412822) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 110510650499207) (lf 3195157) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131685) (lf 1135012670153392192) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 792711607997562894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980353237) (lf 8781478931584518651940) (lf 16980353237) (lf 16980353237))) (node (node (lf 44531361898505) (lf 3293511) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751783057) (lf 7527055287578597376016) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535388921925) (lf 7674737322161552801800) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547813) (lf 9002983976757023670310) (lf 16443547813) (lf 16443547813))) (node (node (lf 5838659591) (lf 3424633) (lf 5838659591) (lf 5838659591)) (node (lf 135802505339063) (lf 8265006119719660945432) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 6789140487533087719438) (lf 5839167571) (lf 5839167571)) (node (lf 16040960209) (lf 7674737355146901635140) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 1089541) (lf 1153060609204256988) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 864786790463569966) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 8265006136212335362102) (lf 12819292335) (lf 12819292335)) (node (lf 5973385289) (lf 9002803823975835500566) (lf 5973385289) (lf 5973385289))) (node (node (lf 9597722763) (lf 3375401) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 1008918477656555596) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 8707502788712033533960) (lf 44535120453641) (lf 44535120453641)) (node (lf 6510338137) (lf 9076689887159191650340) (lf 6510338137) (lf 6510338137))) (node (node (lf 114910844559503) (lf 3211601) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308953267) (lf 7379517363785671557136) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 1153049057083326472) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 1153022671488221232) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 878285499884830736) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 7084333445201925619756) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327403610133) (lf 8781397854696597929998) (lf 64327403610133) (lf 64327403610133)) (node (lf 15638077617) (lf 8560226107782356140102) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 11074183301) (lf 17249050849) (lf 11074183301) (lf 11074183301)) (node (lf 3288653861) (lf 1008905279020490804) (lf 3288653861) (lf 3288653861)) (node (lf 1597507) (lf 8265060184905422045248) (lf 1597507) (lf 1597507)) (node (lf 1008925627905638600) (lf 1153040261929697302) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 13758472331) (lf 3424565) (lf 13758472331) (lf 13758472331)) (node (lf 91276186993368266130636814) (lf 1135023665269669972) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125765) (lf 1153011673687425032) (lf 119310502125765) (lf 119310502125765)) (node (lf 106994141370981130044981282) (lf 8781695104366632828964) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013723795) (lf 3211609) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 7822320286348798918672) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364644900102929465414) (lf 7674584201973245181964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 1153049059767681072) (lf 16040943819) (lf 16040943819))) (node (node (lf 84628054252196339615170568) (lf 918823943845543952) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288719513) (lf 9298023798844391161900) (lf 106115288719513) (lf 106115288719513)) (node (lf 134705007206597) (lf 9002902898769591320590) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566579) (lf 8781713142954398154832) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 3825606665) (lf 918839882200670272) (lf 3825606665) (lf 3825606665)) (node (lf 97926681115943859833552900) (lf 8265096218100487585864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827027) (lf 7231916400593078714404) (lf 1827027) (lf 1827027))) (node (node (lf 3154239499) (lf 3375425) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959783715651726) (lf 7822104113566684741648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262142083443769540) (lf 1153018270757289992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876069) (lf 9002803832771928522790) (lf 1876069) (lf 1876069))) (node (node (lf 14295408787) (lf 3162467) (lf 14295408787) (lf 14295408787)) (node (lf 31339772796951) (lf 9298167898639304491024) (lf 31339772796951) (lf 31339772796951)) (node (lf 12396576851988690042896) (lf 1153030365653811212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484269) (lf 1153030368606601272) (lf 16980484269) (lf 16980484269))) (node (node (lf 972878684850651272) (lf 819738699561877528) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548467) (lf 8265006131814288850990) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215151174) (lf 6051207677487115059220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1153052362329145452) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335429) (lf 1693418338862825528) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 878307491996762156) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 900818886755680308) (lf 1548461) (lf 1548461)) (node (lf 53332287348821) (lf 7305649325995941199894) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110511187370117) (lf 3424537) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 109956397858851) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789314) (lf 140747555692566) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2072797) (lf 7305793448880598712356) (lf 2072797) (lf 2072797))) (node (node (lf 44531361882121) (lf 3490121) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460909) (lf 8264925050528321617936) (lf 12953460909) (lf 12953460909)) (node (lf 44535388872717) (lf 1153030365385375752) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 9003056034351061729318) (lf 7449944167) (lf 7449944167))) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 7822320290746845429784) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309199059) (lf 7969732108252646506510) (lf 16309199059) (lf 16309199059)) (node (lf 16040927409) (lf 1153030369411907652) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 1409392645) (lf 1139544861982818492) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682161262724) (lf 1008901980485607470) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362543153) (lf 8265096208204882935862) (lf 4362543153) (lf 4362543153)) (node (lf 5973286937) (lf 8781478923887937257494) (lf 5973286937) (lf 5973286937))) (node (node (lf 13624270987) (lf 3391789) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 117653516173347) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852101) (lf 7969660047360073564168) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345490641) (lf 8707800041680603316260) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 114910844559497) (lf 3342675) (lf 114910844559497) (lf 114910844559497)) (node (lf 29140480991253) (lf 7896026197850478526480) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 1153052355618258952) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 9002893910262034235440) (lf 16577781927) (lf 16577781927))) (node (node (lf 48929945346069) (lf 878297594512916496) (lf 48929945346069) (lf 48929945346069)) (node (lf 466999) (lf 7527082324569524437036) (lf 466999) (lf 466999)) (node (lf 102762089264516544363790356) (lf 9002803819577788989454) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1071986469257216176) (lf 8707836089169320017990) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1543577607) (lf 17248821441) (lf 1543577607) (lf 1543577607)) (node (lf 3825606695) (lf 864791194952532022) (lf 3825606695) (lf 3825606695)) (node (lf 680003) (lf 1008911876090347584) (lf 680003) (lf 680003)) (node (lf 1008925627771322520) (lf 6789149506826970382372) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 11611021453) (lf 3408183) (lf 11611021453) (lf 11611021453)) (node (lf 131403519221931) (lf 1135024762163740739) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035271) (lf 7969741112153366380552) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876163) (lf 8781713118765142343716) (lf 1876163) (lf 1876163))) (node (node (lf 46730922074131) (lf 3391835) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973625493) (lf 7822338300747308433424) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 8781388846397831544844) (lf 1712209) (lf 1712209)) (node (lf 68726792478765) (lf 7305793459875714990136) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 101715094462601) (lf 107212048023568) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 1008900880974069804) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8117540287063797563540) (lf 8707800029585975410702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 1153055658985029712) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11208417415) (lf 3178761) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786177097736) (lf 107215269249088) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 125908377247941) (lf 7896161338824648720460) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810525) (lf 8560081973902582349860) (lf 1810525) (lf 1810525))) (node (node (lf 81605370723237347941498886) (lf 3522881) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416622125) (lf 6420241635954756255760) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443769480) (lf 7969822176946659196936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693637) (lf 9002839861568947552294) (lf 7315693637) (lf 7315693637))) (node (node (lf 14295441557) (lf 3178861) (lf 14295441557) (lf 14295441557)) (node (lf 65424633258007) (lf 783709903281045528) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709085556937) (lf 8560262104693537964044) (lf 123709085556937) (lf 123709085556937)) (node (lf 61030076637231) (lf 8560262128882793775160) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14765162636) (lf 878307490654584856) (lf 14765162636) (lf 14765162636)) (node (lf 1466539) (lf 1008901980485697582) (lf 1466539) (lf 1466539)) (node (lf 119311441748167) (lf 7305649324896429572116) (lf 119311441748167) (lf 119311441748167)) (lf 16577880247)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 954857684640227372) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 1008905279020580916) (lf 4362592303) (lf 4362592303)) (node (lf 53332287348809) (lf 8707601875600417259542) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 900799099506311300) (lf 3473695) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651596) (lf 1008916274136809539) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 1098992666543030352) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 794719) (lf 9002893903664964468772) (lf 794719) (lf 794719))) (node (node (lf 3288473609) (lf 3457357) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 7379508356586416799760) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 9002947931467330224136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927751) (lf 1153052357631524902) (lf 7449927751) (lf 7449927751))) (node (node (lf 118209782145171) (lf 3441021) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 8265060162915189489688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 9002749776382260445198) (lf 16309182611) (lf 16309182611)) (node (lf 17248919785) (lf 1153035866970128452) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 4630814725) (lf 16577847519) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 864790088998453300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 900825483825446976) (lf 141300197728441) (lf 141300197728441)) (node (lf 119311441764505) (lf 7674737329858134196246) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 42334217707533) (lf 3522861) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 123158389325902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 6125057697579801018376) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013431976714764496) (lf 1153035864822644772) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 936845489248256136) (lf 3473749) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593337380) (lf 7527136352371890192400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 1152999579327774732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860233) (lf 8560181059691454447664) (lf 860233) (lf 860233))) (node (node (lf 48929945346057) (lf 864770297587589136) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639449) (lf 7084369473998944649260) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 1153022669206519822) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 9003074066341757288518) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617368583) (lf 17248821441) (lf 2617368583) (lf 2617368583)) (node (lf 7046897703) (lf 1008906378532118582) (lf 7046897703) (lf 7046897703)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (node (lf 778323) (lf 7969741127546529169444) (lf 778323) (lf 778323))) (node (node (lf 13758472325) (lf 3522871) (lf 13758472325) (lf 13758472325)) (node (lf 96218744414351) (lf 6346364587667236257808) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 1153012773199069192) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892547) (lf 1153052357497307172) (lf 1892547) (lf 1892547))) (node (node (lf 10182836929063844724740) (lf 3539291) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 963849490866487312) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750412361) (lf 7674593209172499939340) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484331) (lf 8707746009480191049784) (lf 16980484331) (lf 16980484331))) (node (node (lf 119307280490633) (lf 1008895936393117712) (lf 119307280490633) (lf 119307280490633)) (node (lf 499763) (lf 7084360467899201519662) (lf 499763) (lf 499763)) (node (lf 9003002018649834291348) (lf 9002983963562884136974) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461493) (lf 9003074076237361938520) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1122313) (lf 3326217) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 963875879145439267) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 9298167931624653324364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820749) (lf 9076590807967389319204) (lf 6241820749) (lf 6241820749))) (node (node (lf 79174434898054) (lf 3227973) (lf 79174434898054) (lf 79174434898054)) (node (lf 35737416622097) (lf 7527046280379342618640) (lf 35737416622097) (lf 35737416622097)) (node (lf 7181279307) (lf 9002839845076273135624) (lf 7181279307) (lf 7181279307)) (node (lf 15906709733) (lf 9002893904764476096550) (lf 15906709733) (lf 15906709733))) (node (node (lf 14295408773) (lf 3244399) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855638) (lf 8264952076524132401176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 9003074034455920082956) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958123) (lf 9003056044246666379320) (lf 1958123) (lf 1958123))) (node (node (lf 188431) (lf 954846689523949592) (lf 188431) (lf 188431)) (node (lf 4362575917) (lf 9298167915131978907694) (lf 4362575917) (lf 4362575917)) (node (lf 119311441649815) (lf 8707655917696434176020) (lf 119311441649815) (lf 119311441649815)) (lf 16577650871))))) (node (node (node (node (node (lf 90117) (lf 7986815065) (lf 90117) (lf 90117)) (node (lf 794649) (lf 1008913529116033048) (lf 794649) (lf 794649)) (node (lf 12953559221) (lf 7527136372163099492404) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061571270) (lf 8560262109091584475156) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 4899151881) (lf 3162383) (lf 4899151881) (lf 4899151881)) (node (lf 15772016811) (lf 1008911880586788928) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821735768226848834) (lf 9298167936022699835476) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980386013) (lf 7969822192339821985828) (lf 16980386013) (lf 16980386013))) (node (node (lf 1187857) (lf 3211591) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 6641611572038928285712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15772246155) (lf 8560172030501967134728) (lf 15772246155) (lf 15772246155)) (node (lf 15906676933) (lf 8781587019075087368230) (lf 15906676933) (lf 15906676933))) (node (node (lf 1677910023) (lf 3252619) (lf 1677910023) (lf 1677910023)) (node (lf 135802102669491) (lf 864774696573861912) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206673) (lf 6789077437138304417806) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 9003083065844430651448) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335443) (lf 114852565098911132447113276) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 1135001672419401772) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575607) (lf 7527136373262611120182) (lf 12953575607) (lf 12953575607)) (node (lf 53332287332425) (lf 7969741119849947774998) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1006739467) (lf 3260711) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 112163272900684) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 6124958618387998687240) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843423) (lf 8707755005684329529380) (lf 1843423) (lf 1843423))) (node (node (lf 114908697059469) (lf 3440975) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148170899) (lf 8264952072126085890064) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 8707908112678497615880) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577798375) (lf 8560118009296671146032) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026202252887867526) (lf 94568939282476) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 8265096191712208519192) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 7674593210272011567118) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906513073) (lf 1153049061109858372) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 10000375941) (lf 140753462083774) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 954862087988478004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231151792) (lf 918839882334961728) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123709622493337) (lf 8560262110191096102934) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 95117487743115) (lf 3309873) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060967) (lf 963886881576763476) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745161) (lf 8707601867903835865096) (lf 57730333745161) (lf 57730333745161)) (node (lf 843877) (lf 9076770951952484466724) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 9298023783451228373008) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523106831) (lf 6789140486433576091660) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 9076770958549554233392) (lf 16040960235) (lf 16040960235))) (node (node (lf 3825410057) (lf 900809545336029200) (lf 3825410057) (lf 3825410057)) (node (lf 466969) (lf 7822284272944942678060) (lf 466969) (lf 466969)) (node (lf 134704738771141) (lf 7674737325460087685134) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 9002983999846767853648) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 9597689991) (lf 3260675) (lf 9597689991) (lf 9597689991)) (node (lf 3825508361) (lf 900827140743299136) (lf 3825508361) (lf 3825508361)) (node (lf 97926090784102505085681668) (lf 8265060189303468556360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827037) (lf 9076545771971115532324) (lf 1827037) (lf 1827037))) (node (node (lf 3154255887) (lf 3506491) (lf 3154255887) (lf 3154255887)) (node (lf 7010555477762724118670) (lf 7379382255796850196496) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311039013001) (lf 7969786148149640167432) (lf 119311039013001) (lf 119311039013001)) (node (lf 1990851) (lf 7674638259462424887334) (lf 1990851) (lf 1990851))) (node (node (lf 99516071190675) (lf 3473761) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 9298113855443775946768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 1153022669072302092) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 8560181064089500958776) (lf 15906676941) (lf 15906676941))) (node (node (lf 972878684850667668) (lf 1135014318145765392) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1007667) (lf 864786791201767470) (lf 1007667) (lf 1007667)) (node (lf 47834326425623) (lf 1153051256509267982) (lf 47834326425623) (lf 47834326425623)) (node (lf 1103514964915290292) (lf 9076897090125446414440) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1106053) (lf 7852597305) (lf 1106053) (lf 1106053)) (node (lf 4362280977) (lf 819749694678155308) (lf 4362280977) (lf 4362280977)) (node (lf 12685058221) (lf 8265006135112823734324) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061472918) (lf 6493992586751244533782) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 110511187370119) (lf 3277077) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 1135012667535679552) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821735768159698950) (lf 882783600545136654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1810645) (lf 9002839860469435924516) (lf 1810645) (lf 1810645))) (node (node (lf 3288473615) (lf 3342663) (lf 3288473615) (lf 3288473615)) (node (lf 12953460911) (lf 783705505234534416) (lf 12953460911) (lf 12953460911)) (node (lf 59928820162635) (lf 7969885227341442498568) (lf 59928820162635) (lf 59928820162635)) (node (lf 15369543845) (lf 9076770953051996094502) (lf 15369543845) (lf 15369543845))) (node (node (lf 5838921751) (lf 3449251) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 9298023787849274884120) (lf 101717107859607) (lf 101717107859607)) (node (lf 7718215763) (lf 7231862345302922264590) (lf 7718215763) (lf 7718215763)) (node (lf 16040960177) (lf 7969885260326791331908) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 872488965) (lf 1153060609204256956) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 95668451000366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564855) (lf 9298023804341949300790) (lf 1564855) (lf 1564855)) (node (lf 5973385241) (lf 1153018271696814102) (lf 5973385241) (lf 5973385241))) (node (node (lf 11476770955) (lf 3457321) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 1008918473160097859) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745223) (lf 9002650693891923230728) (lf 57730333745223) (lf 57730333745223)) (node (lf 6510288977) (lf 1153030367264423972) (lf 6510288977) (lf 6510288977))) (node (node (lf 97316510998665) (lf 3244369) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929043885775664726162) (lf 7527091316375616405520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 8781713103371979554824) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911047) (lf 7305793455477668479024) (lf 16040911047) (lf 16040911047))) (node (node (lf 1677910037) (lf 774708755769425936) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 7895990184446622285868) (lf 3825655861) (lf 3825655861)) (node (lf 51132995510293) (lf 9002758783581515202574) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248690353) (lf 9002947965552190685254) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 13221666949) (lf 17249050817) (lf 13221666949) (lf 13221666949)) (node (lf 3825524773) (lf 1008913530995081268) (lf 3825524773) (lf 3825524773)) (node (lf 565315) (lf 9298077853035035983936) (lf 565315) (lf 565315)) (node (lf 1008925627905638552) (lf 1153055655092715542) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 9731940485) (lf 3473717) (lf 9731940485) (lf 9731940485)) (node (lf 91277957943850287122169894) (lf 1135023662652096579) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 6494001586253917896712) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 9003056033251550101540) (lf 1892581) (lf 1892581))) (node (node (lf 14161207443) (lf 3277145) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 7896107262643771342864) (lf 134702322573461) (lf 134702322573461)) (node (lf 100948774286038799349235726) (lf 7969732107153134878732) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 9076870037741356564528) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122774184073) (lf 918813493921603600) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 8265042159511796252716) (lf 106115288703129) (lf 106115288703129)) (node (lf 134705007206549) (lf 1153030365788028942) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 9003074071839315427408) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 7046897713) (lf 918841539252813888) (lf 7046897713) (lf 7046897713)) (node (lf 117111747322053) (lf 8265105225299742343240) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827019) (lf 7305703376888051138596) (lf 1827019) (lf 1827019))) (node (node (lf 5301723147) (lf 3408193) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959783715618958) (lf 7895891089861657165840) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7969930299079227113608) (lf 7231952413996934955016) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852597349) (lf 1153018272770555942) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283283) (lf 3195235) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 7084324427007554584600) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396644407632502292496) (lf 7969930265536739541004) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906480301) (lf 8781587028970692018232) (lf 15906480301) (lf 15906480301))) (node (node (lf 12684796045) (lf 864774695634100248) (lf 12684796045) (lf 12684796045)) (node (lf 1548459) (lf 9298023799943902789678) (lf 1548459) (lf 1548459)) (node (lf 103366625961301253300994070) (lf 6125057704176870785044) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 1153056760912593012) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1597573) (lf 1693418338862694456) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 900814494413422636) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 7822320306140008218676) (lf 16980091053) (lf 16980091053)) (node (lf 48934106603593) (lf 7674584207470803320854) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 110511187435657) (lf 3359007) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 109956397858883) (lf 59926403915789) (lf 59926403915789)) (node (lf 963880284776317062) (lf 747687706351681572) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1826911) (lf 7674728330355460833316) (lf 1826911) (lf 1826911))) (node (node (lf 3288473613) (lf 3375437) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 9297942718657935556624) (lf 11879686289) (lf 11879686289)) (node (lf 59928820162573) (lf 7969930263337716285448) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986815079) (lf 1153049059096592422) (lf 7986815079) (lf 7986815079))) (node (node (lf 100615582834823) (lf 3375485) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505322663) (lf 7896107267041817853976) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916691) (lf 8560027918612425900046) (lf 14295916691) (lf 14295916691)) (node (lf 17248936145) (lf 7969930296323065118788) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 2483134469) (lf 17249001711) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1008913530592428078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 8265105215404137693238) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 103971162662587912732344344) (lf 9002839852772854530070) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 909820592747806859) (lf 3440941) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8707709976289488486564) (lf 117653516173379) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 6789077433839769534472) (lf 57729796874309) (lf 57729796874309)) (node (lf 141302345474257) (lf 8781587017975575740452) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 792713258540826760) (lf 3375445) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412517) (lf 8264961079325340647440) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132676) (lf 1153055654153191432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 1153029268558086192) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677910025) (lf 810737552788455440) (lf 1677910025) (lf 1677910025)) (node (lf 3825655833) (lf 7822230229749414133804) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 7969822180245194080270) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153052362329948336) (lf 9002983994349209714758) (lf 1153052362329948336) (lf 1153052362329948336)))) (node (node (node (lf 2617319431) (lf 17249050849) (lf 2617319431) (lf 2617319431)) (node (lf 3288653833) (lf 864791188510081078) (lf 3288653833) (lf 3288653833)) (node (lf 1614019) (lf 1135012667535769664) (lf 1614019) (lf 1614019)) (node (lf 778333) (lf 7231871364596804927524) (lf 778333) (lf 778333))) (node (node (lf 13758505101) (lf 3424567) (lf 13758505101) (lf 13758505101)) (node (lf 97318524477583) (lf 1135030262339436640) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 8560036922513145774088) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876131) (lf 1153051257985663012) (lf 1876131) (lf 1876131))) (node (node (lf 46732801122323) (lf 3440987) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025317) (lf 8265060158517142978576) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523156041) (lf 9002749775282748817420) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 7674728341350577111096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119307280507017) (lf 954842291477438480) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717040857240) (lf 8265096202707324796972) (lf 101717040857240) (lf 101717040857240)) (node (lf 9003002018649834406036) (lf 9002947934765865107470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 9003056061838852423768) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13355901063) (lf 3211529) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786848202760) (lf 954868685058244672) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321749) (lf 8707655926492527198244) (lf 6510321749) (lf 6510321749))) (node (node (lf 96216999387275) (lf 3547567) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189365777) (lf 6641602564839673528336) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262142083443753096) (lf 8560117987306438590472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693605) (lf 1153022670817132582) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235077) (lf 3195245) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 8264925054926368129048) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 8707836057283482812428) (lf 14027432137) (lf 14027432137)) (node (lf 61029808201775) (lf 9002983986652628320312) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 14765490324) (lf 918817891968114712) (lf 14765490324) (lf 14765490324)) (node (lf 104466222563498) (lf 1135002771931119662) (lf 104466222563498) (lf 104466222563498)) (node (lf 119311441748119) (lf 7674584206371291693076) (lf 119311441748119) (lf 119311441748119)) (lf 135805995245751)))) (node (node (node (node (lf 1597575) (lf 14020088513050675347548) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1008900885470511148) (lf 1351717) (lf 1351717)) (node (lf 532543) (lf 8265096207105371308084) (lf 532543) (lf 532543)) (node (lf 6510288983) (lf 8781388851895389683734) (lf 6510288983) (lf 6510288983))) (node (node (lf 900803497552822404) (lf 3490079) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421238057828838834188) (lf 1008916280780783688) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 140751448006736) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 9076680879959936892964) (lf 6376054863) (lf 6376054863))) (node (node (lf 5435957257) (lf 3490125) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 7527082309176361648144) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 1153035862943596552) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798663) (lf 1153055656166457382) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782145159) (lf 3473789) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 954846689524039704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 9076536752677232869390) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906709713) (lf 8560262135479863541828) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 9463472261) (lf 16577847487) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 878307492533633076) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197695665) (lf 7822320312737077985344) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709622509769) (lf 7969885235038023893014) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 42334217674757) (lf 3359023) (lf 42334217674757) (lf 42334217674757)) (node (lf 8707709976289488437388) (lf 138549404860494) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 6493992579054663139336) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153045214564942040) (lf 8560262117887677497380) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 936845489248239752) (lf 3539285) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93091568025198314593337364) (lf 864770298527350800) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 6051198665889813790732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257865) (lf 1153030368069730352) (lf 15638257865) (lf 15638257865))) (node (node (lf 48932092846103) (lf 864780748316999696) (lf 48932092846103) (lf 48932092846103)) (node (lf 466997) (lf 8264961094718503436332) (lf 466997) (lf 466997)) (node (lf 119311307530389) (lf 7305793436785970806798) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 1153052359779008582) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764852231) (lf 3162371) (lf 4764852231) (lf 4764852231)) (node (lf 7046750217) (lf 1008913531129298998) (lf 7046750217) (lf 7046750217)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (node (lf 778315) (lf 8560036937906308562980) (lf 778315) (lf 778315))) (node (node (lf 13758734477) (lf 3359035) (lf 13758734477) (lf 13758734477)) (node (lf 131403384971431) (lf 6420151563962208682000) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 6789194527430081380360) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892515) (lf 1153055656032239652) (lf 1892515) (lf 1892515))) (node (node (lf 10182981044251920580612) (lf 3318163) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 6936804533563976614036) (lf 1008885487811280912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523123217) (lf 1153012773467504652) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726093) (lf 9002893914660080746552) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007061) (lf 1008885487811190800) (lf 119309428007061) (lf 119309428007061)) (node (lf 1007677) (lf 8264952088618760306734) (lf 1007677) (lf 1007677)) (node (lf 1761367) (lf 1153040261392826382) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 9076897081329353392216) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1140924421) (lf 3391755) (lf 1140924421) (lf 1140924421)) (node (lf 11745468587) (lf 963875884313002048) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 1008922871206674510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389369941) (lf 1153018272636338212) (lf 8389369941) (lf 8389369941))) (node (node (lf 783705509597364358) (lf 3260741) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362477613) (lf 774698305979777040) (lf 4362477613) (lf 4362477613)) (node (lf 5167996939) (lf 1153022668803866632) (lf 5167996939) (lf 5167996939)) (node (lf 16443580645) (lf 7969885243834116915238) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295670933) (lf 3285391) (lf 14295670933) (lf 14295670933)) (node (lf 93696104703966975552176150) (lf 7084369463003828371480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432081) (lf 1153052355886694412) (lf 14027432081) (lf 14027432081)) (node (lf 16040943791) (lf 9076843020541638803512) (lf 16040943791) (lf 16040943791))) (node (node (lf 516119) (lf 963853888912908312) (lf 516119) (lf 516119)) (node (lf 8389140541) (lf 7084369478396991160372) (lf 8389140541) (lf 8389140541)) (node (lf 135804250415255) (lf 9002803822876323872788) (lf 135804250415255) (lf 135804250415255)) (lf 1112522164304265398))))) (node (node (node (node (node (lf 155653) (lf 7986815033) (lf 155653) (lf 155653)) (node (lf 532497) (lf 1134990677303123992) (lf 532497) (lf 532497)) (node (lf 12953559213) (lf 864790089736650804) (lf 12953559213) (lf 12953559213)) (node (lf 8191327264458147414166) (lf 9002983966861419020308) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 79791760533807327459983364) (lf 3211535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 1008911876090257472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98530627489893313900199942) (lf 9298167937122211463254) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843421) (lf 8560118002699601379364) (lf 1843421) (lf 1843421))) (node (node (lf 44531361898509) (lf 3227975) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524526737) (lf 7084333429808762830864) (lf 97318524526737) (lf 97318524526737)) (node (lf 1053954476615417994) (lf 9002893888271801679880) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676901) (lf 1153035864956862502) (lf 15906676901) (lf 15906676901))) (node (node (lf 3691192343) (lf 3375481) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091751) (lf 7822284261949826400280) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229187940496) (lf 6125057700878335901710) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040960233) (lf 9076897063737167347768) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1597587) (lf 141304224719085) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 810743601377476654) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 864791189248278582) (lf 12953575599) (lf 12953575599)) (node (lf 6510288981) (lf 6789194535126662774806) (lf 6510288981) (lf 6510288981))) (node (node (lf 2885787659) (lf 3309863) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125901) (lf 954875276826345539) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852103) (lf 6789041405042750504968) (lf 48933703852103) (lf 48933703852103)) (node (lf 1827031) (lf 8781541981979301953572) (lf 1827031) (lf 1827031))) (node (node (lf 97316511015049) (lf 3457359) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308936883) (lf 9297969740255699828752) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082829) (lf 8781695088973470040072) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257863) (lf 8707691961886615994416) (lf 15638257863) (lf 15638257863))) (node (node (lf 963870386017198214) (lf 734170311808974864) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35737953558581) (lf 8265105198911463276568) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610181) (lf 8560036925811680657422) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248886993) (lf 1153055658179723332) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 11074117765) (lf 135255903944894) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 954862082686738484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231119024) (lf 7822338327135587500096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 119311307448473) (lf 9002983967960930648086) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 112709673787531) (lf 3375413) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060943) (lf 1008922871206674499) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135164195684672269221896) (lf 8781388844198808289288) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 827427) (lf 1153040262869221412) (lf 827427) (lf 827427))) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 7527172381168909221904) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028331806735) (lf 7231862344203410636812) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 1153040263674527792) (lf 15906726091) (lf 15906726091))) (node (node (lf 5972893705) (lf 900799095143686160) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719541) (lf 7896071249239915102252) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307415701) (lf 7969885230639977381902) (lf 119311307415701) (lf 119311307415701)) (node (lf 1108019665060905138) (lf 1153040265822011472) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 10134560903) (lf 10134560903)) (node (lf 7046897701) (lf 918839882200645667) (lf 7046897701) (lf 7046897701)) (node (lf 97926681079912863791333380) (lf 963880277192065096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810643) (lf 1153012775078117412) (lf 1810643) (lf 1810643))) (node (node (lf 5301739535) (lf 3522875) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959783715651750) (lf 7526956208386795044880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035209) (lf 8560081958509419560968) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990819) (lf 7969786164642314584102) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235091) (lf 3490145) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 8265105194513416765456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396644407632502292552) (lf 7969876222341210996748) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906676909) (lf 8781541992974418231352) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822186296669536392) (lf 774708756306296856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11585104751533025017898) (lf 7822284274044454305838) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 52232641372183) (lf 1153052356020912142) (lf 52232641372183) (lf 52232641372183)) (node (lf 9298262528114529304756) (lf 1153055660595642472) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1138821) (lf 7852466233) (lf 1138821) (lf 1138821)) (node (lf 6510092305) (lf 864785697394393132) (lf 6510092305) (lf 6510092305)) (node (lf 1548469) (lf 9298023803242437673012) (lf 1548469) (lf 1548469)) (node (lf 9076798001593970114710) (lf 6789140491931134230550) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 84122371432581) (lf 3162391) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 1135014321366990912) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023060679) (lf 140747018821646) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980353229) (lf 9076626836764408348708) (lf 16980353229) (lf 16980353229))) (node (node (lf 5435957263) (lf 3408201) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 7822203192758487072784) (lf 11879702673) (lf 11879702673)) (node (lf 59928551710789) (lf 8560181037701221892104) (lf 59928551710789) (lf 59928551710789)) (node (lf 9003074085041038983332) (lf 1153040263003439142) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84023517546404981246148614) (lf 3539321) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 7527172385566955733016) (lf 135802102669479) (lf 135802102669479)) (node (lf 102158438002440724053245970) (lf 7305649321597894688782) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248936169) (lf 8560181070686570725444) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 1409359877) (lf 1153060609204125884) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049378) (lf 954858784151855150) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564847) (lf 8265042165009354391606) (lf 1564847) (lf 1564847)) (node (lf 6510288969) (lf 7305739397988488773654) (lf 6510288969) (lf 6510288969))) (node (node (lf 13624254603) (lf 3506473) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 1008918479804039244) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964745) (lf 1152999579059339272) (lf 48933166964745) (lf 48933166964745)) (node (lf 12986944728738600517712) (lf 7969930278730879074340) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114908697043081) (lf 3293521) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 819734302253563920) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 9003074032256896827400) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911015) (lf 7969876242132420296752) (lf 16040911015) (lf 16040911015))) (node (node (lf 13745439023113) (lf 774698305241579536) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 8264925065921484406828) (lf 4362543159) (lf 4362543159)) (node (lf 64327135043605) (lf 1153012773601722382) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153052362330144976) (lf 1153035867104346182) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 13221798021) (lf 2105569) (lf 13221798021) (lf 13221798021)) (node (lf 2617548809) (lf 1135006073083625524) (lf 2617548809) (lf 2617548809)) (node (lf 581699) (lf 954868679756595264) (lf 581699) (lf 581699)) (node (lf 977398781112287384) (lf 1153056754604359702) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 95117487743109) (lf 3522869) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 1008923970718318659) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 6789149491433807593480) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925349) (lf 9076843009546522525732) (lf 1925349) (lf 1925349))) (node (node (lf 945853788350218387) (lf 3342681) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103916265447573) (lf 8265042144118633463824) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364644900102929465358) (lf 8560027917512914272268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1071986469458493610) (lf 1153055656837546032) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101715094462613) (lf 918841536031588368) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 8265060173910305767468) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134704470204565) (lf 7969930266636251168782) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 1153051260938453072) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 7046832137) (lf 105564055650368) (lf 7046832137) (lf 7046832137)) (node (lf 125908377215173) (lf 9298167929425630068808) (lf 125908377215173) (lf 125908377215173)) (node (lf 1728715) (lf 7674638258362913259556) (lf 1728715) (lf 1728715))) (node (node (lf 43433863536651) (lf 3440961) (lf 43433863536651) (lf 43433863536651)) (node (lf 1450033) (lf 8264825971336519286800) (lf 1450033) (lf 1450033)) (node (lf 8560226109437932765320) (lf 7305739390291907379208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258181) (lf 8560118003799113007142) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268876933) (lf 3309923) (lf 10268876933) (lf 10268876933)) (node (lf 65424767508519) (lf 8264916047727113371672) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396644407632502259728) (lf 8781587004781436207116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9298226494919463764140) (lf 9002947957855609290808) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14832279693) (lf 864780748853870616) (lf 14832279693) (lf 14832279693)) (node (lf 1564851) (lf 8265042160611307880494) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215151126) (lf 6493992585651732906004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986667575)))) (node (node (node (node (lf 1138823) (lf 1693417238545760312) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 918828892922937388) (lf 1368227) (lf 1368227)) (node (lf 2072765) (lf 8265042163909842763828) (lf 2072765) (lf 2072765)) (node (lf 5973401685) (lf 7969732112650693017622) (lf 5973401685) (lf 5973401685))) (node (node (lf 684626317392527492) (lf 3408159) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90671650296583557193433100) (lf 954873077803057219) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035937878814244998) (lf 140749837393976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6510338135) (lf 7969876235535350530084) (lf 6510338135) (lf 6510338135))) (node (node (lf 5435957261) (lf 3391821) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 6715425569931664982032) (lf 12953460881) (lf 12953460881)) (node (lf 59928551661581) (lf 8560226073697495678984) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274567) (lf 8781713119864653971494) (lf 7047274567) (lf 7047274567))) (node (node (lf 118207768879239) (lf 3391869) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 8265042148516679974936) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 8707601871202370748430) (lf 16309215443) (lf 16309215443)) (node (lf 17248936113) (lf 8560226106682844512324) (lf 17248936113) (lf 17248936113)))) (node (node (node (lf 4630618117) (lf 17249001695) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1135002771931029550) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 9298167919530025418806) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622509781) (lf 7305793441184017317910) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1155085) (lf 3457325) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 123156241842254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 7969669054559328321544) (lf 44535120437257) (lf 44535120437257)) (node (lf 141302345441489) (lf 9002947946860493013028) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 936828446616682632) (lf 3391829) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 9297978747454954586128) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 6051171644292049518604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 7674737344151785357360) (lf 1908841) (lf 1908841))) (node (node (lf 3825410071) (lf 810727102260609040) (lf 3825410071) (lf 3825410071)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 102762974708232082422267924) (lf 8560117990604973473806) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153051262549885104) (lf 1153040265150922822) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 4764803079) (lf 17249050817) (lf 4764803079) (lf 4764803079)) (node (lf 7046832167) (lf 918834384642531382) (lf 7046832167) (lf 7046832167)) (node (lf 1630403) (lf 7896161332227578953792) (lf 1630403) (lf 1630403)) (node (lf 761939) (lf 7305658340891777351716) (lf 761939) (lf 761939))) (node (node (lf 112711552868493) (lf 3473719) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 1135030259721961539) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906183) (lf 8707610875103090622472) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 9003083054849314373668) (lf 1925351) (lf 1925351))) (node (node (lf 46732801155093) (lf 3473755) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 9298077826646756917264) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412365) (lf 9076536751577721241612) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788191944845590604) (lf 7969876246530466807864) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 119309428007063) (lf 963849490866397200) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532897432) (lf 8265105209906579554348) (lf 105565532897432) (lf 105565532897432)) (node (lf 9002984002601856041108) (lf 1153035863346249742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576181) (lf 9076843038133824847960) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786848186376) (lf 954868679756505152) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 8412670172896167502018) (lf 9298113888429124780108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321741) (lf 8781442902787499622436) (lf 6510321741) (lf 6510321741))) (node (node (lf 96216999387271) (lf 3178821) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477615) (lf 7084324422609508073488) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 8707691939896383438856) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 7305793449980110340134) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136316053) (lf 3309933) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 7084360455804573614104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912724066449) (lf 9002983962463372509196) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503516619794991923246) (lf 9076770962947600744504) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14765490316) (lf 83568118751256) (lf 14765490316) (lf 14765490316)) (node (lf 1548349) (lf 8265096203806836424750) (lf 1548349) (lf 1548349)) (node (lf 122610110881943) (lf 7969732111551181389844) (lf 122610110881943) (lf 122610110881943)) (lf 16577781975)))) (node (node (node (node (lf 1204363) (lf 14020088513050675347516) (lf 1204363) (lf 1204363)) (node (lf 3557138469) (lf 1008900880973979692) (lf 3557138469) (lf 3557138469)) (node (lf 4228309039) (lf 8265105214304626065460) (lf 4228309039) (lf 4228309039)) (node (lf 53332287348761) (lf 9002749780780306956310) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 900803498022609030) (lf 3522847) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90673421238059478307602444) (lf 1135017065582231619) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 6051162634893771505672) (lf 44535120453701) (lf 44535120453701)) (node (lf 778327) (lf 7674737337554715590692) (lf 778327) (lf 778327))) (node (node (lf 5436219409) (lf 3539277) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 810727102998806544) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114947084) (lf 8560262102494514708488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798631) (lf 7231952435987167510576) (lf 7986798631) (lf 7986798631))) (node (node (lf 819738705199775878) (lf 3506557) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 963853888912998424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1153011674090078222) (lf 1744981) (lf 1744981)) (node (lf 15906709681) (lf 8707836088069808390212) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 10000343173) (lf 140753999085790) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 900818886352986164) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 7896107289032050409536) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709622509721) (lf 8560181045397803286550) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9887797105876965343236) (lf 3408175) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 138546787237955) (lf 1433647) (lf 1433647)) (node (lf 57730333810761) (lf 6789140484234552836104) (lf 57730333810761) (lf 57730333810761)) (node (lf 1153045214564942032) (lf 8707836070477622345764) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 7822284257551779889168) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707854109071898083468) (lf 6051207673089068548108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638241481) (lf 9002947953457562779696) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677893641) (lf 864770297789153296) (lf 1677893641) (lf 1677893641)) (node (lf 3825639449) (lf 7379562415175108132908) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 8560172033800502018062) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 1153055658313941062) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 3825606693) (lf 1135007169977540662) (lf 3825606693) (lf 3825606693)) (node (lf 46734412161093) (lf 9298122889031309770816) (lf 46734412161093) (lf 46734412161093)) (node (lf 680011) (lf 8707610890496253411364) (lf 680011) (lf 680011))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 6641512492847125954576) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 7231916385199915925512) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990891) (lf 1153056755543883812) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 3375457) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 1134986279256702992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412305) (lf 6789194529629104635916) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726061) (lf 1153029269094957112) (lf 15906726061) (lf 15906726061))) (node (node (lf 119309428007049) (lf 1008913528579162128) (lf 119309428007049) (lf 119309428007049)) (node (lf 516147) (lf 8264961095818015064110) (lf 516147) (lf 516147)) (node (lf 65426915254343) (lf 8707908115977032499214) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980628) (lf 1153055659521900632) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1677860873) (lf 3178765) (lf 1677860873) (lf 1677860873)) (node (lf 11611234443) (lf 963875879145463872) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 1008923970718318670) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369933) (lf 7231952429390097743908) (lf 8389369933) (lf 8389369933))) (node (node (lf 95667176464522) (lf 3293509) (lf 95667176464522) (lf 95667176464522)) (node (lf 3288702993) (lf 7822194185559232315408) (lf 3288702993) (lf 3288702993)) (node (lf 5302214667) (lf 7305793433487435923464) (lf 5302214667) (lf 5302214667)) (node (lf 15638241477) (lf 8560181054193896308774) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 8264961083723387158552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206729) (lf 6051198666989325418510) (lf 15101206729) (lf 15101206729)) (node (lf 1958119) (lf 1153049060304551992) (lf 1958119) (lf 1958119))) (node (node (lf 1288081174635397134) (lf 963877532842246168) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4094074925) (lf 819754093462863924) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164807) (lf 1153018271562596372) (lf 135804116164807) (lf 135804116164807)) (lf 7986913385))))) (node (node (node (node (node (lf 286739) (lf 7986683961) (lf 286739) (lf 286739)) (node (lf 794641) (lf 783720904101576748) (lf 794641) (lf 794641)) (node (lf 1581245) (lf 7822284277342989189172) (lf 1581245) (lf 1581245)) (node (lf 9076798002144061571222) (lf 9003074038853966594068) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 84122371432583) (lf 3244303) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 738668412469018638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14832804045) (lf 8707691955289546227748) (lf 14832804045) (lf 14832804045))) (node (node (lf 1140973577) (lf 3260743) (lf 1140973577) (lf 1140973577)) (node (lf 11879702701) (lf 7379481334988652527632) (lf 11879702701) (lf 11879702701)) (node (lf 1679437) (lf 1153029265873731592) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 8560262118987189125158) (lf 16443547845) (lf 16443547845))) (node (node (lf 5838675991) (lf 3408249) (lf 5838675991) (lf 5838675991)) (node (lf 105015777091735) (lf 7896071238244798824472) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 6493992582353198022670) (lf 1728595) (lf 1728595)) (node (lf 17248936173) (lf 1153055657374416952) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 7158066364012550996100) (lf 141304224719069) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 864786796906020910) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 7822284278442500816950) (lf 1581247) (lf 1581247)) (node (lf 53332287332377) (lf 7969786155846221561878) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 9814001136676590682123) (lf 3326247) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 103915728511141) (lf 963882476215304259) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874311) (lf 8559928836122088685576) (lf 57729796874311) (lf 57729796874311)) (node (lf 1843297) (lf 9002902910864219226148) (lf 1843297) (lf 1843297))) (node (node (lf 114908697059465) (lf 3178833) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388627) (lf 7084369458605781860368) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 9003056017858387312648) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 9002839867066505691184) (lf 15638257831) (lf 15638257831))) (node (node (lf 963870385950048390) (lf 684626312694005776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 9298167903037351002136) (lf 3825655861) (lf 3825655861)) (node (lf 48933972254741) (lf 8707610878401625505806) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248886961) (lf 7969930297422576746566) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 13221601413) (lf 2105597) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1008905283517022260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620096901296) (lf 7896125303430559924288) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123709622395033) (lf 9076770944255903072278) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 11610988683) (lf 3391797) (lf 11610988683) (lf 11610988683)) (node (lf 61026049777679) (lf 1008922877850550356) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485877768) (lf 9002749773083725561864) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 843811) (lf 8707908128071660404772) (lf 843811) (lf 843811))) (node (node (lf 14161191059) (lf 3178841) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 900799095546380304) (lf 134702591025331) (lf 134702591025331)) (node (lf 61028197523471) (lf 7305649320498383061004) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 9003056039848619868208) (lf 15906726059) (lf 15906726059))) (node (node (lf 5973155865) (lf 900827137522073616) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974297) (lf 8265006130714777223212) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704738771093) (lf 8560181040999756775438) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 1153049061915164752) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 11208302727) (lf 11208302727)) (node (lf 7046733833) (lf 918839888039215168) (lf 7046733833) (lf 7046733833)) (node (lf 97926681115941660810297348) (lf 1008916274136858696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810635) (lf 6789194542823244169252) (lf 1810635) (lf 1810635))) (node (node (lf 43433863553039) (lf 3350935) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781442908838841073806) (lf 684626313432203280) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668906121) (lf 9002803816279254106120) (lf 128107668906121) (lf 128107668906121)) (node (lf 8929278100447367282850) (lf 8560081975002093977638) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12147925139) (lf 3514795) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 9298122862643030704144) (lf 1499191) (lf 1499191)) (node (lf 101553310987325458780586000) (lf 7969885229540465754124) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 9002902921859335503928) (lf 16980484301) (lf 16980484301))) (node (node (lf 972878684850667656) (lf 810731500307120152) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564861) (lf 7896071250339426730030) (lf 1564861) (lf 1564861)) (node (lf 65426780905495) (lf 1153055654555844622) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041811574325428) (lf 1153056760107286632) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 1204357) (lf 7047159865) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 864785690951942188) (lf 1335331) (lf 1335331)) (node (lf 16980091061) (lf 7527172400960118521908) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 7231862349700968775702) (lf 1777753) (lf 1777753))) (node (node (lf 110510650499205) (lf 3277079) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 918844280247222339) (lf 59926672416805) (lf 59926672416805)) (node (lf 118210990497927) (lf 882787998591647766) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810637) (lf 1153022670682914852) (lf 1810637) (lf 1810637))) (node (node (lf 1140957193) (lf 3424585) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 7895990169053459496976) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928820162629) (lf 9002902895471056437256) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 8707908129171172032550) (lf 1892455) (lf 1892455))) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 900803493592891416) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 7674584203072756809742) (lf 14430150867) (lf 14430150867)) (node (lf 16040927441) (lf 9002902928456405270596) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 4630585349) (lf 1153060608667254972) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 1008901984982138926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 6510288921) (lf 7969822184643240591382) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476787339) (lf 3375405) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 1135019264605519939) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 6789068426640514777096) (lf 57729259986953) (lf 57729259986953)) (node (lf 123710025179345) (lf 8560226089090658467876) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 114910844559501) (lf 3342673) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579221) (lf 7822239221555506102288) (lf 31339638579221) (lf 31339638579221)) (node (lf 121509793800333) (lf 1153051256106614792) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 8560172052492199690288) (lf 16577781959) (lf 16577781959))) (node (node (lf 31337759301653) (lf 783715955024183312) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543159) (lf 7084360466799689891884) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632900) (lf 6789194530728616263694) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153052362330144944) (lf 8560262136579375169606) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 1105927) (lf 2105537) (lf 1105927) (lf 1105927)) (node (lf 7046750245) (lf 1135006070465912884) (lf 7046750245) (lf 7046750245)) (node (lf 614467) (lf 963875879145553984) (lf 614467) (lf 614467)) (node (lf 1008925627905540248) (lf 6494001601647080685604) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 112709673787525) (lf 3359031) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524510351) (lf 1008923977362178134) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013063) (lf 7674593206973476683784) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990885) (lf 1153049058962374692) (lf 1990885) (lf 1990885))) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 9298059812248247402512) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364644899552838074382) (lf 8707601870102859120652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 1153056756349190192) (lf 1941613) (lf 1941613))) (node (node (lf 119307280507029) (lf 79170072240144) (lf 119307280507029) (lf 119307280507029)) (node (lf 105565532897460) (lf 9298077842039919706156) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002018649834406084) (lf 8560226076996030562318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852433461) (lf 1153052360450097232) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 7046897673) (lf 105558351306816) (lf 7046897673) (lf 7046897673)) (node (lf 117111478853765) (lf 1008918473160114252) (lf 117111478853765) (lf 117111478853765)) (node (lf 122060556353738) (lf 7969786163542802956324) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 5301985295) (lf 3473729) (lf 5301985295) (lf 5301985295)) (node (lf 3288719405) (lf 9297843639466133225488) (lf 3288719405) (lf 3288719405)) (node (lf 8560262138234951729288) (lf 7674674271766769500168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852630117) (lf 8707691956389057855526) (lf 7852630117) (lf 7852630117))) (node (node (lf 12147957909) (lf 3342691) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508503) (lf 7084333434206809341976) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396644407632368042000) (lf 1153035863212032012) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 1153035866164822072) (lf 1957999) (lf 1957999))) (node (node (lf 12617678988) (lf 864774695835664408) (lf 12617678988) (lf 12617678988)) (node (lf 1564843) (lf 8265060175009817395246) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215052822) (lf 7231862348601457147924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577880279)))) (node (node (node (node (lf 1204359) (lf 1024123) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 94568939372588) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 8265060178308352278580) (lf 4362592311) (lf 4362592311)) (node (lf 48934106603545) (lf 8560027923010472411158) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7379382255801213173892) (lf 3440927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651620) (lf 1008916278633300040) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 891820486613844036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338127) (lf 8560172045895129923620) (lf 6510338127) (lf 6510338127))) (node (node (lf 44533509398541) (lf 3440973) (lf 44533509398541) (lf 44533509398541)) (node (lf 864788446912544912) (lf 7084360451406527102992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939109294114947140) (lf 8707800026287440527368) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274535) (lf 1153051258119880742) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782161559) (lf 3416479) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 7822338305145354944536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 8781388847497343172622) (lf 14430134419) (lf 14430134419)) (node (lf 16040730801) (lf 9002947964452679057476) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 4630683653) (lf 17249001663) (lf 4630683653) (lf 4630683653)) (node (lf 3691372583) (lf 864790095440904244) (lf 3691372583) (lf 3691372583)) (node (lf 141300197744825) (lf 7527172407557188288576) (lf 141300197744825) (lf 141300197744825)) (node (lf 119311441764553) (lf 8560172038198548529174) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 42334217674763) (lf 3506477) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488486540) (lf 123151745400899) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745221) (lf 8781325793804024987656) (lf 57730333745221) (lf 57730333745221)) (node (lf 9445746397716005191888) (lf 9076734923155465437220) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 936845489248256140) (lf 3424597) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93089501971846011145191444) (lf 7379562399781945344016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707800064226900869260) (lf 7674485122781442850828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 860263) (lf 7969885249331675054128) (lf 860263) (lf 860263))) (node (node (lf 5972893719) (lf 878300893047848976) (lf 5972893719) (lf 5972893719)) (node (lf 4362543157) (lf 9297969755648862617644) (lf 4362543157) (lf 4362543157)) (node (lf 102762974726248130400518164) (lf 9002839848374808018958) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 1153049061244076102) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1543626759) (lf 141304224555201) (lf 1543626759) (lf 1543626759)) (node (lf 3825524745) (lf 954863182198366262) (lf 3825524745) (lf 3825524745)) (node (lf 1663171) (lf 8265096213702441074752) (lf 1663171) (lf 1663171)) (node (lf 761931) (lf 7674593222366639472676) (lf 761931) (lf 761931))) (node (node (lf 11610988677) (lf 3506487) (lf 11610988677) (lf 11610988677)) (node (lf 105015240155279) (lf 1135030264486920288) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502125705) (lf 9002758780282980319240) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990887) (lf 9076870031144286797860) (lf 1990887) (lf 1990887))) (node (node (lf 46732801122309) (lf 3490139) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702859460757) (lf 954842291477528592) (lf 134702859460757) (lf 134702859460757)) (node (lf 44535523155985) (lf 1153011673955860492) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429720636300764741676) (lf 8560172056890246201400) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094446217) (lf 1008885487810928656) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532881048) (lf 9298167914032467279916) (lf 105565532881048) (lf 105565532881048)) (node (lf 9003002017000365523092) (lf 8560262105793049591822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 1153049062452035672) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7305658333200028598407) (lf 3260681) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 954870336271843392) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 8265105227498765598796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389402717) (lf 9002803831672416895012) (lf 8389402717) (lf 8389402717))) (node (node (lf 783705509597364358) (lf 3195205) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288719377) (lf 7379472327789397770256) (lf 3288719377) (lf 3288719377)) (node (lf 5302231115) (lf 8781478916191355863048) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 7969876236634862157862) (lf 6778560549) (lf 6778560549))) (node (node (lf 12147925125) (lf 3162479) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407855654) (lf 7896017195049270280216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206733) (lf 1153049057351761932) (lf 15101206733) (lf 15101206733)) (node (lf 1648378493358686254) (lf 1153040264211398712) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 120958896734348) (lf 107212584894488) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362575925) (lf 8265105211006091182126) (lf 4362575925) (lf 4362575925)) (node (lf 135804250415303) (lf 8560027921910960783380) (lf 135804250415303) (lf 135804250415303)) (lf 16577781943)))) (node (node (node (node (lf 1335435) (lf 14020088513050675216444) (lf 1335435) (lf 1335435)) (node (lf 3557072901) (lf 1008913530458210348) (lf 3557072901) (lf 3557072901)) (node (lf 516151) (lf 9298167918430513791028) (lf 516151) (lf 516151)) (node (lf 5973401673) (lf 9076536757075279380502) (lf 5973401673) (lf 5973401673))) (node (node (lf 900803498022609028) (lf 3211559) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390292645) (lf 112161125417036) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 1152998479547695112) (lf 48933166964805) (lf 48933166964805)) (node (lf 778319) (lf 7969885242734605287460) (lf 778319) (lf 778319))) (node (node (lf 79724190736521) (lf 3359055) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717953587) (lf 7822230214356251344912) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939107644646129676) (lf 9002983960264349253640) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 6912794663) (lf 7305739412282139934768) (lf 6912794663) (lf 6912794663))) (node (node (lf 963853893275631750) (lf 3539325) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651826838) (lf 1008889885857792024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972369477) (lf 6789149494732342476814) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248919761) (lf 9002983993249698086980) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 11074084997) (lf 140753999085758) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 98966985883700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9445602264933595545776) (lf 8265042170506912530496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 119311441666201) (lf 7969930271034297679894) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9887797121270329483268) (lf 3457327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189349415) (lf 138551552344142) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933703852041) (lf 7674584199774221926408) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153045214564909264) (lf 8781623046772594769956) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1543675923) (lf 3408215) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 7896071233846752313360) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523139655) (lf 6125057699778824273932) (lf 44535523139655) (lf 44535523139655)) (node (lf 128108541542600) (lf 8560262124484747264048) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3825410069) (lf 878307490117713936) (lf 3825410069) (lf 3825410069)) (node (lf 532537) (lf 7527136367765052981292) (lf 532537) (lf 532537)) (node (lf 121510599237829) (lf 9002893891570336563214) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662515) (lf 8560262142076933308496) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764917767) (lf 3195139) (lf 4764917767) (lf 4764917767)) (node (lf 3288637449) (lf 900825489529700416) (lf 3288637449) (lf 3288637449)) (node (lf 55531042086981) (lf 9298167925027583557696) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007699) (lf 8781397866791225835556) (lf 1007699) (lf 1007699))) (node (node (lf 1171471) (lf 3440955) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 6715299469142098378768) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502109321) (lf 7305703361494888349704) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925315) (lf 6789194543922755797030) (lf 1925315) (lf 1925315))) (node (node (lf 10182981059645284720644) (lf 3408225) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424759956) (lf 7896161305839299887120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 9002803818478277361676) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 7674737348549831868472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 828746454143238280) (lf 1134996725959720976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 7379562416274619760686) (lf 516139) (lf 516139)) (node (lf 48934106488855) (lf 1153049057485979662) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 1153056759033544792) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 40133852274697) (lf 3195149) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 963877535526600768) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 1135030259721961550) (lf 1630279) (lf 1630279)) (node (lf 15101305045) (lf 7305739405685070168100) (lf 15101305045) (lf 15101305045))) (node (node (lf 95667176464518) (lf 3342661) (lf 95667176464518) (lf 95667176464518)) (node (lf 35737416605713) (lf 7895981161854204739600) (lf 35737416605713) (lf 35737416605713)) (node (lf 15772262603) (lf 7674728314962298044424) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 1153030367398641702) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 7379562404179991855128) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085524113) (lf 6493920524759159963662) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040911023) (lf 9003074058645175894072) (lf 16040911023) (lf 16040911023))) (node (node (lf 204817) (lf 1008895936929988632) (lf 204817) (lf 204817)) (node (lf 8389107765) (lf 8264961099116549947444) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 7969822183543728963604) (lf 135804653068487) (lf 135804653068487)) (lf 7986913369))))))
set_option maxRecDepth 524288 in
private def p34041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ae2868c44b005e119c37a85a721a23ad41aa8df2a2d30a0c1f95167805e1bd2868c02f08ce1bd42ce8eb50df643428b2c5cb104e1f728b1c72508aa135424a5161a28e0b4c75985471b1d457642387dca2a7012c8a945c38fc616742e1915ca2bf1b243a0878d1d6521ee393907a814f21ec053515d88ce3a4a8adc009014203ac0808d8ea2ab00a4017802d22a9456624491578bb606828aacdf31d26171422986fd22a7137423d51518586453e759878d1d7145364198eb2a2971d047595149889a1c6c2ee8488a28f0b5483c51459c26450e0fc8d8ea283077404f513f86ce0f5289ed135197e041c6c7806d04b6395a155c2ab05420fca89dd029120544e6473890aa26f171c1aa817ca26b018c6c78065226707e4709513188763ae2897c7fb0e521482896c95b114944ae33585328be717d42f9866ea253151c7595127871e3ada892c6dd0fb91bd622586f50b4a119a305d0c31b1d182630486690c15448e03a9052a24318e42c78606a23f169c233511d8896017c25085e72237444c88a818ca2331c1c2e190ae81ff114c07f5117901e202474083551d6944568818906a2271c6c2f38488a223074c032809a873f1cbc0348496873b0e741f6839ea21f00ec08f90d2a21b1bec39f510b8fba0c943f051099306221a883c00f00160672882c00b033d124622a8490a20725ec447510189ce027a1b2c06f09290d861b283e906c124f603a893ca1ff05c434585d2a1fb2edc6068401175d2ede1fd83f707f22eda87dc66321f310ac42041a58076025400a80dc8343069400b81a0a1ef084c022822a8fcf19fc32086b88fc31f9c36787e0a1eb00740648ff4a1e71a0c2be90f190a61af2877c8170cfa02e484a875321db0a64875c99b116b260445a50e98f9a1f3c62c48b991e622e2166c2790599439e3858232a1cb1eec3ef50e18f761c1c3ef50cba1964382871c38907060fca870c6a30d71437e0ff820513d943762148396a1b7050c0cf50d9909a1afa86bc14302f9435605480f6a1a702a406e50d18f761f8a867c84f088542ae18d83e52156264a866c169218d091e3988246a197114c33f868108f91b0621384428d7f1b0433186be91cb0f9447988e491a7262c46950c988a61c1c23e868b0b9a07ca863c68b03e5431610381ff040a2e22861c0a901f1430610b827d004d3f6e38f8f85889a121a019c02b0066331a7bacf85101620247ba4f859f0a203c7ed50bf90021ffc7b850bd8e5a019c12150bba1762c943e58b1ea1771f343e78b62925b256c49650b9a146249a85bc901131e21c285ac543168d42ce2d790b1933224de4c58936a15f114c26f804108f542b637387c10cdd42ae4d088daa153106421949899332204c434c8691311429e33b881aa14b112c2324483889a120a851c98f1201207640b881c9037205c40d50a195d6062c56f509f902e0ffc40e509d88961bb42598464a1371ef43375099815e03da3edc7db1059425e27b86750a311f5e35287f910811f4e3eb87d30dcd425620087531041424621386a310a2210439484090d0620bc3a190888a431a8c848451b8a36195c29050938ce6188c356509190a2423e2138842a11b409444b508b8d1a20ba844c82d105e1eec38086e6888f084c01f870906a608c2222c44707ce111204fc09f00160272843c04b08ed421600e801701f12186004886110bd420e3a48504a10302b429280dc893301cc24c48919316224224cc4550c021cbc24c50778c0241da83fc42d108941f637e8474a0f708541c582448b9310ac41f45bd8b7a1724337506190c2418283cc2150e4e090a83bc39520b941d639790738f760e3c3fd507186520fca837c6870a7141b61908398a0d700740cf50698286068a833c58f0cdd41964c8888892ef263c4bb50638e16013423c50619112056282fc95b11f941763dd87faa05f134439290589e9705141f9494ba05e119a389c97b12951c4638887131e95416e22a8492a0b3115424a50578e561ccc172505388aa414a82ac54b113321ac44c50538e661252828c7310489413e10a8246829305240ce504d82860672825c5710d7141263428feea08f10447f6504582f205a4013417382ca05cc013504384f60ba27f6c68b1fd9410634385d0a07f1cbc81ec455093140ee22a8733093140e610a8733048d40de2038442a06b211c4278c5e9103260c44050338812110a818c88b02b9247e4d0891ea05f0574816c8fb205725ec44548cd8f761f72436c86d119940a64c888f6927b1ccc1224925934224f2435c86b124922c64cb88b0a04f24f44d08992928b259c4a2502590d22502811c94512ce235a810c68f203f101c0fa494991ee26444a44ff18d1e3fc280ec691082a07d280dc7cd07fe207a80cc8c91316266280bc27b05c940561e58ff2a027085c10c83f2a02309ec15b486f90de233c1bc500f9ffa10ca806c8eb118f265c463500b88ae11643375009938e270c01350078c2a16242d950058b1217b2801c321200309ec20583f29fff205c1db87cd086620747fec99511d53fee2068ff982de07ca7fbc205160d3fd60fa81f1081a05f24b4c31b06f103fe383847a81fb03f400a80fe91e321b4478485d90ba25a436448bf930222fa45dc9a1117526564cb899491272684449489b92ce226a7f9c40308793fc606d8fef882207d27f6c17103e5) (ReplayFast.packedGroup 6 0x6e465f8e9d0606001c2708e93013a352401a808f0126139c756844d1c26017c2ef81410e3e12244818907132225ec47b8889111e1bd475a860b1be60d541e983d706ce063409e817d0b96407a305c035067b04fc138c5a702b5050674e8ead1c26177c02f8eaf03720e8c2268e57042a1c9c1228367071a3adc3049113120e09c43ff897b11563ad44478981031a232c0a0813f067a37cc1aa8b76813b3a7418180070126138474984e71d5a04ac08f8e6d1b1e016c04e8e570e3e0b040fc8e130c1625ac1e9832d226641346f9513380b6113401b85a70dea3ad4899848912062644444815ea267176c2ee8eb70e4641724b5c71f04220d9c1c782391d6e229c89c91488c171c7c1088d8f00b6113447e88f512b6263c4528901047212241b39156813b363c393907b2265001e0038099013a010401e803b03ba3a4c6f98ead0b4e452c5a44007800e384c0e8809b008200f401d896a800f001c72b871f00c246cc6a4860b0136010401e896b9d2637cc3dc8ead0b4e07c43458b908f7307c434586850ca1182e22681dd03ae02347568df30bbe04fc018848912062644444815b0b3a16a42d38eb51d261bec23dc45308f5001e22682150e4e41ec122873f221a384c1b3838d0dd21be475a805f1d6e3ac43dc871b0bce444c4818907132225ec4b5888f031a001c8af8eb886073a04181860b22c1459628a87851d6145860d4809b007a06fc6f9460b89ce071c756430386061ba430584e1232125f6030812b024a35246c780a30a8e0b1c7c280f122122412305c73f0e4e182a181ce81060625f4709514b8d1607c24bed14b22c2139c75682150e4e25f4122514ba296458672b825122f9452e10a8727048a1cfc1ca86fb1d6e22364008eb486070c0c305d17b0727395c740835784a239b2181ce9d00be182c6a48e81089a085439391ab048a090c74983670606139c75685df111a37cc01e8357012a0e4c8c0914287273ab42148e6d08623a4c6a483bb101a201c75a8eb71d721bec3dd91650f323ac429e85151672405458d43579d3a11348d58e9306ce017c2738ead0bbe22346f9803d1a9200d40499143089a0d9c02f85df111a37cc16c82e11d661c648c484890726240c483899112f623dc44784670dea06342ce8eb5027a0d5c0be48c38dce0a0c3bd82e8860746ac74980350e4e085412182bd089a1cfc37c8eb10a2a119447e88f512b6263c461890122c239b4148843106051ede59491ad08622cda305ce811d3a113401d860b1cae084403082510e3e39b40958099012a139c2708ead1d2645cc70981cb1be600dc2d3846711fa23d447b895b131e26444b68901091245242ed8eb70e46452c3fd87b70f3a3ac28a5c06106ce452a8b9c71f00c20844226836b0bbe1224484895b114a08e415e81f921aa363a305ce81042a1c9c12291b109ce3ab43058e1312fb0e548b9460b9d3a46c42738ead0e4e085412182bd2366177c02f844d1d721e643c68eb11d661c643a084891212256c4be87750a8e182a8d9c11f228546c63938215048a00ec74080990e7e047c37d8d8f1d6a07e4709839510023ada8d7c84f088946b6211839707d210f28d5c727233f13848c5488d806e169c09f8467031a23d44c7888c83733abc8cf81b8a3530e3c0d151a78a8e1dd28d2c34d07ad468e2fd838f034146861aa85c70fc5467e08c917ca33b0b3c1f9519b86aa0f5a8ccc34d068a0fca8b0d16120f1465e3a08756a32b40b42335193865a0d341a78df31d6a16b409f815ca313462475b518185a641e2896d12d121145d60838d8e8a5f14bc293866e8bfb17f433751638b5a3ad28b0d14722c23acc38c8f84a1a31a9442141b99d5e43448c086e9042a1c9c122873f06ce458c75b91751d0241ec70981b923233a4c378916ba2d63ac20dcc4dd09963ab40dc8e9ca2eb45cc75684d522e9458e3938215048a458c1c68eb11d021bc48ba918d1d25463e02a9148a313201c74051778f7e0fca1c9c39107260fca868d0d11d5d06e60dc871b22ed43468b590d0a30f26444b586c8a2c71c8c3ce8e6d04d2094c7408e57071a455610a8244a1a346048aa916321a23adc8c68e931d5a1c9422a8eb1042a0914121917306ce10a4740907b06fe384c2f09188a1a34634749802f1d5a461c72b805304ae3a0486888f7132221cc0e28084a30f1c9410a91870489463639284cb23171bf439f518983720144225802f010a21cc4388991131e23dc446846508ce063428a85a7027a35246f98043004e02ac0f583f2a30f0e34740826922f9458e8b19154a30b24243ba895b12f9455674e917522aa3a028c1c5cd06aa1f8a8aad1552303395c8bfc25322fb39b48bdc7a71d7145de02a844d0bbe12244808907131e25ec438888f22ed44c689883d4a297452c8bcc7911d65452e38f8211113e08e415e82c71b1e02a409080fa8f6f1edc36487912295455602a844d042a1c9c83d82451c260d9c1c68eb72226179c4808907131e25ec438888f22aa3ab40dc9177810a00140c6515580aa45540d98084a2eb3a7402a844d04ae09a472b8e6d042a1c9c121914722c20b4c15e8eb31b1e1c642438901120a263c4c18871110e03c400181c3010945ce4038eb6a2e310b41f9516f871a09128b6c5db0bbe384c834c1cd20d1454e22991528b871eec2e148258f7620943ee516b8f32)) (q (ReplayFast.packedGroup 6 0x3a041618e6d0eea3adc88985e7120624044838991131e25ec42f8871111e02140c68367048a08fc39682d31d66363c2a38ab101c11dd610a8774926b265c49a511f88961bb488f51538f423ac2893c44d224d4546398838d20b93abe7578eaca29f01d481d51458896119a89fc40f07e544d61ca9134848f01c410a8395048d44f616982d51b1e0cf47595139a27a001a89ac00710161fec3dd8eb4904b1c044125133a25a001a757ceaf000d25ce10a8972a25b200c75b51278bbe1222757c80f1d012ece2e281db0c9925fe4058eb492f3014c4bc82151cad24f610a838d1279250633089411316254a4bcc05300a2395c7098973871624f247ec06f20790b0e1618cbe91471eec38391828eeb1cc48b746c7900a3ada1abc46b0c950b0e136800684d304fc0d8818c800f3abc134872508aa001c24d82c306ae32fa2ffc1d717650b0e36382c28bfb17fc2fe45bb8b7619ba161ceaf04d21c9422a800709360b0c72b47578d0e174a2eac725092b11541abc06909290b0e03a849484d309a40278e9d089a3abc2ea8cbf00ca019c0318e131cae363c108871f06ae1c843918eb31d6e0b1c2a385e706e60b0a1abc0071d5e175465f83571d3a467c749849f1d5a077488087571cda1dd418a913e8eaf175465f8eaf000e3a7424d873f0df23ac413480631b1e019c72b80651c26013c8a782c10e3e084422685470eae25e44c189051142122c0c5823886af09a42ea8cbf00ce395c0328e131d020dac1ab87759d3a09a42ea8cbf00ce395c38f821100c6363c0278eaf0f221e747598eb1058e1d0411c897f234d1d5e2a387410ee9175675785d50e4e395c363c75704a639b22eac0071d3a128c7498eaf0936462a161c239225a122a134ce9d089a001c24d8eaf04d21b1c75684ad093e175465f8e931cae01048cf821100c21c7c04d80990e421c8c0d481d103ae3acc75b8e131be6177409f8373031a223c4bd89071146122c11c85470586363c0928e6c8d8f1d5c3634883817a0b1c43e80f1131e220a3abd17b1d5d1ba64c189788d8f1134003849b1d5e39b489381dd219e026c6f9800f008200ec7498d490d8e1c3c39387210e46395c7598eb704220b0c37480611c261d5c11c889f132225cc8b582910de214548cb475786ce0672374c21100be04fc1b985e70472228c4bd888f03560632363c00709363abc39f86e90df23ac414885150d8e23f44ad89750eae1d048a751279cda3abc65f91270e4e094c72b5127997e3abc003849b0946462c749511b83aa468a883c01d020109a674e8eaf22f609a2867c1d9176700f404d497f914e239c4bf4bb18dfa2ec2363c6fd1d261ba4363803708d1223642683938d461af2134c3930baa09a475645d5800e3abc256849f197e46ac74942699d5e45ec7408eaf0baa45147578e8104d217562ea8eb717661bec4464bb39d5e1c9c003849b0e7d2ec62e2915291b7268446d83e48bab3abc3938215072a0912134ceaf0e4e3a04003849b04d23adc886888c84d339b47578727042a3a04003849b04d246ac39f8243048a443474986f905b20e4475a8eb10baa00f401d8df306c2352415a86c7066a14541488bb117661a1c29e45d59d5e1be47588eb50da239b474080070936026404d811f01e607646a482b5004e37cc1b08291029a1b1c19a8593176509a67408269197d001e00391350ba92dde21390ce92d704fc0d885a7006e05722eaceaf0baa001a444c10701091bd62268489120e25ec44789031322222409f818d06ce056419683d28bab175472b917f197d1b1e37e86fb22c63a4a0dcc02d027e06e404245d986ce06822eac0711c260dbe036914281c30384004433d8e32151c7c241b990f2239c48588731322217c2268489090a1b1c07580088227179c1b7911a800f3abc003810322f639b408581131b1e430c6a44007837232fc75780070607115439284d9092909c610a893c82bf00f404a41418baa19942ec40079d3a06e465f8eaf0606001c0d481411c2621ec72b827109ce13847568e9302be025401e81c11be5057e38f80610352113404781c11be6050c0af84891206264447b833d1a9200d437a8eb506aa0f5c0be85cb8d16407a19ec0610256047c7368d8f058225ac0ce42718282384c0d4887b1cae027c2e58e6d013600ec6a480411d2600a4007871f00c211341388489120624244c8895b10fe229419e8367220d0cf638f806104220cf411c45cb8e3e2dda19ec2c305de3acc8b280be84e3176c0cf41418282139c0db8eac828306a404d803d013b06ac6f940079d5e06e465f83031d3a001c27384e11d5a3a4c04e814103a20254007803d007637cc6a485a715d2057c575858f0ba21a1c572851522d5057e2ed85dd224e068a0a0cead037232fc74e844d1c26017c2ef81410e3e122448189911112057c04a8029007a0cf46f9415f8bbe113402f84891206264444481d71be604fc01b827082833a747568e130bbe017c75781b9197e113472b8141042a1c9c12281d706ce0e346f98eb7027e446a04eceaf037232fc74e8303000e138474984e71d5a024c04e85cb10f6395c38f815f1cda2dde4be917882bf21ec72b871f00c2352401a844d16ee0f4c196815f06aa45b475a848922761bd20afc71f00c2352401a844d1be6169c0af888b12f6241c8ac4b7780c245444b545cb9d5e) (ReplayFast.packedGroup 6 0x14447c10312fa1ee63ca8eb28deb095400345f591ce229a2e1c0070ffa3ae475a825506aa39b41bfc43b07ad0b5e00281d9007a001c0328143226e3ad43fe8eb7071e17ec834407b800a03840ec803d1d3a001c03382d71c2601ec7408775219e3adc26f87fd1d263ad42e3835507a605f41b3813d223901ee16b8e13000a019c00388051d6e09ac03d8e6c85af001c2fa8e810573201475b87310bf644d20dcc5010a7103de12280eb86fe0fca070c0071d3a00146f980e10372395c075880310123adc75a8eb90b86121c0e882551c2639b40fc843b1b1e0f3c0318125069e0d1c07b82d7233903de07b831721aa02bc3d082b88b87001c2558715089a0d9c1c78e130bbe09a488a8488890f001c12a8e6d071310ec1ea40eb800e1ce407540ed8bf6213432740eb81c23ab40dc8e571be6001c74e844d111e384c0758eb50ffa3adc75c80ed05a7095473640ed9d6a00140ee8df308760f541eb838306c603b474984df013e0b0e09587b881db001c37580370b5a46548c940eb800a0774003871522323a4c01b82551cda03ac0c586f481d7001488c8e93006e04fc0ee8211000e1c54226911d1d6e24041c1838901da08e444f88a71322239c42f890b0012121c05080eb1b1e018c09280f881db00140ee8211057a03b475982c71b1e018c09282d281db001c00291191d2604fc88e8eb7006e1bb40ee8715089a252c0768f851206264447b84650b860b0c3808eb09297001c09f80370e2a113419680ed1f0a2226830890281db0af400386ed000a1e2c75882c308ca23d44c7885b0012456c076888885870014283851505863522480c7bb000e1c541ea831515be1bd42ed912f040e2df2447c0051d5a07746f9844d000e01944438e930dda00dc4478eb50ffa16b475b8467071e17ec47d83d3034625ec196813d2061223e6f980051d5a221c7498037000e1c54226888f0912240c4c88005110e3a4c003844d03ba09547368901070e0e044bc8eb8920300140ee9130911f001475688871d2600dc00386ed00ca077422685db111e0d9c3f683d307aa068c75b832d027a1eec897864b0b3a252a447c5db000a3ab44438e93006e01940ee8211000e1c54226888f070e0e0475c82551cda10ec1eb834f07e625e44c8889f120208e24bcc0070dda001447b84650a0e0b0c6a4851522a5240615e80050f2a3acc1638d8f024a4262447c00500ca001c1ea81a304aa003c7368315012922260318d8e910f010426f911083730384003800500ce1dd475b81b9000a03840ee80670eea3adc10a8df3000e3a743fe8eb522323a4c2fa8e13027e44741b3823f07a60f542018347084a0fcc16c91428beb0014033877503ba08541c5823f048a1cb40d085f520fd03860708eae86df203c75640e19d02001c74e800501c21284749911912fd0386740800701c2096472b40e1800a0384709800700ca3a0408986c685a7025400680fa858704ac15581a4822708541ca905081c33a046f98e9d000a04fc0898eb7035a395c033807b01c106b612c800680f71cc403d4113889a044a03dc21500f50386740800704d639b2002c007197e09bc740800500aa25e474e4005997e001c1378e8104b6395c00289731c260b0c736821500ea1ccc03dc8890485001665f80051d5a071400281ad1be6001c74e8715089a32fc25780e10bb612244828983110e24044c7887104b6395c1378e81058639b403d807100da44e43048d8f010a27f400182bd05aa44a4078407b800e1cd42788cbf1d3a12bc12d8e57042a09bc74082c31cda1dd4304838b20f6073411f872d05a63acc6c78547171d00160d68df3000e32fc12d8e5704de3a040ed80051c260e2c038904c800b32fc0d98007197e096c72b836f000e3a7438a844d197e12bc07085db0912241c4bd888f120a260c443825b1cae08541618e6d1562000c002807b031a0d9c122823f0e5a0af41698eb31b1e151c0784ab1997e001c74e8715089a12bc07085db091224044c7887104b6395c1618e6d010a040c8ba82d301f906b665f802d000e096c72b821504de3a041618e6d035a384c1c58071047e0b4c6c781bd1d3a001c38a844d197e12bc07085db156212220d6ccbf005a001c74e8715089a12bc07085db091224044c78871027e06b40429139000e3a7438a844d197e12bc07085db0912241c4bd888f031a0d9c12d8e57042a0b0c736823f11130b4c8a140e1800e32fc74e84af04b6395c10a826f1d020b0c73680e1071601c4834823f1be60b4c89e802d1b1e24044c7887122ae06a44445157800e32fc12d8e5704de3a0487ac38b034103860038cbf04b6395c709836f01c127f610a838d0e620902070ce13000e32fc12d8e5704de3a043ba8eb701c206e64018eac81c332fc0d98cbf000e09bc74080e11be6076c74e844d095e096c72b87751d6e444c483897b111e179c10a873513fa2e4c27685c5009606e4121823f0d960d9c23e818d027a009c34790f483733a740038cbf04b6395c1618e6d05a60b546c78eb30a8e2e72070c007197e3a7412d8e57005a06b4070806d1b1e06e48ab8eb68373001c65f825b1cae01b46c781ad095e179c89c81b8a2af001c65f84af04b6395c10a826f1d020b0c736838d0e62090489e8ab19202263c438888881c332fc0d6813f005a001c74e84af089a096c72b821504de))) (q (q (ReplayFast.packedGroup 6 0x365a48ac9151d3e129c75d49518bba39e24a7c94f1ce2094472d494f84b209ac72742d585aa252e3968242926324c474f849d1d2924c625884a51d2124ae72c82591d75246e2b689198d4e193a004d02b0011245625e84a51d412446399832a921f043408e8d8692131c94195460b8382182a480c40121dd0aee01d82ba91ef076c89b48f3889a444a473c7fd217d238e40b909491c3424429048df8aaa425a46ec84d2069208e40b882288c3112c23044638896118a234c44b08d108e610882388913113424448d9902e406a40fc817103d12162268484891711342454821902e2082076c4b701d9233e47988d8913b23cc44e482792ce209a464c96712c922ae4b3891a914f259c488450591ce141243cc8e710f1166e4ad859a914b260448c489f930222aa447c98b121d222e4c588c88faf265c3eb45f7932e17da053c997014d221e4cb891490b7268442d487f9342233a43dc9831255219e4c8887e8b87263c2e146c992de1b22432c96d0d9119864ac866090c7254c330485f92aa198242dc94f0cc1209e4ab86608faf2544330458d926216321f2c8e307c91bae46f83e48d8f23841f245f791ba0f92004c8630011170e42d80088b372194004450590ce002224bc71f00c2150c7c2433d80b60cf2249c1dd22010e7e22a839e890f12b48c7436588aa0d9223ec21321cd11e610a90bc88ef01847ed447588ae420a233c453210d1196229907c886f01c483d4285842e0a12121c2150485090610a82408703115c2824233842608ca118c213046108b6109822c845f084c117423f842a08fa1bfc45308ed0dbe229847c8657115424b42dd84320caa16bc4590b3508ae109822a85a7114c23c42cf88a611d2089c07102250ae6038887a835b10ac3eb409d80ea40e203dc45320c5001e02d80611b09001615c80071d3a01ec0308e57042a016c6c78005013a01940d68e81071608fc16e82d902920fcc1e9840307a906b604e80071d3a01ec03081ad1cad0ae60038e9d00f6018472b809d000a07440d68e80800f001404e806508aa001c75684d705710aee0958094857317e42494007813a001c407880310123a0475b8eb501c3180483a409d800a02740338e1301c2017c74e873320b2001c15c8e81000a384c070805f1d3a135c1b740e18572038215ac2b507d60aea15cc2d3000a0ae4756809d00ce384c02f82cf1d390b4e00282b91d5a0274033807b059f1ccc26b90588573001404e86f5226509162669058813b384c72b809d048a3ab40db8e57000e0b4c7098e57013a0ae46f982cf048a0dfc75642b980ba01ec00282b9099a3a4c24d82451d5a001c09f85a701da00dc47d897b1116056a167c00700ba01ec00282b9099a3a4c225849b048a3ab4034821103ae024c6f9813f01da00dc47a898f10b6002405081f901f2363a161c06920790ae602e807b048a3ab4002806920b2001c397912c848b001402e807b09ae001c0fc8d8f05a604948a0409d800e3a041b78e131cae3a04003805d00f6001404e86c681c3038475740ed806e447a070c00500f601a400384d701c207740768e5704aa39b48a090cf05850546395905881db135c034905281c3001c002807b013a3adc4028e80813b135c22a85f7073d01ee00280071d3a01ec0d4809d01c2126c25584a11d5a3a4c88c8eb50ffa3adc0768eb881c3027403d81a9000a001c15c8e8101c23ab44018eb71d721bd41c784871cad038615c8e81013a001c74e8715000a10dc736911b1d6e091475c8e57111e0ae4740800700f606a404e84371cda446c75b87fd1d6a001475c843b07ae0d3c1ea8381070e091472b821105ae37cc4438e9301c2019474e844d012a0b3c01d87951b1e3524759833d0146240c4c88150886f001c2e18eb710be091604e82b91d020b5c6f98005000e1ff475a91191d2600dc75c80e100ca01ec0d48e9d089a0854375838b12060f541e9823f048a264421b8439068e1b5c36c86cb0daa23dc1f9846708ca0a040d0859d0a0e1f7428288270be5170e15c8e81000e001437a885e85730f0c03d41ad800e203c15c8eac813b01ec70981ad01390b3e002806307e60b3c84c42dfa2763e120d6c07b03523a740028007007a0b7c736837f1d5a06b424d84a11d26114c88c85c51d6a11dc328880b0d023a0475c91410f7204ac0fa437f800e203c88b8e8106fe3ae20d6c2df1cda001401e807b0352001c74e8715113e395c0d68e810b863adc75c88a5020625f48a648a59c26001404a80632285227e16f8e6d000a00f4709807b0352019c04a812522850b7e00382df10bf095472b42df800a00f4709807b0352001c03382df1d021bd404a8eb70ffa200c75c8eb51d5a1ee42e383550fc21a448d981f485bf09ac0034151806e23dc42f846702a2002216dc429200503de0338215217a1cb416d82df01ed1ee621c91a48dd7001437a8eb700f606a40038e9d0e2a113424491130bb643d470940e1800a001c37586ed1d6a4464749407b9d3a0014003873501c201ec75684ab101e200c4048e811d6e3ad475c81d70dea228c72b84e904aa027c44f8e6c80f7001c39c807a8deb019c3ba407b81c200140ec803d000e3a7438a807b1cae08440d68e810b863adc75c86f51cda10ec1ea8367113e02540318d8f114e24244ad88a504720b1c3dc48a7867a453244fc0070e2a) (ReplayFast.packedGroup 6 0x253c7428e5104aa399a02bc1a910ce00141b6805703b207744aa8c0f122a425c6438d351b1636046be8d891b1a14440528d9302b2254c0ad8791026d056e05f8b4482b3318405fc68f03e1029602f813f0a2200d484387151316178c2f288f511f223ec851888120563e1405e80bf02b6056429f80a507fa16ac197866103f6239284bc00510ce0db46078915212d1b1636290a4a12f25540fc90839a7a384470780a3006a14442a1805b017a21f444090a311f22562607cc0f1b1e2c747594c0f922a07e4442ce11093a383a02bc36d10ce001444280571a6a362c6c08d91181e363402f85df210e364c00288852105421e01a8715131644ec2444c0f80d224246078d92a05b1744336853480af219c830800500ae2c741b6888510ce07e40028d3d1c22383c35585430a22319c63086810a6a3ac633586b885bf00d44c5871505bd2a4603382d492cf34f470b8e111c1e1c542a1805b006a0b7c4c54057922a00141b6888510ce25548438057007a259c84a906092cf3a447508d47206a259c01a898b11f2182e43d856e80af0014433836d110a24544aa908700ae182c74f8e951d76352c6fa844d0a8600d44c580a3027e2a44758460ba12a3a447508d471be200d44c5902d0c1542562a185df18c942462ef85e11d51421e69e8e151c2e384470786ab0a86144483ec0351316159c65fc87b11f124c64028e1e910b24c40348909197e3a542598eba86db01041b681d9229607c4347837e86db219c442836d000a364483e8d93210736444338d81163a36342ef800512aa2d2c09b879112a6319283ecd81008206a46078d8d00be177c38a8489120e1c4c355896d8c6620242ce896c981f0e7c4018d9a910b0db40208867000a245444281d903ba44641b08c0f0a8630440fc90539bd2383419a8e1c981f0d846a38e7f1be23a9c4b3833503e21a3c607495b92b63a0a442c91520a6075c4ab8884a0f7150c831c1f91c212216002836d0082418c2a18884a0c7351c81a896703e21a3c631506183f23852829c04110ce078c07f898103f238744068e14a0a33a8474f9039901e39fa81ac6ab1d3d24ae4958e829d4b15142a18ea481ff173407f491580d2416a441c8831d1a200c742436d8082001448a86fd08f60db458e8d8d094a36440ec914aa0631e9c6ce4b1d80d224221b6c91510ce0014818808700d2019c58e81d903ba44644aa919f0e421c8c1b64b2d8e42467a58ed03100d2400a1b6c39d06c2260475b8b1d06da150c5965031a062010409b8098963b351c6f88ea51d4e04142a28b1ca063245443387a703f23882801c867000a07e470a84a51c2124564338005200601a448a8df2a0070014801901b9b26265c0ee91191b12202c6cc500390ce001482d89149c2707e47094fdb8a0202ca709ce17094e384248ac91503ba384c2538eb983f2385a58ec3351639384e48a8ea11c2644644058ea69d6f07e4704498183f238321b6c36b06da387a4acd0a50d863e12433c06510ce003c0cf8eb700ca26044848867007a00ec4ac80049d6f01944c0890910ce010400780051262074c0cf4eb59caa39fc1288e6a9d67363424e8d8a9303219c00780651302067a758c5c311e926464c88e7e9d5b3a8472a82551cd52606756800510ce010401d8981007a25660e9808d12b1260603289809d5f34fc2888e529d5b019482d4e9d9cfa14446a14981a0b6260475084b31d2132fe25e84b11d2d219e032800510ce416c65f80990136444408181d11d06362473f86ab094a150c63386bf0f1a3a24749c9a1067932fe032905b10ce001404c809b2222040c0e889151d0636247428e7f0d56016c38a8543197d3a0638a8f849cdb268423b4e5790f615b2709ce85094e39fa6f9cd93094e36326c7cd930966362a6a4c715197f3e144d0d0b90ad9265e6c884bd1b25262e288909c9303129c24e8e9692cf141c28885131d223a8c4a8c70305a5220e403896690cf0e8c032800520b6026c88881cb10ce220c4a889970d7e25e44c5878d1301265e82d89971342150c6c38d910d5631ac12885dd1b0a2ac60898d9a93430e8c7358d8d1d3e10c42a286ab187e3a943c68444932f0e8c63386ab1cde10c41288c391cb21c9c121842512f7101c21e4951800a25ec632894f022626444a8826b1d761774766495192a239ba4c8ce6b04d63a824adcebb04d639ba441c06520b6444404d81cb10ce0264002812b1106256c4c7c7a70d7d262e1df8c3892b722144ad89838f22254a4adcd8d0a8a1e447524883a0b6001444182d512ae256a4c0c9531b1a15147524967901e3b324adc95b12a622160f784071109220e002888312ce1afc4c085431b0a09646c94981877e214461c4967910607bc2038967110b319c1048c389107395412c8ea090cf0264002891512621bf4169850710ce46ac44184a51cde094472c48839cd6094472a4867922a040c095879110ce0c3483c4867910639546c68df11a8e3a9402c80a300620b1c2a288669107001c25289531b2239646fa8d4b1d7e028c018888290cf03c405e8867110925fe4bc8c3892fb0304013497b92ce256a4bcc851088925be342840d03e925b623d87071b31259e2a189659b22203c6c9495b9d3e203c750495992aa2d1c4ad854312b236424adce9f12b31aac5a689578d0a07c24aac10d022a34d24a9c5430a82)) (q (ReplayFast.packedGroup 6 0x39f269ecea1101e200c73f8ea91d5607441c4c38f071134ee23b90b90acd31963d38ec498c3177c5ac487d80ca21f2608c42b07e5067e0958e0f1c3242741568507034903a681480590422067c0d090db027a0d9c11c80e910c230446a280371a7530461cf80311bdd2e4e03281d10576352c051819f21b604f45c98df49767019415d8d4d0146067c86d813d1bee2e4e01885048ad715ac70d4b8f8e060dba5c6c06521b5041615d8d3f020a1aac7298d3f1d5e41f24cbc545207a1cac75f48f9873e144447c887b0ad102f605e8d4c92ef112c051839f006a25dc47a487d812a003c0cf40bd8a2200d40518105089625dc43e80bc9317040c09586ab1a863a7483e497b8e5640f24bbc5c3027a067a4b2c67f0ba1256e26f8e90923718bc30d8aea923320cc73a49099c12396440188091cc641d473048679c1e3a6c83a8e988bc720cc6ce456b90663882245c50701b90db624c888282b71a04299405d8a8a40f43958ec880af015c02e8067013e026c01d813706da001402b815b00ba019c4338d811222363404d80411b1600ec69a856b1b26451c4a9848a8ad7017c38a9087073e179c47a8d9b21461dd47c28d8912a60b542f1436d80ba019c0ad805710ce0db404f809b008200ec0818911000a04dc84191471d4a122a1b6c05d00ce24440ad805710ce00141b6809b0052010401d891b0ad5220685c856890733a146a182df1cf915ae04f81031d423a446a3839f0a22028c47c8881017905ae0b5814c873f00d44c5436d80ce244404d80410076259a02ec15b00ae219c002836d163a0e7c6c6856b12a6027c0818d850e3e360402e800510722e4c24481ab036e24146be8d9110f62ec448c8d8b0f0a15bc2878d949073179c2ef8d9b1b22193c32688330cfe20e435e456b873e0db458e8d8d1b0a219c6c0815b00ae11dc482887b013e040c0028b8f036e15aa1cfc15b00ae219c002839f0a8624242458e0892130e7c002805710ce056c48480051237150c245c48b171d242624b890510f6150c04f81031236400a1cfc36d163a219c831436d86da36146c9839f04aa361a1cfc36d1b0a364c4338d8102b6015c002839f1b1a027c081812b1a6a24244a7c9530f2a3672484c2591b1211dc482887b121206ac0db8d7d1b2224642b385111766362a484cb930bbe15ae48d8d90873f01a41cf8d9b100a362415d85ff013634d46be80411b1606ac28880bf17190db6433836d03f22cb21b6c91510ce001483d81f906d9122e0c38c6486db015c04f812b020624540ad8867000a38447048d3d00b6125c0518905221221ec07882c71c3615a4289878b1c310cbe73785e11cf1056e02b8005065e056c6c2806712222424759415b90ce0cbc6c0815b00ae001402e836d163a3634759871f0dfa2214283809f02060634327919f1b361a9c39085e712a6122c85c856a86db37cc6c98d8f073e44646cd87fd1b310cbe02b836d065e019c04d803b0e4e090c04f830d026d2426020809a8b570f9c1d0436d80ae027c081832f122a056c43380050c9e1a9c1b681f90b55221602087b78dfa0b4a2d5c543110a382402086fd233e1c7c16987210a0e386c2b582c7124e25dc3bb436d90ce2454831436b8f4e3aaa0adc00502b6265c6c88b1d094a36320c6c7230e7d015e02b836d0b5607640ee89091afa36240c680870256361c218836b0f6e364c393910d048645541b08d9908520cd44bd8c008f6f36242f1c26b1b0d0dae6c48d8704a236120c6c5ab12122454433836d00ae00ec2f181dd1b1236040028d8506d606346c3890f0f6d063600281a91b1a07640ee8d8904b2364c4c18d8906d635f409f8d8d00be11dc4839103031a179c6cd8723221a0d846cc8335182124262d581dd03b224541b6805710ce0014484894f0256418c2a1895b0e4e44340fc836120a630424adc1f912b524260ee9063121204ac0fc896492132424002497f880e07ca2d5c91512fe36344338d811b22177c2d5836d000a1aac63586bf18ca1e344a9497f922a0db402b8867000a253c095901b18c20014831854303f2001470a8e0d1c161aac218897f18cd406e433836d122a253c081800520c607e4801c5431c2a3824709c6ab12db268424b495b9c1a38241288e0a8b5724541b68057007606a443380050b56256c6c08d931b22363438a85df00be122448387130d5625b43198d8b0b4a200c4078d991b3645446c4495b8b5624541b6805710ce00144a7812b12b6318637a90630a8631945fe9095181f179c7614bfd9c2a177470f495b800a2594828909512b525967068e170e2f09ac70545ab922a0db402b803b0352219c002896503ae16ac6c08d7d1b2636146c88d8d0e2e01842ef86ab0912240c48390290e2603b44b68d8a8b5724541b6805710ce00144a7812b1d5a2cb484a85aa965b382470b82551c15253e00281f9129d259659689651b112cb643385e4929f3844484c10d216917964c08eb904b23ada2d5cebb1cb20954737436d90ce00146078867000a0db46c085e51be636342528d9103b2077488c91ab1afa36246cc83611b0a0cd41b58b2d12a616aa2f2c0691212406a2f1c06701310db6433815b03ba44641b6832e8b572ff41ce8723233d0db637e81f91c1a3874400873f0e46387a197c867000a245470941fb864e05320adc9152005056642a8442814b) (q (ReplayFast.packedGroup 6 0x3a8475284e120c60ae411c81c71cfd0db60038067000a015c16a860f0126067c35581051d423a944c78b5a86d7142442d419f80ae1cd4307810509d2116c4334105800e02f6033903a80bb40ec7354007800a02f4487805d1b0a015c05e80071b22361c2738104800f001402b849b00ba361405e819f1b1a1c7c00386ab1cda254c1b58d9309c2362c3c28d950a1e1bc42b78929124e40a485184610c2a12221b5c8030bc5067e6c384d9020b09546c9405d80ba016c0028543020a015c24d810d033e0dac72d84e709c2396472986ab0ada24a4493902921463e1419e84850d86397c30a878508c2143c72e436b80b6150c24d87151f0a240c482902910f615b435386ab1cb2137c72986ed0c9616748a280371bd62e3475b419f800a02f4086805d00b6041402b849b0e3e125c48585f5033e139c1b582c106da37dc830436b892e241443d810d0a8637bc737419f80ae126c02e8005092e242c2fa871f00b604140cf82c106da095475c419f80ae126c02e8005017a0434082819f1cde137c73481f9165a125c48585f5120a21ec38f805b0a860db41638e750ad2143c73987871cf5067e02b849b00ba384c002405d80ae017472a84d709b2396c0cf81f91211017602b805d09b2418c02b810500ba139c26c8e9f000a1384086806506e607041b543739d223a7c0029035093608e475287851d46143c378856f125240a423085a706d7436c6f84239a1b63a4474f8005206a37c42d38b9f173619fc3f386690ba1017605e805700ba3ab426b895480bb02f402b860f00ba34f427480691d720954401903f1cf101761b580bd1d5a016400280bd021a041402b849b00ba1aac1b98e71058206840028367071e3b3438e82391cae22821b9c2551006202473c90751ced0db62ec823886d702f4052410580ae024c05e8005021a0dac727810509ce136472c8e550a862d642ef85dd1c12398c0e88e510862399441988371cbe213c17582c517c504161b58005021a015c049849b1cb604142a1805b0e2a3e14482887b1be60db42f2410586d6015c72a897709ae13340cf8e5303a204121b5c005021a015c049849b06d607740e8837309b2418c8308005092e241443d85431be50dce1b581d100ae024c24d83731bea17921b9c36b03ba02f41b989559cde11de12a8eba86e70dac0e880bd020a34f474b82551cd10dae00280bd021a015c24d80a509ce136475a8543092e241443d836b0d5639bc1288e8286d715b400240bd817a361402b849b000a0dac6c884e709ae137c6c98d8d1b160dcc4aa896f08ed253e347897e88ef253c376895b08ed25be09585070a1e06941568d9492ab34d41cf88f52146253c23b4389900a178a1b9c1dd04b236221b5c0bd1b0a015c002860f0d560dac6c6800712da36241b983891b02177c0db8ba50d7e10ec5c383d7040a2bac095896e87131aac24d8065057634d44aa83891b2613846c58511130634ea2f1c5e31b350e264b68d891006366c1c48d9c86e71c7c24d81a9012207440eb8d811afa177c2448905120e21ec881871304d218cc1b383730b3a169c2d48d9b1b163664383905d06de1ca428389530ac925b640790311b250dae02b84d900d2364c401903f1b3502f605e836b0f4e39921b5c057017a139c6328057093600141b5898b0d56040c4b6498b80ae126c6fa836b817a015c26c836a92b7241443d8903205211842b2856b8b3a1a9c32542df8ad6387a02ec06900b9067e72d8d451cb103a681c8ea0817b02f407482df0bca3adc8308eb9000a043402b849b000a125c481902908fe150c02d89052212137c49581f912ce067c00180f1058e386c3ca8e20833f067c287909c925707e470745e5a0c207742f242df81d202f402b906109ae418a074c0bd00ae126c002806506da0aec4ad854300b624ac0748e5b05be34fa074c05708b6016c002844d00ca0aec24d82110e3e125c481890b0bea03a45d9492b9256396426f8e529257016c22680650576126c108871f092e240c48585f5176624ac26f80e892572e4c495495b92b625de72a84d71cb1256e43e836d00ca084402c895b09ae3a844bb8d4692b701641088ebb12ee352a43ec87d09ae256a43ece9f099a3a521b6c1d303a224aa05ecc6110ce02f40828eb9000a015c307845b09d201a415d895500ba126c40188f9207e3552082c00500ae183c22d84e900d2041402ec54500ba40f4401872f10f9041602b849b1d720014086880f000a1aac2b68929205203b408281d7130104160fc8de8817b015c3078c6110ce116c2748069093600141b6898b017a041472d498b8a8a017481e8499100621f63958ed6817b016410882bb08b621f405e880f100625dc4c58d550712355a1b6c0570c1e3184433845b09d207441b64c61800a150c6c78c611d3a38242ef8eaf836e2e7274ec057093637d40818df700093186002854300ae024c74e8e09021a318274ec0570126126c6fa4e13821a37de355896c9beb001424b890510f6150c0868df3800a15b430d8b589b1f363c6f98e5b101e200c7288e63071239926f9c00500ca0aec4aa854300ae126c7094def8d5615b26c7c00500ae126c0e8810d0d5625b472d8d45901e39424b6c54312d9219e307805710ce34f42748e9700d2200c81f8e9a9a7b015c266906290cf05fc69e84cd1d2e203c401880910ce) (ReplayFast.packedGroup 6 0x41634781f281ef23441bc40378a6e199c29e403585c2252a014cbfd0bbe303a003c5c10b75000e0038067000600a481d8d8c805300d4001800700ae001401480371b2203dc4a981051b02177c48786ab18fa25b410286bf1b1210ec627410583a236244b6890e81ef2a4448740378352019c24d84e709be07740e981d91b26362c6c48d811afa1c54487805f027e00dc16a833c805300d40818003000e019c02b849b000a02540078029008200ec01e8d8b1a6a35f428881171b0e0b546cb89530e3203dc6c984e71b22169c23188f52146120c07485dd1562360207bc719073e23d48518f8500be360408981a30722366a074c05f224d00d6001800700ae126c00281051b1a08e41a78d8100be00d46c885df01d21bd46cd88f3120e440c07b89531d5d03de033872d152203dc8aa836704d235f401e809503d604da074c003020a36341a78d81006a36442ef8005000e08e46c481bb01d2254c5ce40e99b122a446c3826b1b261e346ce4035800a015c0038003020a363411c834f1b02126c2738d930e2a00d46c486f51b36179c3fe8d991b3a03a407b8953054a080c5ce40358006015c26f8d8b09ce364c0028007020a363411c834f1b02017c033849b0712254c01a8d3504d60aec6c3438989ce0e246c94391871620146c4434f8006015c0028007020a36341a78d9109ce364c0898d9b100a17646c4434f8226366c24d834f1b260ae44038d88869f044c6cd85dd0d561c6c03382a50e5a2a448aa8d87071609ac6c442a592a62684241423980ae06a400181051b1a126c11c8d8100be0a946c884e709be07740ec8d931b1636246be8715027e00dc1c48005067b254c7c283bb11110a9600182391b02015c04981051b1a001c033849b000a183c35585df16b22d944a986bf0e5a2a448aa8d8706ce0a943c68d9285bf0f2421e42a58bbe017c38a826b0912362448381d7220609a46be42398006001c0e981d1022636446c488071b3503c6152874706d900d601a85110ad224a4493902921462562050c32106b5017614186e68007001c05086f500ba016c002854300ae126c00184e7057203c44828f85090a1fac5fe85df1d8503c6086887b1bde0b7a001c005000e028437a805d00b6150c0338057093608e426f81dd067a0d3c396847922aa0af41c580031f0a121438a87eb1d99000e086805b0a86240c4829029221207e40788e171c1e000c6a486ed0ad645121a7c005069e43d40fc8e1e869f016c2a190f503f2382c70d82c50e36122c7c2433d814208e40ee805709be001c002805d00ce126c15d847f21ea07e44b342398142001c11c82df83f23854155c1d121e908e6002810d000e028437a805d00b6150c02b849b0d56352476684970ffe177407b8ecb16b23b3c1a7843901260f5a050c05d000e015c24d80a109ce08e43f4811305561dbc0fc82de8557001415590608473015c24d805d0142139c2708005021a016c2a182390f0a0cf474a8ec31d7a1c6c28788811f090cf63c286ab067a3a3473e8e872292143c3058904867b201c3c68edc8473015c24d800700ba0284273823900ce1c9c8aa824308520af4002810d00b6150c17483eb087a0e4475f8719067a122e48286e90eed0e4624d86ab07223a344d091488723201c0e38e7908622cec0498b828473019c00282d50472044c63282ab821a150c35589a100b60cf424285df1c3508e6393879d00ce0b5412182bd00b6150c11c8e831d1a3a2474391490e361d048c2423984721e9c76e4239900e3192050c0070b9a028411c8e7105563b340898eb88557015c26f8e97000a043402e805b0a86126c38d8f851d9e241443d82ab0f0e3b1c28785688557001402e854300b6015c24d871b1f0a241437482ab1d9108e60508057000e01742e684df000a043402d854309361c547c2890510f6122c11c826b0ad239f4747850f1d0e1e1c1c8448b822607e438b89808723150c02d87151f0a2414374823904d63a24155c2c50eed08e673388051cf1028602b800700ce01742e684df000a043402d8543089a126c16a80a11d0a3a5c764833d1206242c814823907862b9c0e98eb88143043402d854308fe019c38a8f851206241481491090bc61cc4089824322aa0af4214839101e207e405080031256259c84e803b02560aac24545e380b6150c2f182bb03a607e449889808bc71c547c28903205220e44028e9b073e35522e6c5cd1d063aec4028ec3022641822e6c88302263ae44078980892f150c7498ec88473126c049812b1d7235345d980350a221b120cfc5cd06dd03a61a7843907ad017602e80e900ae21f40cf8239000e125c22d873509d2418c2ecc1dd21e9125e39a82ed13210dce3a5836d81560a1211cc00700ae135c1358e8312e64182074c00701d2017400286ab020a3a84393806722aa090c21482ed042a0db411c880d100e3a9c7558ea90df61eec42788c3109a2a1a1b6c431047339fc15c906281d3001c39a810501d2200c37a8ea8817b4244708405d80ae001402e819f021a02f20cfc19f1d42139c74f419f89ae136475d40bd80ae017443e800700ce126c00280bd033e39ac16a82bb1d4a23e46a3419f80ce126c26b89971cde0aec47c8d4a817b1cd402b805d10fa116c08284e903a6418a02ec005021a001c033805d000a015c003860f00ce0b541b6819f017a))))) (q (q (q (ReplayFast.packedGroup 6 0x141443986c9010a1c3c39b8cf9221a33ca708cbb303262d1433c83f703ce019c86e83b51fee0bd47088b4f1c2b403c40f4d8b8f9e0ed4756436788220814104841b1bee362c5ca8b4d03ea40740f790470ce231b40a7816f02da05846348c150fa20ed41fd881f133e23c44cc888b152e37ac1a084330636086c1768c2d1c2a0bd45f6410b85420e8c0858367041208147578d8b172a104482381f5203a07bc634867118da053c0b78c151d730c6c3e88dea9d5f0d9c7578e0917653abe1b3820502163abc18d8eb692cf19ec4098967103d3ade2088e090d0a07cc0b78b189d5f3abc20586851ff13ad62198ffd10413abe7048eae9d671a0c74b4eaf86ce08141d18b190822411c5a487cf1d5b3ab47088b4e9d5b2c642088ff1208e1a140f98b451692053c33c8dea9d4f256428b4c1389ee145a1b3cd3d05422dfc1b38ead1d4e395c752904718263102756c40b082630043e68c409d4f34f41b38ea705422dfc754d04703e630ec0b787cf18013a9e33f868318761f2c6204ea5881630fc0b7820703de034459b4e9d8d0a3a3274dc60f0c7a190c61e8c3b0d3a062c3f690049d2f1a8c42486ba9caf104c61f8691124e395a749c4131c213a3682481f30086031c0b080269d07076c35d4e6d829e10440f981ef0d0a034461f8e57840e2cda1b3cd3d05422dfc08583a306ce3fc48238c37187619e472b8c3f040e2cdc49380d10d2207bc620814f02de3004731c31b1bd5395e69e810b05422dfc7f88c37208e30ec33c836707461a140f9814f02de300418d8deb1c2231021bbc23506ed37ae1ff8dea9cab107c34e818b0fda07f41bc88d3112d38463418e109abf1c1c1694bdf8e5a09021b3c36708160f3a385c781085a0b9403682e8821734f472a8d5f166e081c61f904901ae031c52f8a6305422dfc208868503e605840138c21078e30048238c3b0f9e07340eb81db1c221f84085870b17be038c72b86a1187a03f430a8dd89caf1aec35c87ab1c3703f46d8470b860e09ec214823b05ca0b8c7a083f30e1618541c18e1a8217046408582f71a3e32ac5ef861500de09ec2148c3d07e60e0c3044e559abe0e8c5d9841b041208148238b4d16521044342904901ae031c5a483c703e62c640a7816103ae0fdc3e790091c222d3c3f08c611332267c44588f1068210cc124825f05ea335c11d8ff69abf0c4c6af4e0988223822729c7292111388642486be9abf10441508d3d1c12357a70fc5930299386e3048c3c9c2f09347734e1584f610a415880c3004e384e11d80f505c538464298d349c1f214c6c04e098d0a249a6afc4111abe2dfc1048b949abf357c70782091c123082707cc2d1c130f1c6f94d5f820609ec7048c2d187e362c5f683c708363fb47f8901d03de30546348c630fc231b423382f507ee1f2c6af8f310a2a3ffa704cdf7041230841e38fed124e03446008c3b0d2207bc87486250fc205b40b081db03ae3d0468f90c10266094c0368f089bef298c1048a9a9be703446f94df586ea07e41644df383de0adc158816d1bdd37c634f80ef03f937be38282309bd70cec4458999103d37a621384051096110c156d01d0d220ab44174d9b8b1e18126cbc0d1203936463e788129b1f08dc1bb4d8b81a22d326c0c5830d7d35f6350863d0d75355675885389a9701b40134c138f961f346094d49880a26426a2c0630201235645f88d49a7b101469dc31116ed34d63b4882e98cb267446486ac97fb265485342a183520804101841105422ff41878b7698c319ec46c4c0f86aa1f825fecbfd0d0a30fa150c1a90822080c10081ff169a2cdc34290490d4607cc60782a1084e214442083f308820e0c1a283d2981f07fc1018b4d082208044c88b36913322642a64bfd8822249c5d98b7f03fe2cda5d9c20504022b8a5cdd0eb052d2e4e3978490971b426c3f14b1d8d3e062c240905503f92ac680c833a932f265446c4991884e2144221498f8cf61f2c40f498b82f607ca4c1c427088125de49b85ae86130c2421284428bdf12042f749738d0a25fa4b6c6a112d925be42884270d0a101c0fa812f088525b631a86ba92cf21a44cc495b8e5e12524acc8ab13392556384822c92972664498c869102924ae6eb81f91c85249e06881f49213173c025895091f3108c1e28ff291e7012411548c38f9a36da450c6ff04592226342901e910708b411586cb0016090a440c68503e921f6039905a90cf108c1e4844090bf072c86d483995ce03bc56d48378dfe1fae01f822e8eef136458e474b83da19ba3a3c7e30fba0c8489f471d828a0b722ecc5d907e51c6e0359107034d1c5e35188408e1701bc0a8403580da00d2374c045045d170638585c08d8b408c2f646c38f7e0b72305c93f0bd117d6023837e8bcb1c2c026836e8bc702b423a45d98e960a122e6c6dd0d9a1f8a2e0c04d08f503fe02580fe8b7719e42c4856b8a3a15a6452885e8a7b13fc3a6453786420e6a24bc6fd09ba1cfa245c733048500ae38c8055005615040888f85216e0212242c5b308f324dc43144398cc6181a1c8c19102990e2603281d101350d3e37f822e867b19a435c43038aaa2b9a170c41105650b6e2ef84a509110b5639386ff05774554121823105b608ba152c70b046109ae385822e84d300fc115423980d2136404c41d380d20c0a0ddc04109c2026208bc16f081a) (ReplayFast.packedGroup 6 0x41d60b8914a91c719d44714c9582de05c461d87d118012bde206907490c319d463288e28b770bbc2d1c279053115e634f84f710b6168c28f43678ece14ca02bcaf715c6042c34291150b762ef460083fd10c2440c6208817192a015c61d87d1220230f434e85890af2425c61b836709ea209c4ce8736a12f31046008c3b0fa20ff475e9097133915e640b8579186e30e475e84f7044144062c19060a12f310461d88170d3a1624066882680af44546008bbd0d0a05c432181e903e2447c01d811f20c208ac10e8056992b19ec33e8c3b220230da5c6c58910b5218688a86850d46218420a901d220e21248848fed105e20b40b687011719218688a868510c22d125a5c84d16931e0488d48618d4621845a3c84d0d7521866008c410f9a205c5de83fd0c8630ec33d8577186e21844c98ebc8b7716ec5a2c685111916ee2c185ba96331fe484b45bb968e1a7c2a88205222a1a1457b8b19076e1a8c2bb884d168a1aec27b86430c7a2d2c58c8b490f9e32547c385bb0fc144a63f48840968f08142c18b46a24f05c42e845bb882a40747f6882f016a2d243a785ba86cf1a14069836712ad447e0f4812d03e144760ca81e686cf05b40b883669b230edc6c8511b885a210a88bc7810fd241fa57bcaf7222b1a147fd4e9782de441a57bce9715ed444e069901ca2131a0c35190f09d2f1a0c74b5107882a07ca74bc41503e6076c74b51038d06271a57bc3a315ee2b8c0858bbd180231043e684010d0a440c75e9031186d440e10e87cd080226644cd888b116a41f419c814f07c207c405a829b052a1d4c17e8c3701a62cda57bc3a3021608145db868515ee271c5a74af78d0a08140859103138e2bda881c41b22060bec21951038d0a081488189c71631440e4758995040a1f3475e8e5720622d12880c171217f034c0f850bd863641ee0728e54a0c31a8431e86b89ff321fc4624b078d064182571c10b15c63a0c5834b2986360eac0718e54960f42fc87a82ed080e3fb45838c69062a0c2c5a68bed217a09e459481f3029e05bc8808c1496531a443478c6d18c610043e5875321da3af2583c4071fda0bb4103831506162d24583842104f22ca45a7881708021f2c4c789931332266c46d888b116a0c647fc8b19079605bc0f7907b06b53fe610e907d1ff20a52594c4070d22407442a81f3016a219c85b814f02de2ca43a79051163144061fe821d0f9e41f47548294a1eb101c5bb50ef8e620902873c0b503dd435633b88d882b310242138158a18f0bbc82850bf9796081c203903515ed240613c82f3120142f605a80b92042318a85bc409105d3a0e342840703e6109c42886a31d06110285ac4030796110284ec06d047d42663e688129c2338444cc5097832e0e6a84ac6a30d7542464458338a117109c841c84b08814206352908ea0fb0ff410e83bb068141ee10d80b5052941d60b781eea0c71c14117506190ae20ba0a3c14705af1f0416b496f8d0a25bc1c94ae395c6415634284070a422ddc3cb888c872721441c9505381de3952571cae3172a101c0ff903516992b8e103820320722b8a7fcc0b51ff122be46d88af052d41461fe831b074e087419b8ea9053937d6382822c8d8f08dc20f86eb0d8e234c45f8df49183226c460503f846e0b2281dd019067140e62039035862a2dda818c5770d0222324b6c67f12d9406e20390c6a013147432d86aca00b0a5c801c3e106713fe60a781ee9fef0c6c1d583389fe719cc31286ac9dbb1c2438288309daf1d9c8454ecd81a64082761c4250616110a75fc6250b653af63a9867d10453ade20a882e9d5f19f44714b8da1022e32756c4151fd90f7e1fc8e6d11d610cc1ef83dd05320cec754c88b116539b645888c71cd93a96423882e85130f8414483389d3710cc1ee833a9d1b13dc28e4e6d85320f8419d4e578d0a271a729c86d1319384649b85b29b1708ec86e4d758fe21fdc610c7650eba1b9a4e3c583111927161da90a885bf108c16f475f8f9a398a39bc3ff0fa2207a150c311043f109c21e410b854234f4085821f16fe10447f89047186e1cdc61f8e571d4a081c34c8b371cda03443af81ee9387104406881ef02c205b44938667010e009c8608df3024a02ca3afcc01187631043e883ff0cf21f84312881f1332267449b88c90b6e1ab42a885111aea0c4c0ec813a8e6f411c61d8ff10822298c52f86851d3a07cc0a7816f18021d7c62087d10e6e30f431e819503ce018c3f083bb1c6607e46db4737986e1a7439b49c18bbe152a39bc5890fa2205c33c86150b661cdc499475f8d0a3a5c208868503e6053c7f88c37208e30ec33c860f0c7a1d7c61e89330b123aa42d9475f94c6297c4928e9b18421a0c20986a3109210ac417884110861d7c72948618c8630ec31e8c3d0b121a7439bc85b019b13dc61c40c3819a030a387c3bf0865030e06180268d9319ac29c4509829e0d0227dc93709ea16bc22d853489f314242d743678a7214d4381847a8443209c4ce421f840a34f4150841106ce38243428bb303e6411c75b816f1692087c594831b1b15087e10282a11a7a042c1b38e0917663adc208868503e605bc8238b490f9e3fc45a286791386271c746804f07ee053c4e289c10836362c18c83e3063e0c74708860f0c7a07645a5869d0b120edc2d989331276216c43684fb09f20d0410f822110c2)) (q (ReplayFast.packedGroup 6 0x1f1c40f51bd80e2090a8ddc7dd06bd46e60b38177004d46de1e083af16f946d623580369d1b19f43a98e8c8693102c1f88349056146ce0c58ba4a3632df40c38c32a35b0c943e251a786ba0d7c024822ea34b0c8c01351a39316315a8cec68f03ed46561578362a2df1fdc8b751938586002c020903d09e14626172918905d10d5e276835709e1464602384f2808707cc02181f480bb404c02e83f2a31f0be417f8bac869f01141a751838832460a8c5c06d0ee9462603691548087010c06e518583ea07cc02190d2a307105c5ee5043885a410a8c0c32507e545fe36786cb0ff545f61f9901304fe1b9a114c229056945ee023836e858713cc16184e8a2f3019c11f517588d614ca8b9c46b0c8a05028b7c7f10dcd3a3605c85571d1945b63348844a2cb1d4c8b251278c8a449a8b5c41101b60ada8b3c8b50b45262e206898aa2cb02e414c48b7915622da3bfc40d03e51dee3bd877f0dcd2c7620f8b1c9387457c4e1428987fa0a22843c4a7210d03fe38380fea26701548994b1988562c625d9c58f176537de2aa8df6855b104c156402b895200aa16dc05f05b51636228858ca11710248454fff8972459a42fc06510bd3af62008ebc924f1044493498b8d16262a7bac3fb1ffd3dce7ba87fd100a200c7b9434b880e3fb20a2c34b0289067e383819e84d701341354b0788122c1a497c691125d22162708884922301d4488447d809a11f2801d0030529458e0fa8e9701b943e635190f8a2c31a042bb86b681ff0b3c34780fe9d3b104474e515f81a22bda8adc84f211d028e0699074806310347f64009814600c4004503390aa40ca8acc8590d79352e17282e90152352a8abc3fb131d1b0e34781f486fb10b43c0883e86f70df41ee837a828b0514361419f8096067a2eac4e10ba9454e01c86f722894536318862f0c4231aa8a3d0290dd9429603581008ddb1bb485242af808a0aba8a1c1010269450639c8032a27f065c0f142af8e0a0abc117513d84060804543513b895600ca89cc4a7006544de24f8032a26b12ec019513389463e12898c4a3006544be096803b013105763e6815ca25b002c080511f997e429288dc4c10065442e0368100a20f29b41048ab4891701d42455103916a23ba004c00902b94406049873ea12f12840194227844e0ac280cc6d50ed93b1e3848ec6a00b1e9427547db8d12103c3ed4ec786a608b275fc75b0ec61b9a75bc7030e02173a752c7490cdd3a5e80e8043053937ee2c786370ba137e614082e89bef19d47464d538ec21d6437347d58faa1f643734c958dae1b2c3f14c6789e613ac392903c928721ac4a14c638e76123427440ff8e0e03fc23d80d903ed3006336866b0c0d2ece31c912695c73e5468a84a31f51042e25a84b31a51015e7cc8d0709823e8a019cae30066033402b810b1cae2eca54bc6cb0daa1db43d8492f882a20b2471c5890c2e16ca085cae30066033402b86850216223210dc5e30cdd042e5718033019a015c5bf81ff0b062cda066c20304122dfa02bcc3f04022e52019cae30216015c0668209040a2d3410d80328af31a4475b421b9796086c2bc901d20ea1f822bccbcb0836086c60a83b70f8e0fe40698c630af231b414e814f05f641f446388eb0865168607a81388af30fe43a982fb1ffd0a76348910684371f1c1fc841b081a05bc57b8fed03e602d40698c690ce21a446318c6d0ea6205c75e89931336267c45a88a511e2168c5f6830d18ce15e417d83f9053a37e4219821b0e020e8c885835a806703346fb803283db05bc1b0403384122f2c1fc8205169a00cc05a80d30182032c63188e3125e31b440b867d0ea63af44c9899b116a22942d18bed061a168434581ed18d22a5c63345a1841208145a680b50182032c471892f18da034c63185a1041208145a680b501a6318c06080cb11c624bc636875307f23af44cd88b50b462fb418688a5132619f440b81eb18ce1a7c27b885b0a3e161c22d85d718d22a5e2bc8a968b470fe417885a2952f0bec6fd45a19fda07cc2d08c68925f2a5c3488415220e3a5c4168831029e058460a874f0f421e7c0138087076e04e41ef80f505e22fb2471c20911c631b434884151d2e3fb460a87cf18d1238e10487cb18d23fb420687cd18291cde6618ec704b63972019cbcb0066318c80e8c6d0ea641d463483f905f616840f7840d182a1f441da821d1d7a26644cd888b116a40122d0c3f9029e05bc60a87d1076a087475e9019068100ce83a8c69203a31b45a68bcb0352141c347857b03e205b40b7822b182a0ed410e87d11d16354c00281cd03ae15bc70e8cc7006624bc0288879010903365de8c3f040e2cdc2d080cd186e1a3c06981f1203a41d40a7816d02de310461d8c010cee32542bd822b043a00143558ea50e6e238c4cc845b126e16da752c677104630e64cc891d911641f2471c74f0af600da066cbbd0b4203343a78753188222e634884151d49168620083fd188230042cfc6911d2d033661f8675177a03346208691082a40748838e971fda02d40a78c01187630e42aa84f70a3a245c48e8887111624dc45c895f0b3e211c41687c71d7d167e34c859f043a0a6c1f0833e8b3f168435642eb8d4a2102066cc3f177a03342cf855518710b9e17583ef05cd167e34c88e3102e19d44c9899b10b6229428b851d016a41d461d859f10c1) (q (ReplayFast.packedGroup 6 0x4b5e96b8f9b09463eba96dc21705654b662508d0aa5af12bc25d8f8aa5ab19d43398c448b2f170401b43918b2e0e425a8c6750ce62d42969c07b059e119c3838360a24b1c04892876ca5a3094c1368f06a59b4b341bf4e17881e385a313c6770ce6316230ec627170a187462a46278c4e18445c352cf8fda391a966c40d02ee011c0f752cb9cde3b941268ce2a5931a3c29952c78c5a30f2067c0cf004d4b16215839682d70c8c0b5439186460e4280cc6cb20313ade75b876ca2fb102c8be4599831e1662961cfa71f7e12bc68952c1902e1f5a95fc703059d45ee381917a9cb70fb41f38362974318bc30d8625174130461908c10998345fc4664cb999824af472d824f04ce32e295eccc104de096465c4e5b997a096c7284cc19982396c12582631971396e776824d19e533067428e5b04ae330295dc3f107d60d8a95cc61b0c4a315295ac32325694ade3e58fc2a56b058c0a652b38bca0d8a958c3f907f6288294fc55f10c14a6e94f929aa55f19dc33a8c4aa34b404c8d283f2a55b01a409c52ab8d32216a94dd29b17520bf4582529f86024a7a954c6d70d961f72953c73910291b0e06986c293db080c4f652a5932a3aba951c62f254530ee31686251875363e20e8d8e98eb19dc33a867318e94a8635390c504064a82951c62517094a861048ae0a3770d7c3dd87098e1246ea94fc2f505f62bc294ec6950bd14a6e17b82ef15e94a663458926a52f1a740c581fca52b1b8c36887e29ff33fe419d5293846e3c6a165c2ef0595207640e88d8859709e4165529184d637d4947d0f7006d1a2634487d310594a3610e8b00a5171f8492e8f4c9d5343dc47981ee8a7702d429d43379d520cda944c21d1d1546ce3e68de6a10b421416e51b1a36646c2360c4070d81497693e925d183d49f63e6927c97671a2c5d94983880e260a6edcddb1bbe203c6dc5287840a2a1a8d9c1852365176600e83270bb14a1634585d0a4af035c926c16d03dd0f0692b83c11815489e0069226a15b402c8564ca5994a09bc9264db59b1236d41338ca4a507367c6c4824f1b694a0610e8e6685bb1f0c16e5277847e45e403881dea16b1a3c0b692769ffb3ff485446e9879605bc57b90b507da1ba28cec411233949fe12d8eeaa46725546fa90f708fa23cc919527d8f96306a93dc0b520390f0621783c0a4f30fdc19d527781b207c293acbdb074a2f72869c3fb1041339602390d286eb338c67284ab19bd0afe15f8374a4e724942f552718b1211742d748e382aa238a937c27907fa17da936c67d11b145ae3b5916aa3bf0c6c1d491dea4d70ffc4115269801a00740be5267853a3a5c0be4333916217dc19982968783495c1e08b78a4cb1c1c3f152638fda1854409526187520de292fc5910ff549763e78c82a4b70c6c19c45998b32053292cc7d10cf605546f550918f020b92375d0910dd5495e1db83bd1711475e21591d69b2318546c8525586620a52929c31b1851494601f8230a49f1bfc15a51b58ae646d2926c2631b250a9636587de809b0134152524b8df61f7a924d24917fe0ed46145249874e0eb4605524788b2114c2e75245881e47ec2205243884a0c2c8195241881e48fe4238ed6a47b0f2c845429987f20a62861c2e905ca01b48614015802a002c06e52338d0e14ec33685d6a3cb47949195239881a48e291dd22b007e0d6a91cc16f0dd22bda5cacb950c6218ac6344b95974618a45ca523786162dda8f2d1b723c9256628d89591d5d48d6185843ca46746dc614481d8caa17b2246c48d09e10a2e145881ca3831b7436a87faa08311ac820498d98a2470462448cf919e2632918c07105cd48be10b821505c9362e11d8d8b00d60b9a916c6a5108948ae1ad8709045d48a617482e30e5a4552833c68720cd489e00580faa44b100c5bb51fba3f624ba911c62b1901474e847883f0dba1b548e9437186e2204a910c14f11c5487e5548aad004d4876805868f15591ba638486e906b5486e4ca898ea433264c4c7470986b61c241af5217910e24d428c920f8cba16ba8c7d18f241e2fa28e1d0eb238548560a7829ca34f0d7438291a6a42710044c7521184f243aa907c2f905e62f1a906c06b0339482e13c8294a413109c903c84f216943ae2008ebd21d64592902c7ed0b1218540c585ec9dcf099477352038e021bec3d64cb9999a32e41328cd28a7b1de429e5201880647fe4278440a3fb198c2e851fb86aa0a7270bc691053a0d544184ccb999639c470b8ce49997332c12d82671c9d47e6154835aa3ef064c6c543c3877e0f0c5c44ce999d23bac1268e7a999732ec1278ccaa3eb0ec41e18b7c9a5312846844cd999b233a412a8d28a3e7102c0bb80d703dd47c601d8094a3df01940ce51ed846e0ec476f51eb8fba0d8a8edd1db19b132966508ca504ca329a8f4c73100da090a8f3cef319b2098c73251e587662e228f1cbdf21de20fa8f0c06722a9477e0c28378a3bb43bc04e823f00e218228edccc9049e34a28ecc3fb103d475e3fc88448a7b1d6c29e47838f0641fa8eac76b0569474e35287faa3a306542478608a39f08648d251cd847a405a364c6630d91472e13f83f2a39309e414b519d81b646728e3c55b0902152a8e2c6390b1e43fa13ac0810e7209d28e1c11718914006191900092cf1f2c3158966a3833abc4ac8e8c86ef0b9443f8376a37f) (ReplayFast.packedGroup 6 0x94600482510c5a18c45014251801218b404b80090c520d2c56340978862002424f825108620aec2188251089200241088d070936115400d801308b218142c18097039635c43148a7688931a8415dce4114fd09468f382510026126c00d8d070422026422984551f1a1b64368801b002604c479584491d220aec12a8ef48893114c22a82611e55094622a8009096e0844683849b0db21b4400d801308923d8c04c81311e7209741288ea105763bf2224c009096e0844683849b0036004c2248098893f18b4543444988aa049c7014211801211548f38211093e12dc2588fa8888f0c542224431801217fc21891e7042110c60048cdf095617fc22384531b7636f435885ad08921eac2184dbd8f4a111a6ddc00919be12ac2ff84471a0e114c0988dbb0f4a10c62188f2e9b77111c0048dbb0f4a11226ddc0131a0e126c093800919be12ac2ff845307220e246de81f91c6d337e2ff8d070936115400d801308a6389c04c81271c7a36ec7a8838903f238d22d6c0091a0e126c00d8013012e07440eb8cdf0c5a18a42d64e3d88aa114c09884311e55389e2ff849b0012389c10845ff8bfe002425884b7093e111c22a87a70f563ea22ffcd070936006c0098099088e002424f84b7096211542ff8e3d08621e9479c4e3d88623cd22ffc009096212dc24f849b0db21b4422a85ff0e7e3ea22ffcd07024e002425b849f088e126c22a85ff0722380e6e3845500260e240fc8e3c8bff12dc24f84550f4a3d8a223c4470012341c009801b0936026474a83911c86380a1c8c49b1a0e006c2ff80130712026400486d90da21154229910d031a160c0a0860907213a562298e95093e12ac7d14e9588aa114c7c884b71f6d390e2238d0708aa114c09884311f41380e22a84531ddd35c6229845912c9337e30f80088b5b11542298ac71c722b3a224c4530892127c2558f56889311542298f63096e3d42223c45508a6337a108c45508a608447c684bd1f11084625584a51f29002624d86d90da21cfc75d8e950026006c36c86d108a60aec0048f9b04aa3bda004cd070026006c24d809908a63e9c96b8127225e3a5436886d905763aec04d8231065a06a422484a11e0e35c46eb821100c209447b881d1088e0d447218fd31c0616b40044fa780263a5400d86d10db2115415d8ebb1f5e095477d4ebb8026006c24d8d070132115422991e71d763e2c79b8faf026212cc7d34e9589361b6436884551d2a4bfc39f8faea5ff115474a8e9f08a63e2c009801b1a0e126c04c84b31f4e04c41308f369d2b004c00d849b1a0e02642298e9523ce3aee96b81311e7e12847964e9589361b64368873f1a0e004c00d849b0132114c96b812701363a5475d825d1ee207444954e958942098474a52d7a5ae3e4c2508fbea5af129c24e8f9aa3cf126c713c6d90da21cfa251cf2d09463cda683c45308aa479c71392d10f4a341a968d2d7095a130c25c8f8ca3cf389c8f387a525fe4b42982c6a50cdd4bfe22a845325fe4c0e24f84ab1a0539062408a70843f100c10f4e279c4e3902968c45508a64b421c8c391159e184c56352ff99fa47f625b8d0ca3cf11542298d069c8311542298e411a02342c24e8d129c8311542298e41095212d47c54e4188aa114c7c984a31f4d1ace3428e408d63115c22c86b10d6619ba713ce2708aa114c8f34d29897634a28f3d19119fa129467f51918962127c6844e278972389a8a2c09309d5447e4278a869e87100c2214e418d46402a713c45508a612fc2568f88807700ec8c843859e86179c71340eb870a03aa71fc12d23e138ee03385fe9c73163c8fe8d9a956b2ad471c8e3b097a38f40fc8dc69c7738ec0fc8dc49c731294253892a956b2ad40fc8dcf1b9a12ac6e14ab59c8238e42558e3e945f2ad40778a2e807300e48a24fc58d063f1202dc05b0a863a0204fc4e303b204c404f46efa542431457682011681118637785a50a1e118282fc50f0de2447c2b74fc588124bfa7dac067007e02627b4c4af0065344620381ee9a0f341c7b48d109f5b0a4c1638a069993479c12b824b1991337e66f8fad1f2212c47da4fa19e8a3cec24f8f329ed33e4425c8fb49a0f341c69084a31f41341e24f84ad1a0d337e66f8fa1093a3f1266fc47f094a337a234c0d3006d04fe2348974801304fc0044f5d84963baa777cf69093e3d7266fcf99093e3eb266eccdd093e337a131c263198633d41258cd484c73bbc13182571cb93bbe743824d1ddd11a682f8468a603019c12152ff90ae20b297ec98923b14bee31287cb0cfa205c2c486951fe625744af8935132a16bc40d850d10b54be620488551dad4bde1d28432a52f10b441f4e11843a00126dacc610fa23842652cca51b69481634e9204a24f1a2c893522f883e4a5a6a5d22f1a95400e1fe90029cdb0ff47364df3882237ca97ac06b21b54bce20691b9239e0d8a978d2d725863b8e68084b31a392b0e200881e93db08244f643918c32188c561416382c60e42670cce1049a3b8a977c70706dd4bb67578af4a2f746ec1cd4ced808e0b4a298c53122f533ae67584a119d94bae7ab84a31ec54b6696b92d19a024b6468e4cd1a5a2347412a8cd0a5d305bc0f452e7803a003c06e4ccf8492097c66752db84264b6a972c69110614b8e32284f0a5c30fc4190918882d7164c0b552df89763e4a96ed1b903e5)))) (q (q (ReplayFast.packedGroup 6 0x104c53f86630d4a3fec32544138012298c2188367840627c2118c6770cea2a341b38a6a802703e42d6845514761b440098a7f0cc608c4002821d082628422d6ca7101f22a3451d86970b5a025604a86ac8b5b1b44371860f012e11243ef924688ab28ec538869701f21b44371845308b2211c3ef8a8d0f9a19dc1ff881f133a23243568ff30c1e29dc04b85ce812b265c4af401b840e006a010c7670af1006e07c89bf003602544f1401b909e109c00d84070881006e4e88697109e1b64368801b0026008422a8311061608bc07d89b1048603bc6ea8dad1b3a1ea41278dde88ab206442786d90da2006c00986e308aa26a41e583c9136e08c43ef91550f9a115e76d8f4d04923c6a22ac677109e109c31786ad12be265446c8f43136d03e622b85ad0dbe17fc97c87e5109e0cb4368845500361b8c01087df01f21f347de8de70a86081c4e847e5957e15744f146df9c7e115a2d6c2030b5917fe2ff8a708b5b115c2d689f1022e28ea2ffc55d137d16b6213884f080e17fc2d686df0aba045c52046df936e18361e589828b5b27dc2ae89a888af115c213884f0b5a2a8c2ae84a1139916b622b884f084e158c2aa89d109430c5481b44578b5a29aa184c42707e5025642a85790ed24be43488415004240d48b14025804a2a1c18480951c6e407204ac01b0db200945438407012a12844338ec3209e296c1a58ac715ae115c3e58d708943009488f4309804a2a1c42784a115ae009454380950696101c36c801b10ce0c2452d904f08ae10f493e8d708943009454380950696167c94a8855125d02560128a87109e025222bc6d10dc61f7c4c587dc812b00945438407012a407471b8315088a110c8fd842307a502565018025150e006c0098ad709420c544ee809500fa1b640128a87080e3b0c00d824300260c44368822f143e0c544ee8a3308ae114c48091db155a1e743d492c88943009487a8a86804b0094525842f250e277489e8a0302de1284720434181a204da012ca9b15ae0cb430686df0da2009400d80130dc600847218e35158e1f943e8834102fa34ec70a876d243e25e4703434195362b5c71a8ac70fa219ec721832d085e183422a83b722ae37ac4cc83dd0636222c49b886919be296c80383411c4e2b3c3f481970c1138d6721842f0402280c0b884a11c69390e4ee842f250d2a6e2178a9b250e277254dc32d00261b446cb8233143e0edc80e842f05f6087474880091c822a6c1eb85811cce04ac7214e91853a1054348832d004a3a4493383d70b8e399c74ac92f0f4220c2748c32d1fda076c56392950f9e3a2a1a0c3b707ee18341a08261102134d63e7900699e71a4420a85791dae33ca209c4131a69390e22a8453001213ac54d468d843a0bec73343678af61a341b34e41801210c454d4cf38ed2458a675cceb25d633ca69dc0250026104469d4e3f88ae114c347857b01a614d269dc0d1253205f40f74d2d8ed242da55cc78105d110f61e58403084e0c5421e460d829e0a743068a030da21b8c22984591572292c3ef81551a752ae63068a03157207fc4ee4ab9829e1dfc331921d053a2b5c4c58ac70f961a3c37186d10fba10340f7860d140606f436f80d112f21db455c8d2c9bc3053c4bf4ab9829e18345018ac702aa292c2068e3d155a1b7c368801b053a07bc71f80d1023e1db44bc8ab915ae2b1c36884550dc61f743e58de11f96150c7dc4e3d8d1e034c0fb4e378026008497c885501ba1da42bc4e3588a611649424dbd882a07da6ddc403206934ee563868b0bad18366dd814f1a7636f4250ca870c1e1b4422a86e308b20a7470a8ad7155a19f471a8a5b082e0ebc71b8a4b0fbe1f3446c92fd13321fa43f68869159e205435284a103aa183271bcad7155a19f48af898b143e2b1c3e582fb1a0d38d614e8ad71c2a2ab433e86e31c4e0f1c190840d13161c22713ca8715ae183c36884550dc6114c52587df076e1f3446c899910d2205439a84a103ba1ce454d858109d9128639a845508a63d9c7ad84a11536160404984ec9c2b1a3c85f4ceb99d612bc25d8f509c071f2c6834dbd93ba4a1c6ddcd3b029e1b4400992151b760f246de8403064223e41ad8311045d36f60a78d3b242a36ec1e48ad70da2004c3718a4b0fbe1f347018311143e08cc6de4e03a42a053c69d8dbb05bf101c16f4dbb95ae1b443718e0314961f7c3e68dbb1496296c36c86d10036004c18583111466413c50f8233043a08dc7304e038796100c8ff840307961b8c1f6834b0e1136ee6dd91ae9b7b0eec9444dbb95ae1b64368801b00261b8c0ee83cb0792292c3ef915504621f346d4821d1a7a287a6d4ce771cc2094c6634d719d864a4c5194d3b829e35c420381f30d1e00840098d1100122a6c2188d3b01b935c60048a9b250e10c44ee4d0787f6385266fc3ff201e318253fc691201525e656b8753143d1ac62aa88608bff0c54221449f86c6076c1ae4097812e2a1c0048a630d161a443478a6b093e160422485ad8aaa29c224fc097150e081c4df4449951a29dc04b8a870da21b8c3ee8625256d10c622a84530b0245121b3c45708a60d9a1c8c57d21b10e161c285470a82368a1c2cf030a8636a204bc84d0d7e15f404b42bb84c209247834251870a3cda108c6a10c09025e019800984a2025c10880090f520e444bc40098012084412886b11d29) (ReplayFast.packedGroup 6 0x2202666c215042611246668cda907b2f7c877883c92b31c94039c0732079198633e84f70cc114963a9895888eb02b42928474a2cb0a7478185c71d6514be352858f0a5e2eca8b1c3072021458633b87cd131223628a2c41525c944f637d86f9105144be351867f0e7e19042be884d0d6d447e007800b034501360268036a20b486c4af47698ed222e286ec57b08d137ce8af8df2999b0bb46664a4d8d0e293286cc4ad260534a62598d2888c312c42304fc186263f02750c8471d411f0e10c87c29d0310b47404acf8df64392294c529159d430637f92508013103400443ed87da4b8285fc69b238d42562009164a113262c966504587464af2807c41f23bd402e3528d7510811b8e3528409084e1b8a37bc3290f891b8e42586f70dc53e9e2c985d09f4709ec8b54f93864e063c86e4d539092354a7bfcfa71efe10447d182ed042e084c15880d11f26289c10289ae9f4f3e9c7bf4fc181aa47527d3cfa71f820bd417b89ba9f83085c10982ed12f13ee63c688449f4f10147d1c21704320c224bcc41112f13dfe1768e59141a0bd479a8a06804b08540128f7f1dd6093c7a44f7f849209847894ccd842a084c224824904be333276bcf7f1dae040c4ec4fa1874a0c6c93c4f9d882a48fa7c9c2ed1e6b085410b8f349eff040c696c01f10aa4be420486911a5a010a74ac4150d223a527b1c79d0f4e15e27aec30105fa283276bc103003e1a0c20a8e9310a63b5c8b14f5786aa0f427a8c6a310853d363c487a305cd02f642980bc93b32764104820713752766541820513b13cd6216909080b7150c02d4f238d463c8a5a5c6a316953cbe12482611e213c9633d87cb0c2a4bf2791c84d22c13c6e18d92589e0f19dc8ec4f03909224ba2fdc5fb0c9d36f63488dbc9dfb08541098e7b1eba3ca277bc7851ce93bd67458f27051e3dfa72cc4271de929362b9917488af08541098456948729343e68a429b53085410980a50f32098a658cda919623ba41268ce688ef11dc72c4025842a084c0124d619d960954730428d9d0e3c941468d6099b7336c1268ede9deb101c8094eef948e1f345694dff93be1f344d94cb184be092466b4caf996207040e281c7195d32c66ff8cf1037e32c26ffc1c3037a37fa74fc41101b935563408d548ad71a7c2b540bd8022007c7498ed701b900a601480bd1d3d15ae27b856a9ddb15c435f4a2b81c6039451541058022007c08280dc9dcf0b1c5154ebf8022008c3478ff49593085410c92c4949b29343e78ac894871f2c5214ebb86364982750c7591d42210c331866b105e0fac3a64ea187ce0fbc41786670e993a7654385c89d231fd46b84e818f022112721c72511f9390696892f1232238fe9818cfc92d3062c1d587ed083e25a21afc321078e0d7a71bc8170cf61f5a71ac5190cba16c2713c62908ba19e42db4e0785e242a26f5c67908ba147a6dac6fb11991bde37b88409aeb1fd43f786e686670ccc9354d738d46214421388409ae31a9441e4d6b88fe161c3024d659092103c4164d538d461a0c42086f71085352e3e683b725f934ee342909499c315fc35f4cd3926e225a3e1c7230f861b9a045c0910116009a3a1c4a70aca42e474046f78e5220bc3a18a3a80731bdc2d38038999f01bc82d4c6b806e11f40024c69831e064c0674c2198221fea56bc0470a620dbc3838830959f1d14563c0ad07012afe41f85c9084e0f3a004c00925b92ae600492f2955b00248be4aa38012473a54dc00923491a260048688951b00248dc405d80120172543c00922dd29fe0048d7494ef00246a54a7180123a72535c00918411dee004877a82e700240b94a638012354a52dc0091d7d1f5600487d49497002482240c38012030a4e1c0091385290600490c08fa700243e948e18012238251dc00921111b9e00486e6804f002401349a1861a0b9a02dc4a71342016a122c069048928ce2c48a1f8cf636d2508c04106fd280e4ad860493ef1c9c8f049f1a54a23aa293c1f70ba2174c02387070a4e0b4a4f1c4272459033e00480c5019d25f600480cb12f92776298926510611ace30e86b293a3003c88249cd98d6185463449bf937e27346b5850f1ac9273628985151f2526fe7e08d730a223e72359cc5718b6185c5c440098d6600224dbc937122d26c6351883c935310ac4214431884610c24bcc0d105611f961e2908a8dc7212c8474431878a14da12ed1db049a099c78940a5814a10c412e826104923bb2218c43104963b9a0f6c3cb03d91b7e46c861b18c91b66213883e8da307740e886088bff109491a45ad9a3609347824459894e130467e4455800a333c670445384be09241308cd2889339447338253197910c676f824f1e45104e0928002804b39ec76782551cc90026004802486cf077409d4231925e171c14e410b8216015a07cc3212455025e2578cfe803722944b14013885a2ae2004c209012e006c009858101f21a9c5388a63001218b41188431151a211c53f87db0d4a1922118c01b00261604531857b14d6114c22a8a3b046229dc94a845d0f9e3e92118c3670da21b8c229845902e21a2c2eb829d0fbd004e0098097884e213c250801a8027006c11880f908a6116400984130b5a025c224817b0ba116b62098a8d003608c40098a7101f2183c218c6971c7e29ac4308a1122be0d9a209c01b0462004c35388470fb6)) (q (ReplayFast.packedGroup 6 0xc5450687a121be1afc88881dd15910e166d38da10f461e2c1c246e184c6084c379825b049a1e746c9426380b208541098ca91942328c3d1879d0f161db2107c92d10b9007e02c80bd061a0064109801f02021b841318131041e25c46ca824f1bba1e9c3c88d6c92e3098c4b880bd062a0c3468d8a6c92e302f4098830d04122d14517420f817a098c09586e1061a006400f810100b208541098e5d1b4e08744b880ef041e28924b8c20f147d098e370805910ba1ea413146f380b221743c887a90f9225c41268ca90de634aa4b8c215042639746ca86f31da1217610a821310b9098e3708262925b1e9c69747c9842a084c7808005049a345a131c0bd061a006400f8101026a034c1098059042a098c1d18e171a5d1b863708e9a8edb093c49646e1817a04ac36986e10f920c4c3b680110032008c3478e150d8610344b889751562076486786411fe925d610480bd061a006400f8101062a084c2a18a2f148e075c1da821d1b1125c63e480bd0da61b84189876d0d8610343d0830d0032007c0808315042629b45138a3701de08746ce492d849a349468a86f3194d2206109825b19421bcc662485d8e6e2174787824d1a452176133824f19a91f2620a8e95017a1b6c3698215002200643728213203a444c14e812b025e3d8c8648cb9234213cc82c87b99c8200ca107c0bd062a2bdc20688810a85016602c884700b21d3c2bc40598e9e02f418a8313061a01643ca87ab041e29b45138a0d0f921ee4092812b1a6e1f9c541855914be024c8da8ebe8fcf00dc36980110032355485784df0c86026a3dcc0bd061a1eac00c801f2286034c05e420f80b21ee442680bd0626034c10747b990ba02f402c87ab062a1ee44968543017a1d3c18986d30022024c83a847b006e083a3dcc7a70f56085400c82131102255c342840d0d721f9c8678cb903b61ee242ec059109a02f4189874f00b21eac42e86c9041f0824107492d817a01643d5830d0032007c8a1485d817a01643d38215042604ac8228cb901a6385a3e4c0bd062a0c4c50685ad95121d4c533420f95a6083c50d45439de627b410089fe841f1d4c55440598e9e02f418a82150426083c2d687970f220974092812b10ba00147328ecf1b3a355c02c87c91d56150c53682090e851f261098d57000a1b6c00c905919f6135c01b86bf0f923b1242ec0bd0426085412e812502560c541898d77006e40c48838cfb10ba24b42a18f05049e3f1a496cddf049e36b242ecfb7049e3bfa2d6c74f017a0c4c1098ed91a6204c4092812b1f9e37946bd82930a26285c50a8543006e33ec7dd420f817a0c4c1868215041e04c4092812b0b5a21746ea8d6f1f5a3c1242ec0bd026204942d6812b0e9e0c4c109885d1a7235642898a17142a150401b8cfb1b95217605e8313042a15143798e9f142d16b610a8213000a39943798d9c841f02f418682150032084c00f825d0f5216b41078e650de604046ce47c98d562aa2379c0bd061a358a107c213042a09743d485ad017a0c4c379820f10ba285c50a85450a261f240908c9e90bb084c10a825d0f5216b4379820f017a0a4c64f81210f92151455d8753153d1f26656824d1b591bce36d86d30e7d083e28386f30426085412e87a90b5a33241d1849b1ab61d0405e831506260c3408182ed041e283450b8a211346281c8cb92b121521dcc4b8897511d6217449689950f923c1c2b74d5b842a084c12e87a90b5a1d3c05e821d05263c5c2a08d68993f327c1268d5a9ad3034c23484cb1ad13c5e05e8a3f1dcf103436145ad842a084c2d680049adb08547e68fe91bc63c5c6b1c5451dcd35666f182931b3934de10a8213000a358c1498d371ada0b1c6ac4d639f923c041638dd09a3703bc513410b9ac63dbc2898f8080af015c0858fc70976346a3f3c01100461f9c323817c9de727b45414cfb8db60912664ccc91de63a3c1268cfa9a5f08541098f171da609346974f1984122b4a6bbcf51049e3f1c6bb8f191fc13d4610a8f50a027092c7894f7d9efa3bcc1278e8e9c2f02d43d080bd062a1b4c372909f228a385c14e901302e21f8a84fc0bd062a0c4c18682ed213e4ac442689f1a1be106c1048433155227c456950df8412286a84fca27141a2a24533827908021d4c8768eaea0271e8470b83d69ea33c5c7828d5b1e330a4c2898a149a6308541098f191db209346984b9b88023abc3a98b9a9d3f0a4c6ad4d57800a355c2898ed29d37085410987a10f3a097612e91db1cca096c7674d2d8822404a35bc67f0afa190435b40bd9cb202f2632c67718ca31824d2c3bf1c0502f605e89d881f7102c60840bd817a269407d8205151103ee07d90df13492ac62bb8d550f421afa07dd11501f529ee3218a2a81f703ec10289a49457213469d40fb8da61b9405e87df134a004400c801f146e1f3453d86430c8e29cc23d8a5f169640c407d8a2b14ce11746df4a7b946e1f3434283ff20622ac4533814f02e219f4539881f133224dc8038a7b0d4241843d586ba95631a14008801f03e63a7c4ab49df885a3d424e4c999133e222c4788e9a935f0edc1fd8f75213e0f7455849a59cb22692082c40d02de041457b49a5934a26bc5a589d8934b02f44dd841913be0bb44ec82010d0a26947fd8d2d0cfa40c44e44d2d93be26cc6ff8cdb876e341a05ec415017a34b44ec40bd817a) (q (ReplayFast.packedGroup 6 0x19ec859915680b3183c31d86410c8e016432a46538cf61db202cc60f0ca624d43bd87d500b2080422584511e061f1c2d7867903fe1f5e534911313791f563bd86410402016453a477b8c76190432989350ef6183c34e82010faa19c43f38acb14ea19f43eb8aa48fcf19c4228844f1c6e19e45458aaf0faf15c41c947d58d3a080449a844b08a21ae440b8acb15161f4e2d8814f12e51dee307844b08a22b043bd8ad10f931f2c33d85ae8ef71f243bd46538c8218ec307893f0fa6194c39d8ac10f9319e455387c91d9a07fc4ea47d38c8218ec3e9869f0d3a2aca3e9c93f0c1e1cec560876d15a201643e4c20114f90e1e21583868ef7183c2258451242a16c23b6c44b08a2113c40b87cb0e8f25dc431473b88a211340c385ea8cab1144226844f13f627e434e8655127e17a490287e913d243e46b9884913de281440b91570cf6088232ac44b08a2113c49a8e37140a195433c89f322260a744d3814f040a16d44f787c71f89195622784511c6e28143418935089616bc3e387cf1aca279a2dac5b50caa16da23bc72f04890aee15d8476856709ec1f483270566458c02280228d73113c22887d68b2311ac322868702e2449c35c902d0b26164410980c901161cec2794745882203448b146f3875e0ecc1d58b748dcf2c9c1038c288dcb05841c2452b8a564afa371c2f304f23a3445b90948713447c1c446db8b9235c40d046d3823e47c2344c7010e8a0092008c0110dc516b6008900a8ab3004474e408b8022022a2a1c01118d1115e0088d74870f00446a94385802225f2067c011019d0026008800886bb004455c435b802242b21a6c0110d110b860088a8c84c700445434239802229fa10cc01114d5085e008877a82e700440b942158022298a109c01114b506ee00887d4820b004452540c38022030a074c011138502f60088a70813300443e9405980222382013c0111475009600886e680470044013401fa2ee20b200cc42d08560902008c011109a008a008ce590a8601641df8011003e08541098025014a1b6c36991011999004602c8457003e08541098025014a004400c86e5042e3b5c05e924b020a33347338edf1e4e08e40dd809909ce0e1478e849b1e421c7c2d2915311ea428c0748e25039605045214105877e016205ec1050179085e05e8217020b102c0824217842e016422b801f042a084c01280a50dca26cc92583b51bfe3c9a10bc415017b086402c8457003e08541098025014a1b9405e8ed724963fb413140bd8426085c00f8215004a029401187990566086405e805908ae26cc4d583bf250102f602c801f042a084c01280a50db61b4c39f8093070d016672c80bd00b20866109802500461b4c372821906b60d740ba915c80b3016400f82150426009405280230db61b4c10b86e507ce39642ac840b081e28343cc873f012633346d483b10b5a29441a6874705c232c22acce59017b28dc02c801f042a084c01280a50db61b4c39f80930776333202cc01f042a084c01280a50dca39644dd8ed715120164208840d141a3d7405e4059804a004410c855900b2007c10a8213004a029472c89bb1dae2a242ac8a0d1eba1b9405eca372496087405e8e768ab3007c10a8213004a029496d879900450d360ba86450d710b8654487cb14e5009601286d30dca0864109840d02de167c01891ea804b396401280230da61b942ac87df069a007c10b8213151228dc3798799017a39dc10e82e114191bce1a6855915121b4c37287df017a007c10a82130dc339dc774824f1e8d0d3600f86d3042a1b9410986e1069a15643ef8cb102e2290a35cca4d0cda410222ac21d20050d361098215003e1b840118ccb0f4a115436d86d30e7e1b9414e87df1962290c345864521fe0d3433486ab0d723bba370c559085e0f3c0eb842f0746008c426842b13b23c641fd8d2d1c2a27c22acc8470045115e17d8f7e870f0efc666434d803e085410992ca804739640118025803e3dfc17d82ef1e6a289a011c01f0db61b4c10a82170426008c22b85590dc20f5c1ea834d004a33a487191990e7e139c26c83870c11115e011801f0db61b4c10a82170dca084c2ac86e107ae0d541a6802519d2115c610873f1e9e139c3ff8f448dc3008c00f82150426075c67445758afa1afa2acc01f1df90e1600f8215042639ac770824b1e3d098e5218e77003e0854774824b1e4d00e60fc8e288047007c6fe8215003e084c6748efd004a3bac73d86db0da60064011873f233e126c27384d91e663d1479d803900c21c7c47a90a301d212248a48e2b0bb63d3c0e891a8812b19dc31686970ab20252107c575027502f63e68a3680b305bc915401f817a016400f8125041e02f400f81251d35007e05e8313003e0c54506838504c6024c10089e484c702f41c285810626007c50b8059042a098c379885d0f92369c3c885451e29098e05e8313061a007c5038a1701de02f4189801f142e0e142c0878b0dc21db43ce821504c6099c6d2476d842a084c0028d850a8a397a370c78b0f3a02f41c2858106260c3400f8a0704261b843b682c7000a22047644385817a0c4c00f8a1300321b6c82c830d140e285c18a8a0d00b2085407783850dc204c4095892d1ba2437c2a987e7142924b600c80bd00220c4c186801f140e285c077821500b21b6c82c83850dc2026c09882371412) (ReplayFast.packedGroup 6 0x112c2278a0f0bfa29a2218c43114aa3abc50545499032205c34e8451089e152463a874710b6218c499818b0f92295c18a82de8a9301642a4464184360164347873b01463b340698ffb203a1f5c56a86410a932b142a48a488faf1a543a3878984122a2a3a3c2090e8d1cee10d8f9d0e761e241a58207041226f23e9c6af13691e2639d8789040e27823c4c695022e081c4e9854913691d1e53a854914711cee02c89db15aa190439d8ac50a92045c524473b80b20d2c1028a848d5f19ec3c4464180b21a6c55b4549902e112c228844f0cf61f443a3447988961144227867308f1086e10d80591402152433a89f30cee3e74502454980b2280434a8451089a15243f4929d0c8228142278451258224fa320c0591402113422885490fd24a7481289610d2a105435686af13e9152602c8a010c8228142a4884b0e2d152602c8a010d2a15242138717841227ba2a4c5790e9e105434880591402112c226844f107e1dbc4fa86af0a922484103888703ea269c28b80d313e51abe02c8a010aaa48fc4f946418c8227a440b805914021a54228844d0d5e062c2f54641902e0164500869508a2113c320817f0412209c4f7899d086223644f346af88a2113c4a0464180b2280434a886280371ab400d85188437080c10d45fd8ea6147a28dc6750cee146a10dc21b00b22b14100869d030e1cec542893f0bfa07fc4ed45fd8d1625fc0a7901f016a101c21380591316292494c86c3143a2aac2fe8ad51096422c497882f08860e8c3e3874f05da39b22fec8170bf9185e082914a8c1710543488ad71b7a012c0cf836f0e0645122f4c14f1c290dee02c864115090be611b837a8437080434e873b0c2e24fc49a80590896080c5428ad5053a212c0a7892f0f8e16d203fc44b08a2113c44740598d5e0be453782f90fa62a2c88485511092086c03f8a7d00b22984309860b01de28a421689df0e2e1dbc3f485e88c1701fc17c8a7d0d3a1f4c54591090aa2212410d805914c2184c228844d089e152c58e892314a6409430590f88fa7086c03f82f914fa016453086130d3a194a10dc2f90d5e01fc53a8a2b2062086a2f4c451089a113c34d8549128617a22dcc451089a16e2357c07f00b21abc4288e830c9a34ea357c8511a761a141c980078d5e1a144bf88890a4211d400345fd8cfa218a03fc07f0aa217f4350868522b101fe3e9807f0bfa25c431a860f089611442278685111225fc05a814f0fae274c447c679110314644db85b08faf25bc2fe47d380fe17f435086850fae272c2c191588a372abc76689e080ff17f44b8863d0c6a183c22587d712fa220428d8aa513e601fc48689350f922abc3428fc512fe1f1c0a785b48a3722044be85fd12e218f431a860f0896113c3e989f900fe24344438889016a146428d867d0e9e2c1c56547d38bfa25c4307844b08a219e444789390fa5223e4be85fd0896113c447488192fa1f5c2fe89710c6a183c02c844b089e2a3c54a867911022a743e48939111f223c44448818cf217f44b8860f089611442278b071f8a1d3c3e3888092fb01643eb89a312fa2a3a4d1c7d70ac2156c55047d78d0217f435088590aee1af23e4c44b08a21f222fec2f900b229842fe89a30fae26f24d1c2f912e218d453a89a3151619ec307845108961f2c2d78937133226ac5348ebd1c12283a4d5c2f912e218d453a89a3151619ec307845108961f2c2d7893713321b0c1fa898e934717f42a886a10d0643c23ebc55b14dd17f617c8a6f12e218f417c89ef0c6a29d430780590896113c34f865315161a0c0ff87d70cf240742fe80b5122e14624bec557152513fe27f802492ef2a941a589f292eb112c227867d1d4e3aba4b8c6a10d0a2d1a447c8a5016a1462431c451089a218a1c3c7cf0b690be617c9031111e2abc88491650aa20e1a447d031111e0be44b88aa5109a34ec4b6821a92e318a432048b7822e262c4fc488f80b20be48188a8e85a7124482d86cb00160b4a17cc2f9145513164268491172613123c4c44b08a2318435cc7d12165182e3f485e88b731ae430544c58efa26c203fc44b089a01fc26242f9916e141c17c821b909a1a1435180590f121df4248888f0b8a16e410d914a911f112c2268f908ff707cc0fa85e3000d1e2634286a31362210c1f3842b03e607d48e08ac7000d0be645b860f00b2193488a82f91cae0d6c3fd42f980b222dc32691150c1e0d6c4478059116e193488a86a30c1e21345a4835b0f1228b45228acb08320be4496c7cd076e238633e8d068f13112c228844f0cf219045688a35149e2af43e780e70b5e42fc48f893286b72134342888d0d463c0c2bc901d192a1c043ac87890a520d6c4d848b78c1e141c31e8635116e27e43208689140922de30786351cae141c31e868904161fea447ca9d0c822a523fdc9d30c822782344c685109a1a8478185790e021d6422b89b10efa08540dd909b0a520e049348dbc8bfb112c228844d111e24dc2d8814f02aa06f43bf84c5147911e623c85b0870f10543428059089611347818849070e03fc2bc8f911f321e244d8872f0f761fec34485fc9103145c4db85ae90c71ae449f85ea90bb266c452851e8fcf113422785570a951f564f78ead14e9185e34e8451089e185c71b893f0e75016602c83908ef7216c90c476d8d02412a32ac7f90c11190622584510f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc7c785490fc514be20880d103ed0c3e02c843106962a14102907513b602d440b80590862112c228844f01a603445558479061d11de8068fa08863006c21884770a5e17f42d886910022407414e801b0412080c10389ef0faa26f43728623091e00ca2fec415247e182c225844d108e3e4206cc0c901b2008a2dcc3852039152637d86f9228914be3128aca88ef10c400d854908ee3ab430d8ad088ef1524307852f176611bc23b81950322008c2c7868b0d4a19bc05690748a5f15243168bb3238a1c1c0b88a9d1b7a14bc6764477976605c435291211b3611dc0f045498c5e1a2c502861b13f6004438b4431803615243178431131619dc40b8451089e279c46c92ab132510c631784308a9319dc40b801b08a2113c35482210a9219dc2dc834b1fda05c41fa881f0f8e47141048a6914fa45cc30c8a608b7316e42a4c6ab0d5219dc40b844b08a2113c2a4885b1226146405a862520ea286469e820914e916e634c81a90cee205c228844f0c4a2a9445b8a45044223622d8c61b0b6116462b985908b631894560454f82de058c57b8385032a021c0f045498ea625d2218c62513f10f8e345858f0a9d01fe03f86ae861f216c50e89130bf901fe3a98a1c8037006c02c830f08622b5456680590d22004454282050402407414e89db1402053c06980d11d5a3fec50e8ac507c6292403f87cf0a3724ec436907c8863006c18785490a361054218923f10c510c6218854900360c3c28d8099908e15e44978759013215a63be8e908a5f14bc0b88dbc8a371e24103851a8a93006c18785490f12081c81c89e08a9310c43488011041210c4101829d029e407420a844b08a2113c4f787d51fda05842d889330d32081c42d89bd22260e1430581950a92323a2a7c6370ba510c600d8431041229f2218c01b0a9d0c3e02c830f159a10c453e854fa072081c4ea443180b2082456643db8d2e1ac2187c30f0cee205c228844f0d320824413899d040e0f6c32988d9207229d44c58a3887b7082434c89bd0ca6101c10189d31fda269a1bdc7f91d010c3e02c83db06f611e4542820513b60c3c1008a0086f701641ed837b158a2a14218820513b510c602c83db150a106c352868b00b2262c4938a49143a1f346a583b71a0e1fa41788e8114610f6e3528059089a113c213884f09422d248ad8ab713b628c43b780e707b62b143e48933123e1a7c2a743db80b20d2c0ff8a008683236419fc99310b61a7c55b430f80b2028c08b83da84370c4c1a0420d9d5e0bc47fe401b84360164320830f041a006c4ed833f1d5a0f8a19fc05915560cfc48f8ab70d3603943f3433f8d22112c2278913126601fc2b4851f0e9e22e203fc059089611440a781710b622b1200dc21b0c820c3c106801b053a01fc34a844b08a2053c0b883e3154a16c449a895f0e761ab200dc21b0c820c3c03f8695041a112c22785630cea407405a801a80ff08344e58747053a053c0b889d324f601fa106c43108f216e419f87d30d2a08344e587470896113c356886112be1f5c4d6420d8d2a11e4225844f041a29a42b186ad10c2257c50787d7910e104487385188fa70cfc2dc843108f201644ed8aab00b22a141bd8ac50d1615a43578753208e2872357c44b089e2174869456980b202d405c81f70822287219fc5b9086211e402c844b089e344405a856913b62aac19f86af0a310cfe02c834b067e2b122b4c5b91a220d2c2188479102e15a410389cb25f61d1e2aa89ce8e77157455045698d2a02d42258451089e274c55285630ad21462357c557156d16e621885b902de05c43e989d28b7305bc0b88059040e0f6e1ed8ac48863278402c820715a90c3e320821b00b20c3c1a58ead208e41d42188479155e19d456a447980b219dc33e8aaa886302d402c844b08a2113c2188ad51556287440b869d0ea6216c489851e886302d4228844f0d2a1e2440b820910b6244c39d4193831e064c1c243e380b2218c562867915550f6e3578a48867f245c49b87c8861f086c320844b08a2113434e84310b72218c3eb830f121a223c557833f1a2202d41ed85eb127e221c46f8abc87b734440bf818b14ba0b7c1e4812b03bd0cfe2258451089e053c0b785b108f2293c49c893b07b60f8c452886d0e8e1f3c03f851705260cfa447c5b910c6112c228901d053a182c0a786e50b62223c499490d8fae190410d85b910c610c40d4844b089e2b2c4bb901d053a182c05a86e5111e244c28f874f10aa15e2447c69d08a21134227892510b615242f5430f88620c3c5658d9714310c3e2dc886308621a742258451089a0c3c80e829d0c16053c37285b108f215249398932861f112c2288a2301d20c3c06882df0266344452e80df029e48bc66985b08faf190410d85b90fae218e339867515491f5e10d86410b7210c40d487d712661e242258451053a053c2d882090fa91f5e2dc84310d3a1144226844f124a216c2f588630fae08245344863a03a1e223ebc7d7053a1e223ebc0b5029e1b942a4860b0e8e01fc56547478aaa2af22a4c44b089a15222dcc4310d3a01642258451089a113c56a8ac51556407414e860b0cf21b940a785b11266249442d85eb0a93325c0fc806f191510c634e80590896114422788170a923fec57b915f0ce202d442d85b910c6244c4c987e902fe062c218873b041228742fe8aaa8e77) (ReplayFast.packedGroup 6 0x25d621183c9087d0ace11d83f3065208f41594655891647740cb86548df31be492747f38cc644aa302c6a523ad00f6020803d0ba116562ca87f2848f091c3024973940610e23f9c7f30ded0aee15d8e6f1dca093c79f426581c625ca12ccf7d12ea09641328e6492eb404c767497381ca2fca4b8c53109e525be8fc81ee8e0b0adc38282b0888709f4221494393164a8a49dc05908ae00943be8d70925b40ec9354923898612dc67f48df81ca237a48bc6a5169124363fc839c86f71a941bd48df81c62f8a469c5c105691d2613d91708de71d240588380877b1bcc1de48b98f2606b20cdc62517c906660cd819900450ef65bd83bd17f522de8748c0d0f96301a181c30315c9223e59e8b4318c22c5a444c889176510e6332843887c737ec87083e29113357c8e2486d86420e82432c7cb0b65025e5718d29012e3e22431c3ff103d2176006817d1b790fb61f691ba8faf06543eb40d7818e035a428c1950c0a01a40f04849989631146308c0288a309ec228455d8aba158c62147e78c7e4742357cbdf21de278a2c5c4110b160c1c13d86a5085a1e0474087ef0fea1aba3ebc19100451f561018ada8fa7080c57247c9891e13aa3c4c19102c2078a3b8c63f0ee1162e69e858a8ee3008c045911c8b1710449508fed1fe2081c35487890b3e058c57b80b5018e008c104858a8c331a5c2aa8ff28b17013c5a885db160a26e459c8b3d1686205c59d845f8d3203bc2aa84f71fe625744af891f10b6221c2a6854b0b16237c3b9877108be117430c890309111e2610487888f831a5c2aa8c648f1310449508fed1fe2081c59e86250ed21a6458b8b3d16722d0c63286b18aaa2cea228c3070561110e06380b30cce3fba212c3a91e350c263128c5885a3001c318830108a224bc34890b70e020d2c7fd87e30f760a742048867028a407c18484250886007c16886d8861303c41844653828a0c22318c3011096001a227c26306f911365d0922317490c063188007028e08140ff8b87222a16c2153c6290f9e2052112c8b107ee106413c925524dd035e06b80228447088c11282a6800f001c0a3844f06022d2c2264301889e001c1768d4906022d2c2274301800e0c040a34505823203f4655430186020bdc5f3444f800e051c282844f05fa2f52282cd3d0c61001e22880071d061412003c007089e3212282c0070a0a3172003c653000e194c5a586b08eb30c1c8614747883624b2358c5050d611cee33d867d18e11c5e22e85188d63194c8188c47109a2f9c2288147222a34ec6048c4f0c86191c3e680e70dc631543f08c3d178a1174354837f01fa36fa329c631085e166c32946af8432430c8b14631828e081431846a98822495a329c631089e2fdc22881470696101c6408d3d17aa09e43e590eb18ee408408b8c1d17aa2fdc0a380e3084e213c43380fd186643dc8f18237043a3612318c147040e316a2cdc30b21e910164278b48854f166c31842a1880a0a8214fc29f054e0fca320c16d01ae3442228c4510a0b08140a3414d829a008a00dc01b0a09170e00d85c28c63006c43246198036461a2cdc01b0b35114630c8b87000e114206dc76b01b61b2230cc1ff028d17f62fa846712ad17de1838fa28b730c6c6c74549a3023082228c147089e07fc5d2444f840e051a226c2f705fa2eaa156c7cd19b5051e226844f08a22cfc1048b65028e2124156414795fe113c0a38451167e3ab45af859f16421f3c1db901d016a0a740a7820916ca113417688530af21d3c1ef4451889e37a42288afe88f30db41f94451889e407405a829d029e051c2cf8b2108121134176885510ce15e4598874f20a1113e0a3844f167e08242288b64889f2d9c0a3834b16be1f2c90487e1089a213c1858b0f16b203f41c9c0ef1bcd051e575820104062cfc5b2800792e6222434286a30a4235cc42883931a7611d400381470cdd11362278479089a15242d8cead06b515262279115089911e6227844d08a31a8c88a8b210d0a2d9c4268b4b0d762c3c07e864316b22d7c3f080ef0fa2379a226c44d167e0804575444d889a113e5b290f504122cfa159c219056511362038990857f225444b85f711a60afa225c3d7073910c61c2924c86831a941f385ad1d4a210a19fc72509961242187c73d0f69052621587f1108901fe2ca91ac80b31de4750401b8862016400d807f158a185456686a50c522a643158a010c1e052456a86910022407414e859f150a058410289db012616e40ca848f089618143e08608829310c402c8149150a10c402c842700fe2b1400d862b14020c3c9038a48861f0164218807f158a19ec40b8451089e0d020a4c059086201fc562867b102e1144227833f22ad01fe218805900360524566862114020d2c542830f15aa1134555847920ea411c05a807e889b0164218801b02922b343108a010c3e164454c430f80b210c400d8149159a1884226414980b210c40a4854915aa2adc34f830e8a933ab40a4c43100b228042a4814902f7213c0d6414980b210c400d8a010c622a64352868b0b1e19bc3078a59083e06141d985b1080e00442138ad5102e406c0a7817b14920c6c3e683ff0676231443f88db1d7609dc3f483f31802180c24781488b6310c402c8a010a930804542444d9d5a2802225c05908622b1452487cf003618a454c84150d22183c225844d13ba)) (q (ReplayFast.packedGroup 6 0x37ca415c3c71055278683a8c7285f31fb41d8818b240a408c17c49df92d2316a4dbc1ef029e398a432c087004520ae19092388e5b10ac83685370e5a21122f0c8150bc220423fdc3e90741193607180e516e105660ac90550c991dee2a980328d6f1624432464d82b21adc4ed864c8d1316243bd464d970221345c1864d0d123a4c5c5896d170a1a1469d90490822183c31d80b503e62dfc0a787cb08ba0b744db85b48d132134326896d17062d2c5b78ae117022dac3718689171519365c18b4b16de2e04570830110562e2c3718b6b01ce21345a2857d16fe0c045708b811706155c27b86a30d0a34ec2088b1d0c9a2dec3fd89a890573a4c5708b6b01722d2c5b786a3109a3acc88490f3170615445bf84f70d361204073854b1242221c16e823117091c5e22e8629241e37aa35bc15913b61adc1028ae48d6f277c4f0884d0d462d2c4b686b70e2e03f41808033098a12044158dca93c3081457349df93be1a144268b4b111a1c5c07e857d006617f422e882b1b81277e1028ae893bb450440a49db9cae05624eac75313aa3aba387c2fb0e1d27568b3899a93471a6c5c644f98d3a18542c484f88e2f081456d42dd8cf213dc2a9871685330edc2a642858b46440c2a6415985322e640ac8aed050a2e9c16e8d3d16d90b7616e830b16e61b8c5cf4285853205642038855203a0a74679892f0156194c42a828482b30a640ac8d3d17320a6418a8b6d05bb100440b922516f21f3416e8ebd1332267c44589a316fa107c1d5831b11cb0a2447249a3889e0bbc5b942dd8802205c3e68ebd1326267c43f82dd16fa107c18d896911ca2e9413c830316e50b763e682dd04f22dcc227c423109e1e044d1837c85bb3af44cd88b508021d4c10e829682b30a6418a8159174d0a66227829913aa249c33180d1082207bc5c482f516e609ec10b80c30e9210b47408f4b05b90a664ea929917462e2420d8299174e2e6433e8b890786380a4eacb6d17120bec4ea49d9816a147a4eac299174e2e645b687530cfa2e241fd8821133e23c420d83c308650a663b48299089f431457642998532211c2278b89236e0c345b6829d125e3d5c17d8f2885332db45b9884717120bc413c89d3236e153447588b10af240743a780b50531274e4238284913b1dbc4d44661913a19822ecce370bb1273e1f582810085272e1c281f4889f211c22749c39f2a3efc25c8d1486cb41641b292ac937b4b649688e3e8e571cac89182e691ab10443a442858af21d843b4869100b21054215893b0fa60a12165c8d5059526ee3f691609277211c02c893b13731b2c4dc466f8fe2098c10a866e93731df42ac485d8502008a2f6c9d121ad176649f85ec869b0b840fb42858ab21df42ec834d042a41c41b9885d0509113e02c878116920c3422786630ec244f43d749b385de482a4d1cec3088a0fac1c682e491c708748e448278fa2238a3e9c059108e113c3b0882e89f313e4413422786de26fa061c305085a400413d840b00261c2c07980c3044e2a6a394c55d25f5152639485488013198c004474589ee2cea382cf4d0f2615e2202cc531d5e2f02008c0110fa6080c1048b80877b163c982426d84da331a066c3f907ee2bca008c011080a082434c82030cea0044352830306f63a0448b87ef0fea211c3a28b8b16d63abc4ce88c90e0a08245c58b7b254618b4345898b019a0f8c5ba83bd134526460bc89b31321172e07a85ca880b1a9420292a090d74bb45a1470590d61ab210bc30d0852104413d80d120221c148388219042e47324dac179136705a44d8c0f301ea008a4d6c45d18251d1610c8744932310a418689a11bf208ec08245cb847626822c6c4070b9643341c2401b80360c7c2c647d380220c0e3528404802300444d687d280bf252c46c401180be26b400884070b161a943ea8203134e26443a9915b16ee03f4181878b0f2e20ac6e849ada072017a165c41d05951f4e10387d2859708dc16547d5840e1f524d5c675119222ac80449a7840e2b624d1c14f0ebd158e20490348607158c1814991840e2bba008c6910021258e1b9919884531d94114472d8e5a46f2123c2470c0518be317862d0c4a2e42415c0e310711ac61fc83fb179d15762ae86b08863003c218438983a20e22330c8170cc1149e33685268da7018c36945278cce149a0ddc84700b206ea02fc20900bd06ee207893b037619944158761042a115c8d6405f90d6017a4a1ceaf16d521ae101886a9277103c0dd882c90d72e043ecc555170519be20787d9105515361fc8e0680bf082402f420d87f6083202fc66f00be1a948eb876f04064abc5c08b6f17062e2c27b869701de1534490886b132a258c46c86ad12862dd2337c05f2542365c80e84150d2210ac35291d70bb2178c1b9866f1822163c933405f8406017a0bbc40d02ee07ba02fd2a10bb62e045b789eb16f62e0c33a841d09ee1a5c4c8805f0d4a1a4480e8579125e1c04294909b127526465c18697170213dc5bd841d0cea27ac2ed884700bf2e2c40b80ef13224a8c5c286ad10c21f2c4ae895f16d6224c48f8935132a034420881fd0a96429c0f7805f029e117c28a85b49323205c20e929913162dac5ba82791d5e100485546b18d622ce2024c70d004901161198049008a36f2159c27b056525f67b98fd292ef3d1478682491d89094e13682531e25) (q (ReplayFast.packedGroup 6 0x7ac0b2803b092201dc1c2403b8c8a00ea0f5d25d0fc227345eb8bc70836238201dc50303c200ec0b881eb06de0fcc366836c82872f1c33e83ff08363ad200cc02706260c3487b812b0f161e8480c801904b904a60a18128845b08b449189c2845b12c425e84bf1a0504c6035906b2149042e68a92c309563422047cee31a25019e8c992ee8057023c0138313061a00ac03387a90f4e228428983bb1d1e042c10e8bcc82532f342a98bd080cf00ac1868313004e019c2c08129026208c423e822d04561b2c00590590a260eec67580328463144c65c8ca50776122c019866d043a32f474284af1cfd019e1868313078200ac1868313004e08c409280670f2a2a4412c40678a260eec224917900ce181412180030dae1b2c10e87df17ae19b44614449a50619b410e8e8908923942118c02b061a0c4c04782ed004e32e42458135006a08c4289cc0b077e279a118c3bb04622f5c3a38bcc8463087474480051d0e3a1465e8e7f0a2601542a0874282a308c4002402b861a0c4c04782ed004e0e8c1e7842b02a21ea43d388a10f2206b4421866307ae279c4848027026a390c0d489e113ca0874002802b0a27144c3a98d511a8e150463f402b9a9e3b44751802b198505461e7842b062605442c087ab0f2e04c40d688430b9219a4331838f071a0f5c12e847d1d8e23cc2eb864903c10546186831302a20f061158269001a002c8a14151879e0e8c1868313004e0f5c1e08093010e04940ee81d113da054455a803293db1814001891513ce087455a8bca8783009c189830d079e023c09a83c10f2a1cde01a825c87830f5c21583a305da18144f389e10e6e122c4fe910b00da211400682430cc61b2c83a81f106de076c27983c1137d279e60f8bb5182e2f6c1068c0a8e6f278439b821d13cb2f5c3a3c747178d278663c8c490836337c4f049db843a19b24e6c21d1daa39846cc8449858e112239bc0050e6e144c69f8d4d04b632723dcc00d2259050e2a9875318fd023e18981428113023c04480228287050c3dc81a907ad006600c89fd107d1ee60ac81430f421e2c1e7842b035a210c33187b91213075c0f847b9a0ea009c3ce87a3203207c40ed816d171e140e27984910f710f0672089cc82870c4c01390190a06276c013878b061a1e743d08df507821e8c0a1466d975a03bc5e842319d0a016c73f41439bea050c121806d00ce04d20a1ccb904621a2c0fa83e721a2104c10e814287831f8492e83c11d163de4133824f19f24c047784503a0ea009c3d087e10a0610ac4f245038a061e843c588430cc607c2281c7a10f161e743d1830d13ce009c6fa879d203224241f780191972021c09281d902e602cc281866d0cce3ada484cdf50f421e743d1830d0f16210c41f86690cc6242438090e4921327b404981d91211279e6fa80272032279c892883f1086198c01389ed010e072c12189e5072e0fa40fa49ed826a47a465c49e7885644944f2d24913bf49747c34941a13a45e409a427f87de09fc2d648cb835227b23edc589128248122b4c88705b9158e04385810c7e1f22207c987102906ee72982a681eb1f5c60040279b2e009c207923f0ac615a407a8c29004e103c42381bb0fb6316c62b89e901be31440778be9061a0df43c087bd8fce1cc417347058b0204e236dd23b03bd15a6013859f0402276a07ac66f004f158c07a80270352444c5e38569179903d60138ead01e9168e23e928e8a8b03cc6fc444988922fc20b2c32702ca387a209c269082511262a28e10850b480c2ac40f5a072009c88980f51816305c4f2828481eb03d401381a92226112436d831b07fa492480e80c1016a0a740a78691108e0164497857907021f1c64a874f0676085446288cb0f7a21fc45a930513be15a42d18bee81eb009c02284492492407414e86e5010e02d4889860b061a03d409c83cf0b02279c10e8c3f18ae312422e8e7c8db730a42b48c2e8893009c382893a804f158c0138b6d028708045e34027882a1b0c4ed829d13a60f448f28045004e08c41008c29030a0874706904d028647bc0388448846308046054027a03a04bc0958e95082a1b0c4ed89d307a2479442380590af23d8c3c58027013208c48d881a11c5e07146594027882a1a4464a860b004e1b6c6b8864b23620b0c5ca8e2e8a732f445e5848117a9033e067853890df43dc13481328387024c32281e8836706cc0e181b5196d06ce67b81b31c6117be30f85ee87b30f6443749ed8c42113229cc0370a7211cc28080229183230416649eb8d3a1a7c63e408589360212022c4150d223b7402249e9a40a423491749e785f60cb434690f71ab915a62b4815913cb167c4f1c8471d5a10544978c950fcf01641be8b490cc6009a382c30d0d2210540f9901d0dca021c07a823b02721c144d04569850a056222bcfa1118e23ac2a643df800a144c743428592760a145d688470d22167c20a857903e624bc0fa927517b61d3c0a787c7016a0bec1ef428592760a120ddc84703750a1602c8847203a0a74756859f0af224bc05a814f0dca1d3c3b087c72492115c1428bb488af15a45dd8bd317a23e8427b80ef118a232c44988a5245e37ac5ea8bcb08ae1f9a2b4c2f107bd06ee2b481ba927710ac42389e28cdf0164423893b21f61fdc33749e3a03a3ab42cf84150af224bc07890710ec21f8a182c30504f6) (ReplayFast.packedGroup 6 0x162c810868f03e6100c213884f0d4a423c4b184408a870824202c4050a860b7c180859f18ba457c0188bc525720f6c6274543880a0f041048c46880b08242024539813a091a202c98b0d320f041038011081a05bc0f784050a8614e4206801102de07bc2cf92d502c6154c2a783850c1e18fc04381950066077c2af83a310c21ab45e189610e721f2c4984553816a2bd459e886b0ea618944ce855d1355150e206801102de07bc96a8163188a2ce431287cb0a9e457c1c2863f177e021c0ca8c371586077c4cc83a310d24a9a202c40d002205bc0f780b50b3e2d0c6258c590a9e457c31f80330abe424c4af8887132a0b74202453981a2162a1b8c27905de40fa1b4c40104f2205c2108625131e1f2c4c989991126236c434831906d20dc2107c62d188103562bd80d50626083c234451380c6026a281c27d09ff04dc6a2813a87833b9c08b92a085bf080c5c3419b833608241038bd920722c0a107c093041d0a86190840d02de2bdc0c986da833713fc281819b087a0f2c08b834b040e2c341508625040e2c241e08af0853f05bc1e5840308460c8416f829f0141111e42784468337140c27f8209040e2c14206898b0d86457c0cd8be117520f6c5f1450389fe482427f82090b3e2faa27fc4ff20721f5227fc20904062dba152c6d705490c3e2b9830e8957186c963447187b62e0a209c3af082511a606a876b0b2e3f02224c5550d59104e3f68f2487bf186c18043c187b62c2a026c57b01aa1dac0268fc081ef0c6c20e926f01ed0e862bd80d3026d0cce3e68813130a261c4928995103904963fb87f10426049218cc4211be1097618d83fd11d60974463925a851725a4467926284bb205c47488eb11b6265414542598af64a42121c84f0f024a5c216844716ee0fac385877505c908c683a8fed0196064c1f5816514ed053604681d7029907ae56790e50e021eba0d3cdf511421eba00cc315003105461dd8d88828700146fa8c6a8257096c6c2403b87fe205c4ca8332803300ec605830d17b61064189802721fa2ed460f80190e1e08044758b79132a263c0518c1a824319ec344403b861a00642bd8313004e05445e38be918be08741fe8279102e10840d385a3000a07ac3d38795077600ec3e6842b0c0a1bac209831902560f5c0a188350d923144090854301de254c1d0848b1b19050e2158845071a050c05187e083d700642bd83130b460c345f481eb085606b42098c5101de367409086c910861e4439b41eba49207aa0d3c3fd05da1d3c3c587a10ec61d6c457855924a505461da802706262edc18680190af6069c2d1823117ae2fe410e854d11d623b44588869136602d436481510f2a00ec0a4842b0c0a211464287e90fee36440928c8282a300642bd81a7004e08c41898bd7043a0ed42d18e8f03d605441eb4231803215ec18981a70b460ed418682ed04621e9c3ca803b04ba181421580190af60c4c2d183b5004e2edc10e84130256090c2a688eb11da22c443489b3016a1b2401b8845029243843f487f7071a049492e88111cc2096c6634125806e41bc23884fe80771e9c18680190af60c4c08183cf024a32e484e803a824b1e543d3830d0af60c4c0929179089108c60d383b5061a0c4c00c82ed0462096412ecbad0832080466f8b6d01462f4a12cc1ad085600642bd83130b460ed40138bb7043a3a3c20982430a9a23ac45889b3016a1b244208843071a1e4412e4243876a0c34176841b0402337c5b980a317e908c60d383b506260c3400c82ed2306337c0f5821d17a608040518b6c83d700642bd83130b460f3c74741a7876a009c1898bb7061a0064176874f0f161e843b1875b0ab2460c21988eb1162069c5eb88e317f1069e176830d00321d8c3d0878b0eb615648c1874f1ee90546013830d17f210ac63f80ef003215ec1898bd7043a06b464284190b460bb40a8876f059a22f449a80a308d23854641925d08b6053c30a85b482a315ec00287ad10861b243f98121231a254c6c6402b8056050e6638ecb04b63982095c30d1972122c0818e8f1d0a32f400281511cfe1e843ca8ca500aa3a2409085411a860f7c3a1408f845a023a094c3e90b55003e007800b034d03ae0cf81e0805700ac127826719ad00ae788824d1a4d006618a802b025604bc090802702060c4c18690f70032144c1dd803b0f4e332483c807101d619b46dc40eb843a26046c4403b9972329424589db02a10066015831321ee0c3409080b5004e0e8c289824300321e9c3ce8791157e2b3c01d80eb17ae19b48d940eb87fa04a201dcde313b63b4a00cc027005602d4189830d07460bb42898243079e10ac1eb90f7025604bc090801900761e540d6825d091627f4420869301d504a610e875318be08c45fc40eb871603ac0198129043a19b429c8dca82530014094825880770f3c21583d7004e144c1d190f7016a1814121803b108a1a4c0f5848b071603ac01981430252001410e866d0a72370a0a1c259043a050c5eb42599c3207e46ca40eb87164b8c276925d0fc2011c1b786cd06da03ac1fa825917ae2f445ea8bd3102e19f41c1c4f70d11096610e8e1d03f236620f5c027016a144c12190f703d6064c3fd8fec8077009c05a83a30a26090c1e7860508560f5c1c687f707060e3c01d4243979a31243588bef043a08c62a69103136500ee87b80270a26)))) (q (q (ReplayFast.packedGroup 6 0x24943e68a65102e1a242388589029e055c0a985af188613f429f85eb02fe06240ef85c3074623d437685e0812b300c04a8c42809f08241e0804f025e06ec107863f07ba1f8445b83090b023f0c2aa8c52841f08240dd8699025e19d40278057078200cc107855f0d5a257c4638887126a0a4c62c836782e2452c0658888852730341fe859d08ba1f3c3f085af1c4e19740a785190a2e02d414981f103de0fa47fb8c2b032e09d430287f916321e543c98367087109d67d2847d1db506ee0978675009e082402b83c10d22011420a8ead053a40742398c3b029e02d401983f50abe1a6460386ad12be231c10e907d000a1f1c378412f809e082402b83c11806312c756829d08e631140a7803301ef1f3c1dd8739037641f2027c20900ae0f0413a812f0126013c62e80f718b20a2e0b8914b0c8a070c0f08193079d03de60685810b3a1f3c3f080f718a508c63e783ab051503de33a855509ee186464c89a312b9013e2c0820907821054756829d203a4ae40a780b50dca013c42380590af224bc3b08c950fc61f9c3df836d07e610ac1188be5184e315407b8c06846324bc3e385790e9e19d4118862714f2313c5f385551936117a313c6750b1216cc499893910fe22946fb8969184908c633a8c09180a18644af8935200e1f1c423892e825f0f0402b820904ea19d434c80330956157c356895d12be21fc45889350c4e303462e896907fa30ac215865918b205c48a580b521ee08744d9800517d604bc3c082308cb31f3c93846278d3219d4255855f0d5a257443f8691082a3ab414e901d029e02d41fa8c55180e25a461387d3127509d66018c4b188e3ab414e92d5188a053c3e782748c17081c59d45b7840e2cf229ac2071685146e1fe821d1fed0f760b88bb307ba452c23780c10fad0f760b886390b1e3fb48a581e303c20fa4060808702990ce619c83dd080911de35c8eae88e70a7480e86e51d5a182c2b143f58cea157c22e862306d2257c356865b0cb222021b4c887126a38d2136c47704d909d628d8d3484db105c97b40f58d4a3e7431c91c51766419c23990e10a0203d209ac2fd077609d202bc057026a08240a1c20715e904d602b8209040e3e745a183c1162e2cec85a822b028602d41368135167909b61038b43162e31844cd88b5133221a444587d10b3a08743f0862507763b048018e8b102a07741364143962e2d0c83a80bf111e2cf40a78704826b164404a803280af444c05182090c4e38540a783c1026a2ebc5e48bc300ae116c36d8534826b444c05182090c4e1b0c1f583f51c2a05840a790b501a60f043a3857b026a037c0a18369116e30e446c45358fa2318485885b680af034c85a8e1502c21b0c1f5857b026a1a3c86e85350a02008c043806f02761e743d084ed00ae00ca1b4c627180a301c0cd842105de22dc40f8369132626645fd88bb126e0b34803876f0c0a30220a1c3c104b215ec104911301a638540518c0d043a050c35588b70fc23b041dd81db1d151d1e36183eb1c2a058485a80d3136215ec09acfdb10ca04d2382c7d118711b1e18d83a70d8d03de0c580f682cb063c0b2468d86360eac72a43b5876a1a3234bc01307d61d1a224c69708911b16049870484271fdc109465f8e5e23f207bc41d06361a541d5861b0fda03dc1bc865f0d89142e2858bc28e1f257c2ebc55d0d5915a630d85688117022c3244569875626ea238c61114650f061e086730cea11c42b4898b1dce080c1038ae88ad3080c4c58b9688e30f043388ffa880b0fe438743c1840608242eb861d080a2dac5c583c1131600442388b80880b15a44c5861d0782082434c82070ed61d542028bc3188a142e1ed8c4c880b082430e898b040e1a642b4876b0eaa0a841e0850b08021dd420288170f96263c4c98999133a249449b920509f2308a202c2090c3a10123aac60f0ea9142e1038699041218742b4876b0542205c1e08bbf17721f2c20292050fb64bec49f850b17f91eb681392048eeb100488286ac8ed7262c1e08b3d16722bd4312855d10c115a630e85d70412081c5a182a1185608241e08c4b040e2d0c4c58c590ad2481481289610c32314a2b4c3c11896262c62c8af7016a31742a78c530c7e1864019856912bd1d6e4c48ac28c3b100c90492370c9911c630e84708baf0824101875b0782167c4c580111702175c16f475b884e212c92247558a9e4ae2150c3c705411d1e3c088470f7a4a5a3a0c0471abd1cde13891550e4e13c2366c2710d9a4552398c06b24611bc6416879f10611b6e3128bc284b73ba4673825b1e8d17fe1e585fe8daf250c5c040f3a2fe0632062c0890f9102ce14080f30a02031405946cd8e621822364d1e105cd1ac696c89bd25a243648fe46a789523eba129ccd904a649fc7a4469390ba48a209fc6f10e8204fc3aa464d8c9a150a330c661063119be0c592ce8c9b080c103864d0806109c4278b7708820c541e292450bb60684353891b21422b7c577898b0fda192c5748e470cdb1f2c8bf88cd1c891936104820325423b9c4c58b810baf176c353864b170a186c2eb8b8b0fb24bea2ebc5db108e19bc0d08b7b031639222e4c64d107116ae1e284232401154e3f68e4c8a87150c2a98403040e40d40a345a382c605bc57b80c101960e143eb808703bd154e2a192090aa5165e04688648aa7150c6dd80110806) (ReplayFast.packedGroup 6 0x462aa80110782010c06182df15ee4a82021c0110c9a15542a1841d0b3e0f0420580431fe2081c1048b390a6a1ca42db41998332181a0ddc41101ae4042008c20903760e1c008855504062dd20ddc0110aaa08241038b1680873fb4950401180220f6c2aa92a10ed2010a008c203002102562bd80ce8023155404a81bb1fe2004495041bb8aaa02540dd832d07fe08247f884111fda0e1c2c583010d2a19dc95c88b7103e267446485d685bf09ec21687810eb106ee1fa82090aaa0e1c29a40958aaa010c1fa855d05be06ec1f28e150f9a43541db814f05f602520ddc55500860fd486a899911161f345b5855d05be06ec70a455d8086155495043f587ea155669e8407109e3b0c2aa90390c3a1574101820715b915762aa84072072213c30e8ea9040603f42e48d9d043a269a2aacd3d008514fe87b88f303ed14961e4898285970b2c2854517860e405a285c3a70b7113f687b88f303e112ae1fe84aa89f30c6c13c821d046e0e9c64986ea88af1c6c0ef42858856016442182850ab2198c3b08828874b0e9414e814f08ad12ae3e887531259121640b87d10909123e27b89a3122626b223bc7871089107610182df083a3b3416f83871dce08245ba447181a615ec1d080630275107616f8ecd05be38540a7838707b60fd47f883e50f9a30e486a43f584122e2a1f2c20916d50f6e88982dfa07200461c3820304122e0416f801107b62e2c1f286d7133a232430d841d17050f961c383db1716030c2388b7487b70c343b4829d082a1a44423869707820fd441689b5192900461c3820905be080c5c0864d16de2dd423b8b6b00222e2c36b89931126247c5c186990aaa03bc27b83db13820c62008c3870412080c5b782df0c9a2dd423b8b6b04f20ff42108b810022407420a869113a6211c05a882f03422dec5c1874f03160c6c6fb8c9111560f9223bc3870ed22e2c238c38701a2104494c81ef170a053c238447389ee2f8a1c3c04301a20c4c074813b0b0200cc34c820900860c4c07480d1027616042a8841103de053c49386710d86411c6cb915f1a7a22dc61d86ad12be24d44ca8849070e389c603438790c63164311845d070d04d610e813485bf004416f40cf8d0e033a121c30b048511a634d85ee88bf19ec35b444f8cf63ae2224c7cd135d107633a844886e310741b844478af611a2187c763061d08b6307822c87eb211c3f34259809a09621f1c30b089d0f7e33d8826872718bc5ca42a1a2be0a821b5c69913d50d6e36a89b88337066c5ed42bf883a0afa184c68b07c508961788224854f10444b7428ba2ca0d6a04ac3f71391010e021834b012904be31c81e8812b0254145812f040e2bf2145c095078204bc14587e1040e0a9c3e78043080e213c91b8afb01fa0e4c57842a78782081c57940f787764a9a04ac2070086101c04a812f07822c7c07b87e12176213c91b8b5701fa0e4c58640f7880e0a7480e88552486053c05a857910ce2c343a790c7165d025610383c1008604bc14580f7012a18fc3f086252176213c7ee4095840e010c203828b025e001c3088695078219cc153830908e231940a7897f0d1e02541188b2b06cf213c4334309a426264c492884f240a219c58a42a7880e1f8459290bb04622cd410e83bb07923aa47454293a16a40840648770851704bc021840910aa0a7480e8cf3015724bc43380ab0ca503c62bc892f10ce03c432940f7840e00cc09786250086101c1e080f70fc242ec427923701fa3f744c18de703f307540fc8e4a841f21a415340f7808604bc1e0829d203a053c05a83f525f203dc58d415791e609a40f44143812618fc2c086c5027602a406587d703c21b942b1848f06de1cf4278412fa072010a04ac5891d5e264c40b836b08ed015e1d18446808708240218143012a082402180570c3618b45e283dd1779015e10483c100862ebc04a8ead179243544ce88c90d32015c5df86750d5a157c1458032812b0824021814304120f040218baf17861b6c02b8bbf012a2f243e08bc0812b082402186db1786015c5df8675012a24d44af844917810256104805700862efc33a83c1175e0a7480e814f016a34d41fa8bc508e62ef2027c3bb043a0bf480140438412015c0278095008614d409786ab02ae05c48a580b50a4a116c5d983de82af18942db412f8412013c021853500ae02541ed860a8087013c1048ead0b6e189402b8209009e40743488415008602b4756829d029e02541e0812f0aba1a642db814f0cea1ab44af8935040e2c5c3e785b30b0e4c12097c5b7012a19d418086992572081c58b8d35126a1c3a04ac2071671013e10480570782013c40c80950ea604bc10780930c7e0f743f088b702ae1aac2c08fcb1fa21e843cc89710275055e1ee88b70fc218fc0498fd91fba16040ab87a10f320584362813b09e201bc1c2420f8066083c1b38c3a841f157c34c8860825f02540278209078204bc14592b9041d0a2e049828a841f0f04104804f103219dc04a869910c20f6c45b850b1d5e266449b899d102e13e4627412f8d3200cc255929e812b013c10480570782300c86a87cd1332222c04a8033025e311c0ab81bb829e41f20abc63f0126054e0f481e1032e0f3a097c0930782015c1048095180610042b48c23025e31140b8914b0c8a064c0f0412f8cee1a6436f861b21aa266443489371326)) (q (ReplayFast.packedGroup 6 0x22c82a801f011607e488a8bd9040a2c0a0fcc08b20aa080c045801f03f2081488a8bfb01c627a453d8c06840707e41028202839f18540e791568407080c0fc808b222a007c10490311805082688a8383175e1b8c602420383f2022c88a85b1003e081460641f9811644542d8801f162e07e48188b1a83f3022c88a801f164a0fec0fc8af30cfa275475780b51332255c83a8937029e42ec8038b1e83f3022c88a801f164a1a142088ff1208e07cc58d90bb163e053c33e881f03db18540e7d0b108bd02f600883a50179022e008801f0116066c58880110b3e2fe44c58bf50f96185440b8ffb0ce2045c5f78af7016a1a741028be9039e2f744f487db240a043449f9217132a080a0e7c29f105506260088b4103f22d82045c011003e022c0c4834b2412306a0c4c0c701e208140bfc01113162d82078c0112345031e00880a71815022e00f808b01e2031c11192090311031e008801f011603c406381890b3e08245b440f180222c8c0788bfe818f00440e7408b8116007c06381ed046a05fa0f6c8190b3a029c206816f064230441e387090dba0db457b417f80222f1c5a08c0b05e609e43e591c2818f004400f80c7085e237429240c7817a20ac05340bd8022317c2cf8c0a8117167400f85db017a20640bf82230312109c32082a302de0f2c80a8af724ee0a9c15480c706460c9455181ed01161f7403286fb19710a8e00882f917fd088e10281f98022104c599417f802220642ce842b03f205fc69e8c0a83f310440b78321078e0d7c8dd8399255246f429b40bd8022007c05e8de9183e2da414f8208817b004400f80bd0312073e053859f074906260088b4101e230a205ec01f017a05fe20880a702de2bdc07d83c70546028205ec0110ed2317a053c011040a2c8a04fcc6116c100ee84d8214803f027c01d801f10320cb44268a2b0c8603f43f087cd076e379c0fc8f86813f00ec1028011003e00ec20d809f07fe205c58889d70f9a0edc5ad80ef208e41d458080b504f20bc42a682ad1eea23a447586570ea2224c45d88db1162231c0538319059a0c7c18e900303121dcc111409f840a004420d8b1116c201de1db82f519bd00ee03b9055007501de01d8a7b003e00ec03b809f10320cb445b80bd17ca2f0c179827921d640c462240bd865a007c40c87e1116e00ec03b809f0d0a176c818888d0afa03f446f84c50bfa37246df803308ba1204621409f95ea027c53d8b3c813f1a1440b867b2062223459c85510afa2cec3a9848f166d01de01d8685003e206419685db082202f48248ff1208e07cc00b88b70fc2053c0bf809f17ca038c16b8077039e386a04fc01f00763fc48238685082207cc0a7817f065a20643f088b706ce038c04f81cf8d0a1a8c42686bb03b2141204fc397003e00ec7f890470d0a10440f9814f02fe0d9c071832d10321f8445b85db1c3601de342841103e602f4351884d111a1aec41e857d013e073c07e84c500ed0e5e01d8383a08e1a1420881f3017a005c82485db05af1a8c426888d0856210c87c847505ae1d2a1b3c67b0b121a1420881f3029e3fc434e8be10c2a11cc242417f8d3a2cf459c85890cf618543a28484807705fc01d420780222c445b087d1040d05fe008834b065a007c40c87e124ba34f4203817f046a0d9c0088bf5165230c21b3c331080e0cb407e8ea91b3227a4132c01104c90cc600880e501c62fc211ac40706cd05fe0088b1116c2213c5ad886701de27a4599404f89ee053c242403b8022007c3e68be916820e0c5e382f304f243ac624803b18ae05c42c88c3f1fda41d41f380b518a205fc45888c7009d05fe008861f16822fa45e382f304f243ac624842101c61a7444a88bd124248bc0fe82c9217e30a40bf82350cae0cc201dc01116821f345f48bc705e609e48758c490d1e1084071869d0cf618544f48c29085600ec44a88bd03fa0b240bf823507820cc634781f307d204a41cb87e907461d6a01dc6150cf6162413c87cd07fe205c4588935007649bc71b90070b5e1d3c19884f508b614ec14a43838022007c1c1904718ad0e0e0088ff11892004433d869d07fe205c1c18c508783053c2c48615143d022e1a58d1103c6077c063808a8157004446c8c610cfa31ca00fc01f040a02aa00fc011003e0cb4588828b1625007e05582050782007c19686850bb640c4426888d1a762d542be864316ba13145a78b630bfa42ec3f0848108ba3e3a1e0c01f065a0a2a00fc0110156007c1d2c20516d1007e0558205003e02aa159cead16c1007e3b48059108e004449785790e021f1c58084150d220cb4756901d074a1f8c1b68b330856007a132c21d1775081e0088b0116660ff427c40ab8156099420392f9040e0d9c1044265802202ac132903118bd09967ce80aa841300441a5905517f2320c61a80f181c627a2055c32d0156099407880110696101c82a884f1906219c10440f1880e407414e885501e1099600880fd0bb60acc62f8b430d0a0994446884d0afa310426284811b950ace07e901d1d5a02d4145801118922d0462b80e50aae23742c486790af232343a7856a81570f041ed80ab00220aca055c407203a0a7474b8855015603721edcc53065a0a2c1c343c19a7a1da4629438780223142159d05518fd082600882311869081e008905516d1080e286881a80870c1c21482b30a2d) (q (ReplayFast.packedGroup 6 0x27c1838077001a0b443d2878d0f4e18149248091079e00f43f0925d015a0332048c00d05a2027c18386a502ae024204fc099001a0b4418380a7018e02fc00887350fc24974699803301922c8c104809f16c2083c4cc40c9802249743f0811b02323f443d480f0818f029c183809900ee003416887a50f1a1e9c06391c50c720aa2063c0110c0a49243f0925d019a0f3c056cf6d023a3c9a053c00d05a218fc053817102a5029e008830724ba1f84056809900ee34cc11a88a11db6097c151841b05be087405340ad801a0b4431f8307013201dc3c6860511420f3c0f48171018d026604c80c903ba0744056800d05a20f3c06ec6050ff21df415340c9815a003416880c9017f05c48e290750c722ecc05f87408193004406480ad060e01dc3f0925d1fca34cc01984bb04ce09d2064c0ad001a0b4406e91c520ea2ecc07a8740817f42d40f080bf01921f5a06ec01100ee0c1c04c800d05a2497405687e1079e0dec3028223062e1e4c6738f4722363cf2056c09900ee003416886a502ae04bc8e290751766164423785bd015a03720abc63f03a2075c1e7837b0ff2195421c812903e504be183800d05a218fc04c83a3025e055c0ca8191039a078c06c80be83c7004403b830701320e8c00682d124ba18fc09780cd040a06260088bc7131a317a066c01116462d040668b0116d2027c5b08b330836205c4cc899f19be0c6c44588e482af0034168863f03c2053c0c482050022302c62b8c5f089e30a2097c011060e49743f080770459026600682d1025e07dc04c803d8d1605c42c790750c7200f4444878903c6065406c409981320c1c0ab41f781320c1c0fb412f81320c1c00682d1025e18e40abc235056104be0088099060e003416881e703d2065c0b8924905610266183800d05a21a9404c8091025e1a2c2c78639056504be183809900ee09a4063409180ee0034168863f01221e243b88157018e471483a8bb3015a16f2063c011046a1f8492e8e8b01570a8c102928d014d026600682d1013205c409740998022026400682d1060e01dc3f0925d04ba49240638cf91ef2130425d8f6d1eb61e7c3d5847d1dea0c2426180ab16010c26008800d05a201dc183809904ba492492e87e1018e33e47bc84bb1eb613047b684af1ece0c240ef85f108ce148c347930484bb004492e87e106f60972184c01124ba1f840cb85f924923d9c0638cf9095e3de204cc011001a0b4418380770c7e079c0f4819702e249243f0925d19f202647bc4307a03a0034168884700750b7e0088bb517ae337c5e940c7802230fc5e58c15169a31b4616841b018d0b5e29685f4845b0034168837b0446195418b825a811f023c11682d7138612d47cd42d789824b7a158c01105610ace01e80f5111107de0088077001a0b4448b81f7238a497412e42b18fc2277a0fbc6a50fc21a2c0b8858f17660c2423685910b7a0d046b885e303ed0aa635287e1159e05c45d985bd108a0f9c293409984ce23cc745403b8d4a026401d42a7892a1822151c011178e08746054223844600448c7429f8022231c4588b2308aa2c02136c53d0b59097611a929b062e3c9a11ac011077e0eec605422380222d0458082f1162108260088b23076e2d02101c4111482035c15840779a7a01da0c4c01116462da4599844f16c1027e0088b23013e2da203bc077026b0034168863d145502ae7a081191a3d01de03b8411001a0b443a486a506f60c1c3c08e81210a410a03bc077040a004403b84111fda1da43f0925d0d523fc400682d117d2302c62f8c49102e19f40558993123e314407384f70aae1a9407e84431ba61a7c3eb858510b6152c31f8d6a80ef00442088fed0ed22c8c5888b4116c22da420c807681e30044945401f87ee09b2006c00d017a007c20685fe817b00441018135001a445419680bd0312045c415820501e231245e386e70f961eb475e4189801a0cb488a8135017a080c41581888407003400f82df15ed06260088b41044605fa09ac59f00190486323857481ef0c6c1d58ff912d1031e17f8188801b007c5a5800c8117105c0c440438d3a205c090400d801a007c2cd80c6801b007c2cd80110086022c006924901ee081409a418987fe097421941358022062459985910fda1a740c58b4d0c3e0cca07bc0110116010c0069249040a00441ff801f16a6062459987cd0cfa1a2c18d84170fda207c683899305da411c4e7842d0f020dda006c08b0f9a0034021808b040a004400f841b076e17dc58082fb080a337c4768b6110d216445a6861f01ed0036006820500850036008804301160ffc5a987cd0cfa207c4cc899f111623c40068b01076e087419c404380222d04021924918520c6c10440438022022c40c87cd1682176c0068bc707760bf410e80430172312409a8c570fc218547458ec10c9207742b98cc70377046c0024135802216446288c3f0902187c39c81350102156c26388a7115902e61ff867d0ea643ac1f0892c808700445e3847d045637d413488a112aa43dc005804318924a4491985730c92416c3588c3e80871d4c05c8d78801b007c3c0841104f62354183804305be0c9c38581bb001a37bc228403b8d2224bc2bc8c950a5200ea045c08b0022080c4f1801e84130044614907b18a1080e1028c5e811700445b4808b082a1a443e9801e81172ccc11882b2803f) (ReplayFast.packedGroup 6 0x109c42786a5122e420442084bb0ede1fa41654191840a0dda063c135084a0b7c205820f04860ddc063841722be045c57b80310552121405a83b7080a23a44758925110e48141cc854f0c7e064416e825c818f1094121837708160ebc107813505be0c5c00883cf018e0bac1cc835f04620eda1afc317208e41d415490f707690bae17583dd007b00f405f42eb890a00441db81430fc214a40c8873908ba3de42328f5a84871094107840b026a0b7c18a843d062e090c1cc87ed05d6235c44d8945245e062c06f86c506be0642175c9690815090e212813505be083c21e884f04861fa421382ea84870c5c2058d3d0552090c46888c70a360d2c29442438816142c12184ba884b04d42128027044648f401380f6884b009c09a8223004e15a21afc46904b904d61af8135207210940ff84c1853a24bc07b83552115109681c81ff041d04d6207802702690d7e0d4884f06be1bba207c1a90ddd0d7e013884f026906262128396817b19c4331866506ee11f4345868f07b60d9c260809f0aea02f40b780b5074a058c0cb87cb0312035c428860f0c7e0d7c2b0845d0e72485c207418988fa1a3c0c440a1878e0282260c39703fe11f2257c72b09290536043814c8217042c26084af09e6342a2c8c3411d5e0ce2133c7e104cd00fe11590f7007e04ea2c5c2a52219161e2148e128aff040c04f457582062bdc04f456f8a220e7c65f846c8adb1c9454b456b9ace3ec428a8f8a884b0c741bb83db084a10622b4c59f013d00662d3801884cf14a4793424d812615fc09d412b8256329c6d2824d1b2504ae0958ca3049e3282095c267025513ce26084a71a39130608584af097a129468644af898212fc353410b82164b0c26184ad1f510cf6332833c889710ac131886d089512ae1b1832107a912861ea80fb07ad116677d8f0b0bce388a04bc4a1012e34a422c44a38cf62692250c097094212d424e8d0c8943340c2548f8c85f3078c1ed83a505f2106223cc41b0842078a21ac0ef11320c621f9c0ef070d0f663338eb0877310e483043a98752337467143a9894612e42568f2a86eb0dd41d48f3709863ce21d4c4ad095e3cfa1c8d2bf11a50cee154802705650cde2c18af4852b1f2c33d92fc84ef259c1ec898484db191c1c8420786160c544278311080e081c374884f1306101c427820710ce11440cd831b074e0c4426383fd043a107c00681f706960f0421a803b097614a440b867b09561bac10482770d1e09b41f9897f0d9e1c72103c4f503fe13120d2c3b90665067e0eb919a828b05142e6847880770a7497c84070d222154416819f007620bc1038e97203a4b9c0d283d311ee108c8198f630f46023e279808e80772154103800d203a00ec168420790aa1a4401384a112fe383c21181db07a503de07b820f040e490c27a420781ee083c80e80b5053a053c27c833306360e9c1038de90565081e1fe827905de087419b829481ef03dc11184071fda01dc27c841f0666109c427923723c63aa410340f7866613e421283f50d16109c4278de10f9a0ea41ff881906360cec07b88c5000e21fc3529129201d159e4a5881a8acb18541f24563832a03bc0cd439d842e20aa0cbc55f032e0e741d180a101210e762ad83af040a13e20cbd0c504450286190800d02de10344c5859f05a202848dd8197227e0e740ef863f1f69157e0d483c28abb1bf438187b48ab70ec420c4555a55244322a1c1e3046e10620a6c1d1029914f61fd8eb48a6f0eb420e447b89c2010423d40ed896a14da00cc4b701da2524237401180220062013c011004d056600881588a7700443a1405b8022016a29bc01120bd14d600891b08a53004492e45278022492228bc01123e90f0e00883c28a1b004446e450580222db227cc011166513d60088b10898f00445d644c580222dca25dc01117f1123e0088566890b004463c447d80222d0223ac01118dd11ce0088b5288df0044319446d802215ba22fc0110ad911560088c8088a300445ee444380222ffa20ec011185d10660088c288817004461a43f580222d821f3c01118e50f960088ba287c3004461843db8022315a1e0c01117e90ede0088c82875700445ea43a58022316a1ccc01119090e5e0088b888707004454043778022317a1b3c01118910d7e0088c3e868300445da43398022305a199c01116450c9e0088b78864b004460d431f8022307218ec01118150c5e0088c1e861300445d2430780222df216fc011174d0ace0088b00856300445dd42a980222f5a153c01117a10a460088bcc851b00445e3427580222f4a12fc0110ac909760088c7e84b3004463d422d80222d6a111c01115d9083e0088b68841300445f741f780222fda0f4c01117e1078e0088be8833300445cf4195802230620c8c01118d9055e0088bec82a704b40f0413584020332097c84d035904763428ffb013d04663fc819881eb1fd43c140f18c761a843b640cd802203344e38c5e819b00443428c5e81930bb4146828f0522350a063c011004e307c00c804d04b20ed45eb40ad85f60ab2055c06f12f5023e0478032814f00445da8bd718c22f4a04fc1350121026604c897d1ee63de44038fe281331f1c4738f731faa20347bd409180ee00341688099013e0c1c04880a7238a2ecc56784e10baa1b4401e40a7802220dc3f0925d01563b6a048c0110132))))) (q (q (q (ReplayFast.packedGroup 6 0x21c04681d103ba0c34257816b07160e740ce81630d9a1824349883b13410676018845482d70c3449589f7106e26843c689768173047c57b40958072028404983a300f2025420c828d03c6150c177914104e622a4053c8bb07e60dc204ac1d1007202840498087079e0e8c03c841b04a6025405c80a6812b009c26384bb094608fc1e0853d02d61d3c3a98095041102e612982370836007c1fd843311de227c8a08272814f009c20584a300620f8201cc0f7079e040c05c83a31a7a0f2c01c82fd05ee0d0400f84c707fe1f340538999111621a492d826110221fb418183aa814f206469e834b014d00e61e58d3d03a2075c0ce8d1106960a744a787e10a52443c01c8db0833b0f2c69e81030172075c21d830b040e45e411b819d1a220d2c4a787e10a52443c0718daa81730b6405084191a7a0f2c158824305fa02841e584431a7a0ac40eb83a3003e1f3405c894f08390b6605080f705b10f7624d848e878b126c23743b98936117a1dac49b08c50ece24d84888763126c7c243af8936120a12fc49b04bd00ce25c8032875312dc0194081810200ca1cec62900650e5625a8032872312fc019438b8c3e00ca1c4c61300650df6256803286eb12a40194369894a00ca1afc49d00650d362618032866f12f401941eba0ae07aa000c4a700010cce31e83b885ff1a7c21a42eb866e0a3208cc6a502310ba634f866085cf1b0c37742e3896615ba16ec5f5072103b601780ec85b310bc04f4285908e0a120fcc2bd03f10ace081811c8017002c21842ab862625e2066c0cd16850a7e37e847a81eb1a9407a414387ba050a14bc3ff12590a0601983a908ca0dd213dc4b1006509de0ab819a84a70bec17a84c6847708040ac422d8cf20da207bd209020605bc3bf80f7040a02f2080c9b105cd00763998727012d005e00e80170201088e013885719c1083e01380f680f701ec2e0852320cd07ae8a788fd05c5069e24080328003097c29d89290002451a0bfc47b06de034c09d4083810600ca04bc4ed012e00ca0a5c6b1006503de40c801f0b3e1f9437740d788ba00ca050c0d701ee028437780d7084603dc1e2920081af03dc0bf81a7041e052c23e84f9082e19ec20987cb22ae0c044cc899b133e1a9449b88a511e207ac37780f702c605bc7fd811715ee199423980b50e2e00cc31f885101ae101415941eb829611f40d3820f22ae266c45284f908260c0435280f703d6088c0b1816f1ff6045c57b866508e602d43a982b301ae214431f803305ba08b20f5c40f0297213c07b814b0c1a088a0a5c1eb0fd213e420f81a7041e03dc0c2817f0c56052a0f5c42709f203dc42086630d4a3fec0a385350342154a0d3c1a7109613020d3c0f70d22069c7fd8222834f080423e40f781ee069604f86ee81ef213c69e8333047603dc4e9820f0f9a088c0bd8147030e101c21182b3043a094c0d2820709ea10fc3c0838f034e07ac70e41a581ee08ec111817b028e061c15982530fd20ccc10e89d3041e1f341ff822d034a09e418c82ef112a225c14f88b1126a265481280b5052e0f7c75e84690e9e0fd423991b50065094e11686d906fa1dbc27a8421063203bc17788c0847b10341a64191a2be003201dc03b032108ee29280f68443244448a84910e4a33420f8c6150b1213dc34d85d8833b20642048867003d063e3ae87790f6505ce0c78fe502e63faa0c7c18f0ffa20247ef418f9fce1ffc7eb417390063f72033c0670585052e1d987cb04ee204a04ec33d0c0501c60b9838b013a063c35280710a72052c0ce418f82e61a9407a8436813b05cc35282b9071601c40e8809d02161804740410b821613c4019409da09e0274246810b006505ce8a782b9055613c401982b90716126c1c4810a82a716244c9899909f6268a02ec81709ee088475e4049804e1604214830d0af6094c11e823b060a054c3cf87930f4a15141ce804905d221bc1f883eb1fda1f84218802306fe05842cc870d00b901262bd8305073a10a418681530f2615143d2879f004e094c11d823d0b02048c16c817320ea41fc3f086690cc619ac37b81f109fa1d34233804882a71e04186825304761604214854504f60ba41f58fed086219240118161031e054c0f7427b907e05ce1c6839502e5094e214828104f6405c17187930f1e049c12942818852424401383eb05020f1c7548fed0a521f84658812d03ae07ba140c28107d60fc48fb8f930862008a0b9c12703be079c0b9864882af0bac0f18157040213120abc2eb065a024417f84c705d6078c3e6832d002208fc8ec8999126e013410480e90822034494c81ef02760f040a785811c4e055a17fc2eb03c60bec19682eb03c60bfc27a841b047e0ab217fc10301210bae10390f48597213c81b423f8cf619f41e080a3041108c61dd8316832310248414135832a0874153412190b20482063c49b08d901161fd84010519007e09a80c7032201140ac924102b24be41cb801f05fe3fc4282401f82b24be41cb8327060e1d9c8a287c7242a007a022c0c7032208c400a859f020601da00ac59f0afe167c00a88550076111200ac59f02061a4420a809f203e461414e80451ec621549218015007608fc1988cb903b2376a121c265088508c60c880c702064be42b44191826a0b7c06381912412031c18b840b03220ec412e8d3d055208c485e83988463) (ReplayFast.packedGroup 6 0x139c014809b000a0d7c734829f0082190c31a85130005026e0b1802981f203b465d84e7028a39ac002835f1cd205ec014809a82f703b465d84e7028a39ac002835f1cd2446473b8bb11bda0a7c0bd8e6706c20cd41938639063e069c0ca417b81da32ec27381451cd605ec734835f000a06bc249878f0f3615ec09681271cea39cc6a08d870a2a151c23a41af8352399c0df8ded035e06d470541af81da32ec27386510b8e074c73b417b835203b465d84e70c9e19445d891190b7e37b473b817b000a026c73381af1c16074e40085fb1cf1026e0768cbb2356393c02084e7028a39ac249849701361c840318e751342361c4a982c703d105ee5d88ded01da32ec44285230be606ac70540ed81da05ce07c800482c71ad473d415190f601f41dc40ed828a39ac1ba84dd1cd2046c07681511ce61c6477b415186ea03b473987851cea15041dc90b9226505160e980f9000a135465d8395231a39a2095c78d1cf503e63d28e7a80ef104403b892701a219c44db40e781ce03e410280a1083604ac1008159060a0bd4104412b840a028420880d1040207d40ac867122be0ab419c40f981ce1da424240e78522039c57c842f04160acc0ac40e79cae0a42071c42b07ae0e6a06cc315002a4154050403b862a005405086a3007502060c382e880770c5400a80a110b215f405086850d7900e60d089d121b603e200ac015206200ae103831101c60c54185801500560cb4040803900764be41a587e10a520362040d29104d208ac3d58573244e02041988cac81b303f46cc40398056087401d832d0072081c00a92f906220c54071868f03f20d2c4bf816120420b4413a814f01b21f443f083bb01ce0f24227826481cf0a4c6db808100c633e201dc0150d1e25fc188802b002a00e40a781ff0a0a087410383ff204202d44d988b30f9a2472015c311005616ac201801506161a3c3bf9021084e213c220919906da0dcc8e9402b805607fc193402b840e005497c831106160c543478407022e07e41a5853f2042253c1688427109e05ec3579081088205142948791012200aa01cc01525f200e401d8117062d00ee188801525f200e41548207065a08741fe803b136622cc445834b129e08c42948508807702d4810403983fe0b7a00ac30b062a00e400a820710b2029c0ff8b70802b101c188905503fe056407b8ea9069600e40a8801508460f2401d85290fc20a9c480831704624a2200ac31101ee0544176801f002a14a490882a6807300e40b940a78d0a058a01cc315061603f42038151062207fc0ac81f906960b4405380f71d5205ec0738557003e1b8c1588275068208dc1d387d1007201e4040863f23ba368c3d4812a807300e48bc8241192a32aa01ccca30072367a0a8c15103fe05620a8c1d708ea0c440eb829101ee0ce41fe821d02e609e4185831505da039c2038ea901fa321c363841d079205420ebc31502e6029e42c868503f2029a0b9d055040d058e00680a79afa0b42008c17302c6029c008819d804e080415082de82c7029c00882a102c619ec0b9842f05da0f0c20d8e0282e70044053817302c6009c189810305da0c5418680cd06ce0a340f1867b0ea63abc13c8993173622ec15081590842075c3e5862b0ace093c0ce41d7884209e4125819d87e60b22053c19d03ae0c540b9801105da007c0f683670832029c75741ed803e07b428b853713aa02d457b41ed803e100413c8421041a42a420e88e9046e22ec16480ef08e9075e0ce831502e6058c176830d003e078c20d820908a219ec1d687530a7906761898315051a106c081833b02c60bb4251418d83da263a053c0a7132505ce773801082c705cc189827500220c5418683db07820efc2a688e91176058c1f0837101de09620b1c16305420f920b9c98b0021058e10083da82830efc2ad4121851a078c1ed8387074a0e5c3e5867b08420dac07781870b1207f402e889506ce24d49108e3c823b21ec12f40918072024409080298072077408e8091007207740e88859028224546c086bf07960f24341867f000e1f840b181730f5227dc860802907160944124845882e721640b9416383ba074404883c9007221640a086bf1b021a0c00386f522fe148469e818d0fd61e5c1c582ba829b152442141419afa199421c895b042104763518b4681bb4ad40fd83ce812300e408e81d70d0a07cc1f4895703ba04b4060833d029900e601c83c707920374049809081bb00e41e4808d078e0242046c03903a2077406e808d00720f1c0088027010e07748a081410fc214a47e990c10eee0a7c0b58fb31f3e41e41af80491f85050601c808703ae059405cc3852295023601c81d702c605942cb80c1229500e60ee80390142024c013808d1a7a0f2c1348011017205043f085292282058c7e989f702d5058e1ce838b08a905061a5808c817300e4050808d0796004469e8269004e021c04981d103ba075c366814102c602e4152819d20b238e20cec2a521c2091430441638fc214a43708f2f1ac105060088269004e162c0a08529053e06740b141418282163c3ab8884833b004413480270fc214a40b5827b226e06743d2902f1f7906760e98faa82d73b0478482491e81058e74c8f3104923be205cc58f0ba6198c4b9408d80720284074808c812b11441f082f50945023601c80a10126450404a83cf0172)) (q (ReplayFast.packedGroup 6 0x1bec001802d000239bc0e38807078a39e473d859d0f761f74429802880e70104000802d025613a2032c719025639d2025c5a703620f12020c0011cde00b42728e71020e00b4048804102b2139473880011cde012c4018e79071e06dc705404b805a0244020815909ca39c40008e6f10120f4c73b8355008f07046f640418ae600b60008e6f005a39ac89d8e7106d205ca016c495000239bc392872f1ce2200c73c40038bb60004737838b0c4200b47388e7b0152200c404880f1cf239dc733804101224544727883302b2141c2b880050006197c735806100e901062ed8001005a39bc73888031cf2203c73380a90c420e2c30a807d07ca056423586870082382c2ef8e6b0e5e134c161404180ca0e3c0d190691f4d00b60008e6f0c420e2c016807309b239ac2ee8e790e46010473d8833008d0106049800c805b0004737838b0bb6042407580411c16177c73584d909a232ec025802d1cce203473b8e211b6a05d45674041800239bc0208cbb03a2072c27084e51cce0cf435f880d12ca39dc4298db482130004737862102b200047914073815200047378621071618542ed807307ca0564235868701d61c8c0868e0b0212399c1e1884f1cf504360548073000239bc31081590a0e0e2c30a83e508d639a465d802f076a23fc43c85df00a239ac04284d103750426839838f24be173a075c0011cde176c73c832f0bba382c4ac8e6a80e702a465d80010bb6008c735872501d60cbc0398e0a81d700040548cbb0bb6010401681e68153000473785db1ce2200c404880f1cf239dc73391511995029649e8cca80fb00047378e710bb620244078e771cce45440488cca808f000473785df1c16176c0238e71000239bc404880f1cee41cc733404782b239d400084e109ca00142a081991dda0f643cc815a805b008c735802d067e39a2016c0411c1601440118e6b0e4a06a40008e6f006600bc2688047000a39dc08d802d1ffd012e0208e0b00a2008c73584cb1cd200bc26880050e4a01e40d480011cde37b40f285a7008e39dc7ff88fb11fe40ac43c896b010a1f340848e7b1b0e1e640558e731cea143c09f40478f76417437d8025078e01645674041804612647354023800239bc011837c805b23fc43c8084804701e40d480011cde01540208e6900fa02942ed85df1c16044c7278ccb04ae136c3918e67000a012c1c790731bda39dc016826d023616a4050801f010a1b1409d8873015201ac0239065004604f40ae40a580fa0104734847f00f2000473780a5021a39c40858ccb101215c408980eb1ced043603e80411cd201540d484db000a04340898e4f04ae1c7c73383b30096242c6f68879005a043e08d8084821b01e400081e703c2012e03e80411cd20004737804b039a228c7058e770bbe02944048e710dfa136c8654107901e399a07cc3b30e322462052ce7b00fa015405281031066160473a80050e3215041d990b9077102960d48055008239a403e80ed1cee000473780a1014a16a46f6811b021e041c0028d411b0e14b46728d3d02de027a052c0011cde0f1440489471ce2428c1d98719014903b60008e6f0e0e00a42ce83c5128e428c1d987150e3239c4052c78d1ce900a63dd8029119901f60208e6900aa06a40008e6f1cf2177424389071216201c3ff88030e2621e47338e771ce20f1426d859d000a01f404dc09b013b046c050409b8206009c04287e1005a0d546f6407d808239a473c80011cde06a44018e7109b600142ee8487120e1c4c1e2859d0ffe39dc37d890510f639ec23f807d0c62040c126804706de1e342838e750a820f7203ec6a101390106000847f00f2116c27780f909d500a610787e2803b15c40ac40019cf6010400084e31976007403e8103005239c41378e671996133c735857302b218fc0ea86311c16041c2f38d87231639e200ec0410002160400081630141000604d8cbb0082007431d8005005239c40008d870212016c735914f0052332a000c001014a39aa000c0291ce2026c66580350002462c3888e751976010400e8647000a015403a85410a0e0ec40ac81511209029604d80291996010400e863b229d026e0148e710082007431d800309be39a432380050da6350417186d3022a3502000c041003a18ec3238005005239c404d84df09ae000c7348e6b014a1b4c01a8d411cea1444000409b9cce00a4738826f197501d673a85410a75007602080ed1cd6135c04d802919960074138848b00ea0dec81e40ed813639a4002802908fe025c0768003021a3504369811f03ba076473381971a7a253c88740018a820002086c0291ce2045417140ed813600a423f80971ce239a400280ed1b0e044408680a08223040c02d40ed808218fc2ed80291ce21c543698d41073e421c47a80612146393c1d780350a8239d204dc04109be132473580291ce2026c0888145005203b20a2ccbb000a361c084805a8223010426f8cbb099239ac02a80291ce21c542ed83b3120a21ec31b80051cea15043d883b90a6204446a0409b8136010426f8cbb099200a432583570b8a05640de8dec8137010426f8cbb099239ac02a80291ce21c5400281a90c8a026c0ed8ded023600b40508085027221c485183b10a8239d4076c0351995026e7388e67100a202c73d8e791cee20cc41287b0808300a48a08e708053051473580ed1976) (q (ReplayFast.packedGroup 6 0xb740458f9f1eaa0d4c46682b505560fbc23b827e80bf263c1ed405b8746168c1e1405586320e1a025c01d084e036402a401d803a009642780d90d81007640c87e10a52016c02f837b013606b430285950f2a1df43bc878d0f0e009400e81a50d1e012a00ec159013e050c05283650e1a0074074826880bf0f3c02d80990d4a206429485270fc2027c0088f2700ee0fec02f832522ae266443480a902860e744ee40a9802242d470a83a11fe205844d8810680ef00442bf8077216a38541d08ff100f705844d880f080ef0044793814301163d6c052852b0bea02a403d80c905d5017e40c85290fc20044793807707c219ec0828143073a450402f41059fe20bec158407790321f8429480111e4e01dc08282fb04e9041640c87e10a5200447938c61089e26640a7888b10d2385492d8143073a098440a40998a4e05641f28327060e19ec3af85e90ddd016e40c81a900b60dec100818880b7206429487e103fe0284008855f0352016c1e88f27013236dc2b1815705820b147788bdf1f0502660d487b9002e05f49068e01035638ca02dc8190a521f840ff80a10022157c0d4809b035a18143c6805b07ae00d40828f7904aa3bc202dc7f90fc214a41eb8f791eda36dc02d8f67091624342fc8098820f066c178834081ef122c1234015814203dc050840d218a2ddc0508015218904161eb826681ff0fdc1ff837681f31a2c86689ca81e30a340f182ef063a0a8c00088a109fa255413488830d16096c3e883da81db3d4c7af913119dd00ce07680331a0a44dc687403386fa00cc7c740ed9f3e3ecc8988d1e80bf1f3402f40e18e760bc410680e081d713ac08586fd02fd02ae0088139014a007403780ab0ada0caa025c0d30095039e25583d68023395c008401d803a3eac68c91311f2d03867018c70805300a47cd80e71f1500a607080e7226a00a2070c0e1226e44c468e40298052342a073d13b1ed2425c68040e19f1a3ebc0198d0c818f33d41ca8f58803b00747c783751a0900761ca801c817b33dc7b583751ec902ce0a6884081530c4c16e40a58bea284409d409d881a03fc23392b2813722e4302408b87b6035c1b3408584a6078c177828c80fb09dc25d40758fe20c842158aac806f266449b8781102e1f2c2c4861502a616bc331845b1d020524109803680e7009c0504071834e15aa034c205014101963a982fb0a7901863e6808a80ab213c7a140538e9e1122028c0b31c2a11c4082404b837213fa023c0050b09010642a840912e900ee10e8000800b001401d90f4800b16042be80a10ae6001410582d902b1001605090c5014200142bf402f81ce0d9a016c67d132e2482014ccfd07523432011c0230052373c1b48dc680530cdc89d8dc2804737346e291391bad0076687835f1a31006607b857e800b083c05e8ffa800300047378019197600141a6839102e639c2002c01d003232ec0008e6f038a001200ec01919760004737805100a601547058e4f1cd6007473382b91ce2200c016401d803232ec0298e4f00aa39ac39980511c160004737880d100e39dc83b8e78800b006465d80011cde007473880291cf2201c3ff8e671cee011c011802f1cd2136c265846b000a39ac243890b10f2026a017c0230a0e006465d802f009600140208103010a21d443d80c6809739ec00e87a51ce1010602380a10032046c65d4023808e00747388019197605640118e6b09a2001404e801d1ce2006465d80231cd6132c73484d1000a0104705802f008e000473780291cf21ffc73b88071cce000c0818027010a21dc38983c5009616746078dec808f007473880291cf6000c00c80471cd61c9426584d11cd20014030815900820ccc31888fd0271010600c8cbb005e000473780291cf2201c7338003039a37b42d3804080c3007473884cb09a21a040008e7b0f320f6429940479cf600747388003003232ec01181590ae200143c68e750a8203c45ce40299cf6006465d80291cd6008c0ac8507003a39c4001804709b600143c680f91cea24142a0811c808f00640009004805300747388003003232ec0008e6f099639a40148e771ffe169447d8713078900a600e8e7109a2000401480471c4236d2023c6fb0e4644ba014c01d1ce21bec00c8cbb099639a401784d1000a000c0008e6f00521674020c3c5129a21e4087401d803200047378735101e200c7338e79014a000473788031cf2202473b87351cf6000c00c8cbb1cd613bc0858023003a03b2016c4991cf1006602080011cde011c030802d0032138473880011cde20244018e77114639e2030c041000239bc0e38e66808300b400c84e11ce20004737810700ca382c0168019099a39ac2708e71008200140008e6f012201c40ac8e4f0a0e018403a8e7b100620cc73c4065805a00642668e6b09c239c438a8003008200140008e6f05b620244838e770e261c1c1e288030b3a39e40148e21119900660008e6f005a019426c8e71101239dc4018e79101e399c0018e6901c2382c00c8ded06aa0244034819f02be088c2c687e0803306c400c40659cd2000c0208005005a00047378e6b09d201940398e750a820ebc481902900fa39dc2308e7b0f3239ca03ece6b000200b402084e900ca000c00280731cea15041d789070e26241443d8e6900fa399c0488041000a00b412f83b90a22243c3698d4080fb) (ReplayFast.packedGroup 6 0x206429487e10c96011c019820107b60e9418e818702aa39142f68e0480670c241f281590bd20632007c023002240e4007813b079e064c011800f000620642948021003a1f84008813b01a602ac01981db0196030409c9039079e10ac115801119620e3488589b103f600d48b64033802204ec065813903c21b9403780ea8047024c046400f800620643f085290042004400e857b000a1924007808d03c205b423380330922448c36582331961003e002857b0022000c40c801d03a221f401185f506fe04cc00780490f7101660ea81cd03a200840018819003a2bdc7fd866300b2001416b887d02961e943c78555069e396c42140599ff6198c57b80c1081a073470a81d503a200740078011027201ac551838500b245fc740801680b300840018819003a08bc1b78363011e4aa4633873e809b00740018021008a004402583cf15ee045c0b78ffb081a024406581e10cca198c33880dd0c923a041c280050d8a11e4037806d01be0dac0fe8895132a0134117836f012e46fc027d2bb1cb63ee4059404d8e7a025c1358ccb08a62cb2025c0210006206400e91c122fe33041e7801115ee045c0b7840d0122030406581e1045e0d741b78649093e001436287c300de025a020c0031032007429a81a10c96011c71783d11dce0564100841907b60e94336866e804334f400e8041008e192c01081a10a6a0f0c1ea8e2e808f232c2b2844c808300440018819003a03448af80e901aa04ec0998005199e0b74011c5290fc219240194021850e000c00e8021004634f41ed83a5070e104406882a10d3a19ec2c4861501aa07bc18e804f005d008e0118021050e000c00e90390822085c71e83db074a0e5c1c381e3005e16240404023803a192c0108003103240e410b804107b61acc1e1838703c603bc3e58dd9181e36ca010c02301a2004400e8047124e03a406a8663027604cc4d48005199e1e3c0104047808e15ec11d404780460d6c21780d1042e0044023804b009a46747e0830f01b60d4403a872c8097063c00e864b06b60a1c01781591196012c2f2855d056a0dbc2ac87852325012e0c7835b058626fc37c87850ab1011e0088023031e0074325842b06b610bc0688287088e0b741c98491005e26fc3b282390432156442090fb06521e14334852f02161f1442f80e306aa0e6a011c01d085e008c20882e70475010610b8131042e005c3dc80d1082210ac008817d069203ec11491cb04fa442c225402381a2004407480d5027604cc00287a5199e008616e86490295000e00e800300420044013804b076e0e6406880230c2a01040c880e9009a04ec099825d090a00143cf8ccf05ba19240384041804e00fa011c021004e007c12e835b0006007402580d107320edc008861504020b7c0c880e90a521f8409d8133000a23f432481a71f650086001876900b6000c69e83768007008400f800300b6143401182a906ee036447c85290fc20f8c050825d01ca12ec07e82f31b61008e215835b014200741078059050a1e0407e8331008e008c2bc87670ec208543c582630652210433487c500ce192c020857e804712443248022808f1e142bc40218006016c2868005008e008400e8649003e016c286835b09220edc003837704ba0e2406c88f9034e14a43f08fb280b70074217800d860200343774003803a040c008802706760edc1cc804b05f6000c2bd8005090a09741c481a701ae192479682d31e6d012e013903906ed000e00e80270732040c19d801f05f6000a01fc20105bd000e01381030676004410082df05420c5c01f821d0005007600e801f013606b4302837b108e14343b787950f0e106c25d825d01de01a4081804b06760fe417882cd033a22fc18b88ef1389012e20880d10a060ada00ec01d0096103400a801100b601941ed87cb00be01e406180d123e607bc0b380770ca2001410d813b09fe018c13e8203182212841ac854312823bc203bc01d081a012c00a807901a207bc0b391f30d860044114836f00ca0f6c02f83970c5601dc002821b18c604ec04c80630432080c3f7835900fd01e6025801d002a01941ed805f072e18ac3e5840d0d860d9c33e88190d4a0a343a98ebd1332266c49b88a5013e116c03c808b000a022406080cb014a1dfc332811901520c8c05783d5247502be1ea8cae815303040628384814b059c06282e08113001420686c306ce00440fa817703de26fc09b866502ce449483189b101ee05aa03cc01d00960054032840d0d860d9c1ed87cb051a3af44cc889100be0e5c315805b0022194400280a503de04ec09b814f02ce01e404481c9015e06146088418814b0074025801500ca017c3288005081a1b0c1b383db0f960a343a98ebd133622d40228011016a030405285bb02ce0b840f180890b41029600e804b002a019420686c306ce0f6c3e5828d1d7a266c45a8753008a017c00888190d4a16ec0f187811d020dec07a83d507d9027e2da85af029e19744ec81ee80bf0f6c3e5840d0d860d9c33e80110a9e2bdc8af81430c1e02d4022828d01ae017c3a98999133624dc45285af0cba147a032c41b003a027c00e840d0d8608ec00e840d0d86012c02d86a50a9e3fec3078671014a09d403283e6814b380c14a911704a5027e20686c322be08ea04cc22706cd01de008801d01a208a402583db0f96016c40c86a5088e)))) (q (q (ReplayFast.packedGroup 6 0xc05180088003001c0508003002e0034004802520ea05c40188000804f10bc293802f083a018419c4001800e01cc03e842f0142004487b8085079e000493b91ed0485009620d83fb085e001c05080110542059483a8fed02e2028c05c80c103260fa4043803503c204e41d1860f2216021409487e9086623ac476899510d242642c8400d800e0284001801100e6007c00482a102ca4a6418b90751fda05c419d80b907d6161c00690f70075007600380a10006008c00440178402009400380a10006002494c898b0022056419383a11c2a11c40118017029e007402980ce804b001c039803e80470044028401d800e01cc03e82f10402141200dc01101a203a409d4019830a106200ac0070142004411582a30001003e153875308e9001e003802b21e9001e081800680170a2414d4007802a0692002c005085a001c18582ca800f00145a580030142006400180051696166c37740058006002c07e8577109a00142a8868514564154053860f02b207fc1008b3916762c1434f80ef09ee1084003840d131642243bf81f5167a053c05a80d70cf214641168c8b122622544d181fd028e06140978b26800f002c82a80030aee2ce459d84f7160a03bc42680a702b203f4002855105162c5c0668007167a17f406b87d10fc236fa003c0ef0d4625b4003868d030e2c9c44e82fe8017000c005898b004a0692001c583004e15ec0118011000a15440019039001e006c12e82a906ee121425d801f09ee00340ce83170d3e03bc1008159013605c483a8399016a048c0d38c891afe152c11289208037006c2c18023000a15ec0019039001e131c153810305d603bc34f829109ee15444c583410402056483a812d017e0eac0d3802d0a95006e2c190390046011440b800f000616742bd8551003a0e1c1b3838303c613dc33e87531d5e09e44c9899b1126229428e898b016a02ec05b831d20ea056434f84210632236c42d81870306060400d401d801e000c2c1801d131609da00ed0390006160c00e820d13aa02d483a83c2803b0bc440b80030b0615ec008847501de08040ac898b02e241d419c80b5024635fc11288eb0531000e2c18002801f00a43c0858300160fac007868b132207ca007c583000a15ec1f59237001e03d4019801c806b077c70f8596803b05040ac853503420f5400e400f8af6004421687810a8a0a0c1c083eb246e160c0058023000a00d40ac8517006e262c34581f302f205a44da80f910de0f3400787310366448c1de85351b0638b47068547026900de00881270d9100d62c183eb00673fb40054029802210b43c085450b06002c009870b0246185a011c58300434a64005401d8c9e4534717400f80220402006c2a905e212ea005c025003a0034001c009000a003c008801d0c9200cc0018047001604b40109225006d0086002840d03de07d41a88e3b0cc60aec3d2878f1351002e004857b0006056400e8047000a1924007801100160c8404e808319c6088401487a51a41002e004857b0006056400e8047000a192429a81a1010632d2001c033003a002400286490af6003c010801100060f1c1e58023006a00e414082530f020104216800b0295010613582cf08ce1b2c3838e5b2576462201cc0330046003c00e8009000a192443e816f03c100ce00e800f00660024002864915ee04b49744033801e0024002857b25a6004410f801d0c920f0c0238f551eee1e947b89097226a3d8448a8cf0801700143d280f3107d0026007840d0022003c019821f0012008400e803715ee05bc00580c124560fc41918aa30b2e1c2c22b8138806f0f0c020403587b60e941c3841906ce1fb40c581f080670e8c004800f002240e420680330082008c0b78ffb0016016409c866501ba26c2019d0390012007417c800f074640e40208059022e007400184790042013404a818b075603840fb4009806a003c01080110006206400e88f9008a10341508033006e016c00887810f62172c2068321085645a400887810a8a0a8447c82e100720024740403984c636d437f80e6806f0074007801111f20a84023864b07861034190842b0042000c40c8f21006e1e042a28d8b00720b848bd403784a6048201ac01d0006010c007801111f2008402282a1006600d41f58321085600dc40c91a70402449409080d30d1e1e042a28d8b0479010e0218037001e0084001881915ee045c0b782af224a0d82021c037003a14d40d0864b008e38bc02b83c2806f0e8c008800f0042000c40c801d008600dc1f4834506420d0c1a3804100462bdc08b8ffb0272016429890190cc623f4025804f012d010e6dd800e806f0e8c3a7800f0042000c40c8049008600840018045001e0074150803304020f6c1d2828d070e0dac33d85890f960174411836701a600da024c02100060114007801d00920a84206803300b7080409040498746003c01080031032010e2068041022e449457b816f232900d62068c10801f000c010801d0092003c1d58455006a0c7a007c049000600840078259054e065401ac41b0cf602b2007c0490042000c81c8045001e09d40e78043029e13dc70a802e801f012401a800f000620643f085292072004411a82fb1e4d012600188190a5200d481c8021002200741ed83a5051a0e1c1b5867b0b1201741b390b51c2a01ec1d040358042000c81c8045003a) (ReplayFast.packedGroup 4 0xc74146867d0ea61f3418d82a3052d002e0068001000e02840088073001e03340058013054203c2005c00f0786001c0508003001200340008073019a0114146898b063a1f3400b81e30f022644011914b06ce02d406587531d7a26644cd80150546222c45a800a802f000400780070142000c004898b063a0e5c3458073019a004415e801706ce49b44c9889300360e9430283bd0bc61bcc09b401b830e015200bc0070142000c004800f13161a2c00882e701a638541d083e9024a13fc05880e3077a4bd2007c00720720282006c00700420282000c001000e0284001801b002d000600b800d000e02840018001004a00240098027000e028400080030f0200443a787b3085e005c0008013000e02840018009004a0044018800f079e050c01e4027885e05041fd80070142009c17d8291054e19f427b882113362294018907502e20f3c05a81c30ef61472013c41b0a7a19f401880268027001c0508003001200440b28fed02e202e41f5870a801f00043c0842d000e02840018009004a005c006842f002200c483a8fed02e21a2c29380cb07d20fac38581eb00260b9453b811f1c3e164c01580290ba2025c0ea879905aa02f407680c7001e1dec2a0802f004e0a3c73f402b8c8a1cda014c007014200444a887b70f61009600b80070142)) (q (ReplayFast.packedGroup 2 0xe1c00e81e301de414c18c83a5057e0ef47128daf0a024292007c0010016001c050903908320c6c03980ff001a0e5c00c841f0786000c004868b003e205c46c875f1326053c43f88db0a5e25a41bc828d074a1fa413c86a51d02078a006c0070142000c004800b003e000481c80a313164a6420c83670a4e) (q (ReplayFast.packedGroup 1 0xe3428001800e028400180091316001c050903900160004006839700320f0c20c800300121a2c00f8817002201cc18e83d101fe0c6c007867d06ce) (ReplayFast.packedGroup 0 0x14001888d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34041 : (runProg 6 (evenMask 217) (s34041,get4 s34041 0) p34041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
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
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h78 h79 h80 h103 h120 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3056 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 (R u15 Z783 15) 16),Z4103,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1509 29),Z5598,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2235,Z7245,Z2235,Z2235⟩⟩,⟨⟨(R u20 Z160 20),Z3375,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1082 93),Z4533,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5838,Z1770,Z1770⟩,⟨(R u109 Z2357 109),Z7514,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3642,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u20 Z1218 20),Z4808,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z1906 109),Z6841,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),Z7607,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3830,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1389,Z5003,Z1389,Z1389⟩,⟨(R u120 Z2075 120),Z7054,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7726 u64 64),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3182 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z898 20),Z4362,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5653,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u60 Z2252 60),(R Z7319 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z194,Z3501,Z194,Z194⟩,⟨Z1124,(R Z4591 u103 103),Z1124,Z1124⟩,⟨Z1821,Z6734,Z1821,Z1821⟩,⟨(R u109 Z2409 109),Z7533,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z382,Z3682,Z382,Z382⟩,⟨(R u93 Z1281 93),Z4832,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1950,(R Z6868 u64 64),Z1950,Z1950⟩,⟨(R u113 Z2602 113),Z7636,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z561 u79 79),Z3881,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1412,Z5036,Z1412,Z1412⟩,⟨Z2139,Z7098,Z2139,Z2139⟩,⟨(R u120 Z2881 120),(R Z7753 u64 64),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R Z3260 u125 125) 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z984 u84 84),(R Z4440 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1655 u80 80),Z5715,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2279,Z7371,Z2279,Z2279⟩⟩,⟨⟨(R u78 Z275 78),Z3542,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1154,Z4651,Z1154,Z1154⟩,⟨Z1837,Z6800,Z1837,Z1837⟩,⟨(R Z2487 u80 80),Z7549,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u1 Z420 1),Z3719,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1333,Z4854,Z1333,Z1333⟩,⟨Z1983,Z6947,Z1983,Z1983⟩,⟨(R u49 Z2682 49),Z7670,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z578 16),Z4009,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u60 Z1432 60),(R Z5456 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2175,(R Z7136 u64 64),Z2175,Z2175⟩,⟨(R u113 Z2933 113),Z7798,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3320,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1002 20),Z4515,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1733,(R Z5753 u103 103),Z1733,Z1733⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7498,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u15 Z302 15),Z3594,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1193,Z4740,Z1193,Z1193⟩,⟨Z1860,Z6821,Z1860,Z1860⟩,⟨(R u113 Z2517 113),Z7569,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3760,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1357,Z4884,Z1357,Z1357⟩,⟨Z2043,Z6987,Z2043,Z2043⟩,⟨(R u120 Z2771 120),Z7698,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4043,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1477 29),Z5533,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2199,Z7164,Z2199,Z2199⟩,⟨(R Z2995 u124 124),(R Z7836 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3066 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 (R u15 Z787 15) 16),Z4322,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1530 93),Z5602,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2239,Z7307,Z2239,Z2239⟩⟩,⟨⟨Z174,Z3413,Z174,Z174⟩,⟨Z1096,Z4546,Z1096,Z1096⟩,⟨Z1789,Z6123,Z1789,Z1789⟩,⟨(R u109 Z2361 109),Z7518,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z360,Z3649,Z360,Z360⟩,⟨Z1235,Z4817,Z1235,Z1235⟩,⟨Z1925,Z6848,Z1925,Z1925⟩,⟨(R u113 Z2557 113),Z7615,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3860,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1393,Z5007,Z1393,Z1393⟩,⟨(R u45 Z2084 45),Z7084,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2869 120),Z7733,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z3205 u125 125),Z35,Z35⟩,⟨Z927,Z4379,Z927,Z927⟩,⟨(R u93 Z1590 93),Z5658,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z2256 60),Z7340,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3508,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,Z4602,Z1133,Z1133⟩,⟨Z1825,Z6743,Z1825,Z1825⟩,⟨(R u16 Z2442 16),Z7537,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z389,Z3690,Z389,Z389⟩,⟨(R u93 Z1293 93),Z4839,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,(R Z6873 u64 64),Z1960,Z1960⟩,⟨(R u113 Z2612 113),(R Z7642 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z3976,Z565,Z565⟩,⟨Z1416,Z5420,Z1416,Z1416⟩,⟨Z2152,Z7103,Z2152,Z2152⟩,⟨(R u120 Z2885 120),Z7770,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3293 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z990 20),Z4451,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1659,Z5720,Z1659,Z1659⟩,⟨(R Z2289 u124 124),(R Z7382 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u78 Z282 78),Z3566,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1169,Z4666,Z1169,Z1169⟩,⟨Z1846,(R Z6805 u64 64),Z1846,Z1846⟩,⟨(R u49 Z2505 49),Z7553,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3726,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z4861,Z1341,Z1341⟩,⟨Z1998,Z6951,Z1998,Z1998⟩,⟨(R u113 Z2719 113),(R Z7677 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z589,Z4014,Z589,Z589⟩,⟨Z1445,Z5462,Z1445,Z1445⟩,⟨Z2179,Z7142,Z2179,Z2179⟩,⟨(R u60 Z2947 60),Z7808,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3333,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1006 20),Z4519,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1737,Z5769,Z1737,Z1737⟩,⟨(R u109 Z2318 109),Z7502,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u15 Z314 15),Z3614,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1198,Z4744,Z1198,Z1198⟩,⟨Z1865,(R Z6828 u64 64),Z1865,Z1865⟩,⟨Z2522,Z7575,Z2522,Z2522⟩⟩,⟨⟨(R u78 Z492 78),Z3765,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1363,Z4896,Z1363,Z1363⟩,⟨(R Z2053 u56 56),(R Z7008 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2775 120),(R Z7704 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4075,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),Z5537,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2210,Z7174,Z2210,Z2210⟩,⟨Z2999,(R Z7845 u64 64),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u60 Z3074 60) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4328,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5609 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2243,Z7311,Z2243,Z2243⟩⟩,⟨⟨Z182,Z3434,Z182,Z182⟩,⟨Z1111,(R Z4557 u103 103),Z1111,Z1111⟩,⟨(R Z1812 u103 103),(R Z6291 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7522,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z366,Z3658,Z366,Z366⟩,⟨(R u120 Z1242 120),Z4821,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1937,(R Z6855 u64 64),Z1937,Z1937⟩,⟨(R u49 Z2576 49),Z7620,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z542,Z3868,Z542,Z542⟩,⟨Z1401,Z5014,Z1401,Z1401⟩,⟨(R u109 Z2115 109),Z7088,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2873 120),(R Z7740 u64 64),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3209 u125 125),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z933 u84 84),Z4403,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u16 Z1623 16),Z5688,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u60 Z2262 60),Z7349,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3528,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R Z4625 u103 103),Z1142,Z1142⟩,⟨Z1829,Z6757,Z1829,Z1829⟩,⟨Z2469,Z7541,Z2469,Z2469⟩⟩,⟨⟨Z398,Z3706,Z398,Z398⟩,⟨Z1315,Z4843,Z1315,Z1315⟩,⟨Z1969,(R Z6880 u64 64),Z1969,Z1969⟩,⟨(R u113 Z2616 113),Z7649,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z569,Z3996,Z569,Z569⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5434,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2158,Z7115,Z2158,Z2158⟩,⟨(R u120 Z2889 120),Z7777,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3300 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z994 20),Z4470,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5727 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2294 u124 124),Z7490,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u78 Z287 78),Z3574,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1178,Z4687,Z1178,Z1178⟩,⟨Z1850,Z6811,Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z7557,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z463,Z3735,Z463,Z463⟩,⟨Z1347,Z4869,Z1347,Z1347⟩,⟨Z2030,Z6955,Z2030,Z2030⟩,⟨Z2743,Z7688,Z2743,Z2743⟩⟩,⟨⟨Z599,(R Z4020 u103 103),Z599,Z599⟩,⟨(R Z1462 u124 124),(R Z5483 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2184,Z7147,Z2184,Z2184⟩,⟨Z2965,(R Z7816 u64 64),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1013 20),(R Z4524 u103 103),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1755,Z5796,Z1755,Z1755⟩,⟨Z2329,Z7506,Z2329,Z2329⟩⟩,⟨⟨Z323,Z3619,Z323,Z323⟩,⟨Z1203,Z4799,Z1203,Z1203⟩,⟨Z1869,Z6832,Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z7585,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3810,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1376,(R Z4971 u103 103),Z1376,Z1376⟩,⟨Z2067,Z7016,Z2067,Z2067⟩,⟨Z2803,Z7712,Z2803,Z2803⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4080,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1493 93),(R Z5561 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2217,Z7206,Z2217,Z2217⟩,(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4343,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5627 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2247,Z7315,Z2247,Z2247⟩⟩,⟨⟨(R Z190 u84 84),Z3464,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1119,Z4571,Z1119,Z1119⟩,⟨(R Z1817 u103 103),Z6619,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7528,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨(R u16 Z370 16),Z3675,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1254,Z4828,Z1254,Z1254⟩,⟨Z1946,Z6860,Z1946,Z1946⟩,⟨(R u49 Z2587 49),(R Z7629 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z554,Z3876,Z554,Z554⟩,⟨Z1408,Z5024,Z1408,Z1408⟩,⟨(R u109 Z2128 109),Z7092,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2877 120),(R Z7747 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3254 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z962,Z4427,Z962,Z962⟩,⟨Z1645,(R Z5709 u103 103),Z1645,Z1645⟩,⟨Z2272,Z7362,Z2272,Z2272⟩⟩,⟨⟨Z263,Z3534,Z263,Z263⟩,⟨Z1146,(R Z4632 u103 103),Z1146,Z1146⟩,⟨Z1833,Z6793,Z1833,Z1833⟩,⟨(R Z2483 u80 80),(R Z7545 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z404 u80 80),Z3712,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1329,Z4850,Z1329,Z1329⟩,⟨Z1974,(R Z6900 u64 64),Z1974,Z1974⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7654,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z574,Z4005,Z574,Z574⟩,⟨(R u20 Z1427 20),Z5443,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2164,(R Z7127 u64 64),Z2164,Z2164⟩,⟨(R u49 Z2895 49),Z7788,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u120 Z3310 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z998 20),Z4495,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5736,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2302 45),Z7494,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u78 Z291 78),Z3579,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1186,Z4736,Z1186,Z1186⟩,⟨Z1854,(R Z6817 u64 64),Z1854,Z1854⟩,⟨(R u113 Z2513 113),(R Z7563 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3741,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1353,(R Z4877 u103 103),Z1353,Z1353⟩,⟨Z2035,Z6963,Z2035,Z2035⟩,⟨(R u120 Z2762 120),Z7692,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z606,Z4030,Z606,Z606⟩,⟨(R u29 Z1469 29),Z5510,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2188,Z7155,Z2188,Z2188⟩,⟨Z2990,Z7824,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z141,Z141⟩,⟨(R u29 Z1044 29),Z4529,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z5809,Z1761,Z1761⟩,⟨(R u45 Z2334 45),Z7510,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3635,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1209,Z4804,Z1209,Z1209⟩,⟨(R u45 Z1879 45),Z6836,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2549 113),Z7594,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3821,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1383,Z4986,Z1383,Z1383⟩,⟨Z2071,Z7028,Z2071,Z2071⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7720,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4095,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1502 29),Z5579,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2224,Z7233,Z2224,Z2224⟩,(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3060 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 (R u15 Z784 15) 16),Z4104,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1527 93),Z5599,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2236,Z7272,Z2236,Z2236⟩⟩,⟨⟨(R u20 Z161 20),Z3382,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1083 93),Z4534,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1786,Z5845,Z1786,Z1786⟩,⟨(R u109 Z2358 109),Z7515,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z353,Z3644,Z353,Z353⟩,⟨(R Z1225 u56 56),Z4813,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z1917 109),Z6842,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2554 113),Z7608,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3854,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1390,(R Z5004 u103 103),Z1390,Z1390⟩,⟨(R u120 Z2076 120),Z7057,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u127 Z2831 127),Z7727,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3183,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z4363,Z900,Z900⟩,⟨(R u93 Z1580 93),Z5654,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2253,Z7325,Z2253,Z2253⟩⟩,⟨⟨(R u1 Z195 1),Z3503,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R Z4592 u103 103),Z1127,Z1127⟩,⟨Z1822,Z6735,Z1822,Z1822⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7534,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z383,Z3683,Z383,Z383⟩,⟨(R u93 Z1286 93),Z4833,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,Z6869,Z1951,Z1951⟩,⟨(R u113 Z2603 113),Z7637,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z562,Z3915,Z562,Z562⟩,⟨Z1413,Z5037,Z1413,Z1413⟩,⟨Z2145,Z7099,Z2145,Z2145⟩,⟨(R u120 Z2882 120),(R Z7758 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 (R Z3261 u125 125) 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z985 u84 84),Z4442,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1656 u80 80),(R Z5717 u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2281,Z7377,Z2281,Z2281⟩⟩,⟨⟨Z276,Z3550,Z276,Z276⟩,⟨Z1155,Z4652,Z1155,Z1155⟩,⟨Z1838,Z6801,Z1838,Z1838⟩,⟨(R u49 Z2490 49),Z7550,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3721,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z4857,Z1335,Z1335⟩,⟨Z1984,Z6948,Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z7671,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4010,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5457,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2176,Z7137,Z2176,Z2176⟩,⟨(R u113 Z2934 113),Z7800,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3323,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1003 20),Z4516,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1734,Z5756,Z1734,Z1734⟩,⟨(R u109 Z2313 109),Z7499,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u15 Z308 15),Z3595,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1195,Z4741,Z1195,Z1195⟩,⟨Z1862,Z6822,Z1862,Z1862⟩,⟨(R u113 Z2518 113),Z7570,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z488,Z3761,Z488,Z488⟩,⟨Z1358,Z4887,Z1358,Z1358⟩,⟨Z2045,(R Z6991 u64 64),Z2045,Z2045⟩,⟨(R u120 Z2772 120),Z7699,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4044,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1479 29),(R Z5534 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2204,(R Z7166 u64 64),Z2204,Z2204⟩,⟨(R Z2996 u124 124),Z7840,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3067 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z794 16),Z4323,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1531 93),Z5603,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2240,Z7308,Z2240,Z2240⟩⟩,⟨⟨Z176,Z3417,Z176,Z176⟩,⟨Z1102,Z4547,Z1102,Z1102⟩,⟨Z1791,Z6131,Z1791,Z1791⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7519,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3651,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u120 Z1236 120),(R Z4818 u103 103),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1927,Z6849,Z1927,Z1927⟩,⟨(R u113 Z2558 113),Z7616,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,Z5010,Z1394,Z1394⟩,⟨(R u45 Z2089 45),Z7085,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2870 120),Z7734,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3206 u125 125),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z930 u84 84),(R Z4390 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5661,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u60 Z2258 60),(R Z7342 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3512,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1135,Z4603,Z1135,Z1135⟩,⟨Z1826,Z6745,Z1826,Z1826⟩,⟨(R u16 Z2453 16),(R Z7538 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z391,Z3691,Z391,Z391⟩,⟨Z1304,Z4840,Z1304,Z1304⟩,⟨Z1962,Z6874,Z1962,Z1962⟩,⟨(R u113 Z2613 113),Z7643,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3990,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1417 60),Z5425,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2154,Z7104,Z2154,Z2154⟩,⟨(R u120 Z2886 120),Z7773,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3294 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z991 20),Z4452,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5723,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2291 u124 124),(R Z7396 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u78 Z284 78),Z3568,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1170,Z4667,Z1170,Z1170⟩,⟨Z1847,Z6806,Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z7554,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3729,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z4862,Z1343,Z1343⟩,⟨Z1999,Z6952,Z1999,Z1999⟩,⟨(R u113 Z2720 113),Z7683,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z593,Z4015,Z593,Z593⟩,⟨Z1451,Z5468,Z1451,Z1451⟩,⟨Z2181,(R Z7144 u64 64),Z2181,Z2181⟩,⟨(R u60 Z2958 60),Z7809,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3335,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1007 20),Z4520,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1749,Z5774,Z1749,Z1749⟩,⟨(R u109 Z2319 109),Z7503,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u15 Z315 15),Z3615,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1199,Z4745,Z1199,Z1199⟩,⟨Z1866,Z6829,Z1866,Z1866⟩,⟨(R u49 Z2524 49),(R Z7577 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z495,Z3767,Z495,Z495⟩,⟨Z1368,Z4955,Z1368,Z1368⟩,⟨(R Z2054 u56 56),Z7009,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 Z2776 120),Z7708,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 Z714 78),Z4077,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1486 93),Z5540,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2211,Z7202,Z2211,Z2211⟩,⟨(R u60 Z3007 60),(R Z7852 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u60 Z3075 60) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4330,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5610,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2244,Z7312,Z2244,Z2244⟩⟩,⟨⟨Z185,Z3460,Z185,Z185⟩,⟨Z1114,(R Z4559 u103 103),Z1114,Z1114⟩,⟨(R Z1813 u103 103),Z6351,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2382,Z7523,Z2382,Z2382⟩⟩,⟨⟨(R u16 Z367 16),Z3671,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u120 Z1243 120),Z4824,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1940,Z6856,Z1940,Z1940⟩,⟨(R u49 Z2577 49),(R Z7622 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z546,Z3873,Z546,Z546⟩,⟨Z1404,Z5015,Z1404,Z1404⟩,⟨(R u109 Z2116 109),Z7089,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2874 120),Z7741,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3242 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,Z4404,Z934,Z934⟩,⟨(R Z1628 u64 64),Z5693,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2264,Z7350,Z2264,Z2264⟩⟩,⟨⟨(R Z244 u77 77),Z3530,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1143,(R Z4627 u103 103),Z1143,Z1143⟩,⟨Z1830,Z6768,Z1830,Z1830⟩,⟨Z2475,Z7542,Z2475,Z2475⟩⟩,⟨⟨(R Z400 u80 80),Z3707,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1316,Z4844,Z1316,Z1316⟩,⟨Z1971,(R Z6882 u64 64),Z1971,Z1971⟩,⟨(R u113 Z2617 113),(R Z7651 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3998,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1423 60),Z5436,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2159,Z7121,Z2159,Z2159⟩,⟨(R u120 Z2890 120),Z7779,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u120 Z3304 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z995 20),Z4471,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5730 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2297 45),Z7491,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u78 Z288 78),Z3575,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1180,Z4702,Z1180,Z1180⟩,⟨Z1851,Z6812,Z1851,Z1851⟩,⟨(R u113 Z2510 113),(R Z7560 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z469,Z3737,Z469,Z469⟩,⟨Z1348,Z4871,Z1348,Z1348⟩,⟨Z2031,Z6956,Z2031,Z2031⟩,⟨Z2754,Z7689,Z2754,Z2754⟩⟩,⟨⟨Z600,Z4023,Z600,Z600⟩,⟨(R (R Z1463 u84 84) u124 124),Z5489,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2185,Z7149,Z2185,Z2185⟩,⟨Z2978,Z7820,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3352,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1014 20),Z4526,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R u45 Z2330 45),Z7507,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z329,Z3620,Z329,Z329⟩,⟨Z1204,Z4800,Z1204,Z1204⟩,⟨Z1870,Z6833,Z1870,Z1870⟩,⟨(R u49 Z2529 49),(R Z7587 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z500,Z3811,Z500,Z500⟩,⟨Z1380,Z4974,Z1380,Z1380⟩,⟨(R u120 Z2068 120),Z7017,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2806,Z7715,Z2806,Z2806⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4087,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5564 u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2219,Z7207,Z2219,Z2219⟩,Z3041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3179 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4350,Z883,Z883⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5633,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u60 Z2248 60),Z7316,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R Z191 u84 84),Z3465,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1120,Z4572,Z1120,Z1120⟩,⟨Z1818,(R Z6627 u64 64),Z1818,Z1818⟩,⟨(R u45 Z2393 45),Z7529,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u16 Z371 16),Z3677,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1255 29),Z4829,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,(R Z6862 u64 64),Z1947,Z1947⟩,⟨(R u49 Z2589 49),(R Z7631 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z558,Z3877,Z558,Z558⟩,⟨Z1409,(R Z5029 u103 103),Z1409,Z1409⟩,⟨Z2133,Z7093,Z2133,Z2133⟩,⟨(R u120 Z2878 120),Z7748,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3255 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,Z4428,Z979,Z979⟩,⟨Z1650,Z5710,Z1650,Z1650⟩,⟨Z2273,Z7363,Z2273,Z2273⟩⟩,⟨⟨Z266,Z3536,Z266,Z266⟩,⟨Z1147,(R Z4642 u103 103),Z1147,Z1147⟩,⟨Z1834,Z6794,Z1834,Z1834⟩,⟨(R Z2484 u80 80),Z7546,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z405 u80 80),Z3715,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1330,(R Z4851 u103 103),Z1330,Z1330⟩,⟨Z1975,Z6903,Z1975,Z1975⟩,⟨(R u120 Z2660 120),(R Z7659 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z575,Z4006,Z575,Z575⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5449,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2166,Z7128,Z2166,Z2166⟩,⟨(R u113 Z2921 113),(R Z7793 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3317,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z999 20),Z4496,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u45 Z2303 45),Z7495,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u78 Z293 78),Z3589,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1187,Z4737,Z1187,Z1187⟩,⟨Z1856,Z6818,Z1856,Z1856⟩,⟨(R u113 Z2514 113),(R Z7565 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3756,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1354,(R Z4878 u103 103),Z1354,Z1354⟩,⟨Z2037,(R Z6970 u64 64),Z2037,Z2037⟩,⟨(R u120 Z2763 120),Z7694,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z607,Z4031,Z607,Z607⟩,⟨(R u29 Z1472 29),Z5516,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2189,(R Z7157 u64 64),Z2189,Z2189⟩,⟨Z2991,Z7830,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3363,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u93 Z1070 93),Z4530,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,(R Z5818 u103 103),Z1762,Z1762⟩,⟨(R u45 Z2335 45),(R Z7511 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3637,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1212 20),(R Z4805 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z1880 45),(R Z6838 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2550 113),Z7598,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z504 78),Z3823,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1384,Z4991,Z1384,Z1384⟩,⟨(R u120 Z2072 120),(R Z7033 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2817 120),Z7721,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 (R u15 Z730 15) 16),Z4099,(R u16 (R u15 Z730 15) 16),(R u16 (R u15 Z730 15) 16)⟩,⟨(R u29 Z1504 29),Z5587,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2225,Z7235,Z2225,Z2225⟩,(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3061 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 (R u15 Z785 15) 16),Z4115,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1528 93),(R Z5600 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2237,Z7275,Z2237,Z2237⟩⟩,⟨⟨Z163,Z3384,Z163,Z163⟩,⟨Z1091,Z4535,Z1091,Z1091⟩,⟨Z1787,Z5855,Z1787,Z1787⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7516,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z357,Z3645,Z357,Z357⟩,⟨Z1230,Z4815,Z1230,Z1230⟩,⟨(R Z1920 u103 103),Z6845,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2555 113),(R Z7611 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3858,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1391,Z5005,Z1391,Z1391⟩,⟨(R Z2078 u103 103),Z7082,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2867 120),Z7730,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3195,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,Z4370,Z901,Z901⟩,⟨(R u93 Z1581 93),(R Z5655 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 Z2254 60),Z7332,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3505,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1131,Z4595,Z1131,Z1131⟩,⟨Z1823,Z6737,Z1823,Z1823⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7535,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z385,Z3684,Z385,Z385⟩,⟨(R u93 Z1287 93),Z4836,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1954,Z6870,Z1954,Z1954⟩,⟨(R u113 Z2604 113),Z7638,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z563 u79 79),Z3974,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1414,Z5042,Z1414,Z1414⟩,⟨Z2150,Z7101,Z2150,Z2150⟩,⟨(R u120 Z2883 120),(R Z7767 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R Z3263 u125 125) 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z986 u84 84),Z4443,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1657 u80 80),Z5718,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2283,Z7380,Z2283,Z2283⟩⟩,⟨⟨Z277,Z3563,Z277,Z277⟩,⟨Z1158,Z4655,Z1158,Z1158⟩,⟨Z1840,Z6802,Z1840,Z1840⟩,⟨(R u49 Z2494 49),(R Z7551 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,Z4859,Z1336,Z1336⟩,⟨Z1987,Z6949,Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R Z7672 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z583 16),Z4011,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1440,Z5458,Z1440,Z1440⟩,⟨Z2177,Z7138,Z2177,Z2177⟩,⟨(R Z2942 u125 125),(R Z7802 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1004 20),Z4517,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1735,(R Z5762 u103 103),Z1735,Z1735⟩,⟨(R u109 Z2314 109),(R Z7500 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u15 Z309 15),Z3596,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1196,Z4742,Z1196,Z1196⟩,⟨Z1863,Z6823,Z1863,Z1863⟩,⟨(R u113 Z2519 113),Z7571,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z489,Z3762,Z489,Z489⟩,⟨Z1359,Z4889,Z1359,Z1359⟩,⟨(R Z2051 u56 56),Z6994,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2773 120),Z7701,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z615,Z4062,Z615,Z615⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5535,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2207,(R Z7169 u64 64),Z2207,Z2207⟩,⟨Z2997,(R Z7841 u64 64),Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3068 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z797 16),Z4326,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5606,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2241,Z7309,Z2241,Z2241⟩⟩,⟨⟨Z178,Z3422,Z178,Z178⟩,⟨Z1107,Z4548,Z1107,Z1107⟩,⟨Z1799,(R Z6167 u64 64),Z1799,Z1799⟩,⟨(R u109 Z2363 109),Z7520,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3653,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u120 Z1237 120),Z4819,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1930,Z6850,Z1930,Z1930⟩,⟨Z2574,(R Z7617 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z536,Z3864,Z536,Z536⟩,⟨Z1395,Z5012,Z1395,Z1395⟩,⟨Z2107,Z7086,Z2107,Z2107⟩,⟨(R u120 Z2871 120),Z7735,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3207 u125 125),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z931 u84 84),Z4395,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5667,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u60 Z2259 60),Z7344,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3514,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,Z4604,Z1137,Z1137⟩,⟨Z1827,(R Z6747 u64 64),Z1827,Z1827⟩,⟨(R Z2456 u64 64),Z7539,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z392,Z3694,Z392,Z392⟩,⟨Z1307,(R Z4841 u103 103),Z1307,Z1307⟩,⟨Z1963,Z6875,Z1963,Z1963⟩,⟨(R u113 Z2614 113),Z7645,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z567,Z3991,Z567,Z567⟩,⟨(R u20 Z1418 20),Z5426,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2156,(R Z7106 u64 64),Z2156,Z2156⟩,⟨(R u120 Z2887 120),(R Z7775 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R u120 Z3298 120) 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z992 20),Z4462,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5725 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2292 u124 124),(R Z7397 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z285,Z3570,Z285,Z285⟩,⟨Z1172,Z4675,Z1172,Z1172⟩,⟨Z1848,Z6807,Z1848,Z1848⟩,⟨(R u113 Z2507 113),Z7555,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3732,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1345,Z4863,Z1345,Z1345⟩,⟨Z2001,Z6953,Z2001,Z2001⟩,⟨(R Z2731 u125 125),(R Z7686 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z594,Z4016,Z594,Z594⟩,⟨(R Z1460 u84 84),Z5476,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2182,Z7145,Z2182,Z2182⟩,⟨(R u60 Z2959 60),(R Z7811 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3339,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1008 20),(R Z4522 u103 103),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1752,Z5781,Z1752,Z1752⟩,⟨(R u109 Z2322 109),Z7504,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z316,Z3616,Z316,Z316⟩,⟨Z1201,Z4746,Z1201,Z1201⟩,⟨Z1867,Z6830,Z1867,Z1867⟩,⟨(R u49 Z2525 49),Z7582,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3773,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1369,Z4961,Z1369,Z1369⟩,⟨(R Z2055 u56 56),Z7012,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2785,Z7709,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z715 78),Z4078,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1489 93),Z5546,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2212,Z7203,Z2212,Z2212⟩,(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u60 Z3078 60) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4334,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5612,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u60 Z2245 60),Z7313,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R Z188 u84 84),Z3462,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1116,Z4563,Z1116,Z1116⟩,⟨(R Z1814 u103 103),(R Z6531 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2383 45),Z7524,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u16 Z368 16),Z3672,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u120 Z1247 120),Z4826,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1943,Z6857,Z1943,Z1943⟩,⟨(R u49 Z2578 49),Z7623,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z547,Z3874,Z547,Z547⟩,⟨Z1406,Z5016,Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z7090,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2875 120),Z7742,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3243 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z4415,Z936,Z936⟩,⟨Z1637,Z5700,Z1637,Z1637⟩,⟨Z2269,Z7353,Z2269,Z2269⟩⟩,⟨⟨Z247,Z3531,Z247,Z247⟩,⟨Z1144,(R Z4630 u103 103),Z1144,Z1144⟩,⟨Z1831,Z6772,Z1831,Z1831⟩,⟨Z2478,Z7543,Z2478,Z2478⟩⟩,⟨⟨(R Z401 u80 80),Z3708,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,Z4847,Z1323,Z1323⟩,⟨Z1972,Z6887,Z1972,Z1972⟩,⟨Z2628,Z7652,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z571 16),Z3999,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u20 Z1424 20),Z5438,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2160,Z7122,Z2160,Z2160⟩,⟨(R u120 Z2892 120),(R Z7781 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u120 Z3305 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z996 20),Z4479,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5732,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2298 45),Z7492,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z289,Z3577,Z289,Z289⟩,⟨Z1181,Z4703,Z1181,Z1181⟩,⟨Z1852,Z6813,Z1852,Z1852⟩,⟨(R u113 Z2511 113),Z7561,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z475,Z3738,Z475,Z475⟩,⟨Z1349,Z4874,Z1349,Z1349⟩,⟨Z2032,Z6957,Z2032,Z2032⟩,⟨(R Z2755 u56 56),Z7690,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z601,Z4027,Z601,Z601⟩,⟨(R (R Z1464 u84 84) u124 124),Z5494,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2186,(R Z7151 u64 64),Z2186,Z2186⟩,⟨Z2979,Z7821,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1015 20),Z4527,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1759,Z5800,Z1759,Z1759⟩,⟨(R u45 Z2331 45),Z7508,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z332,Z3632,Z332,Z332⟩,⟨(R u20 Z1206 20),Z4802,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1871,Z6834,Z1871,Z1871⟩,⟨(R u49 Z2530 49),Z7588,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z501,Z3816,Z501,Z501⟩,⟨Z1381,Z4980,Z1381,Z1381⟩,⟨Z2069,Z7019,Z2069,Z2069⟩,⟨(R Z2810 u56 56),Z7716,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4091 u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1500,Z5567,Z1500,Z1500⟩,⟨Z2222,Z7208,Z2222,Z2222⟩,(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3180 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z894 20),Z4351,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1564 29),Z5638,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2249,Z7317,Z2249,Z2249⟩⟩,⟨⟨(R Z192 u84 84),Z3467,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1121,Z4583,Z1121,Z1121⟩,⟨Z1819,Z6717,Z1819,Z1819⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7531,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R u16 Z373 16),Z3679,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 Z1260 29),(R Z4830 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1948,Z6863,Z1948,Z1948⟩,⟨(R u49 Z2590 49),Z7633,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z559 u79 79),Z3878,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1410,(R Z5030 u103 103),Z1410,Z1410⟩,⟨Z2136,(R Z7094 u64 64),Z2136,Z2136⟩,⟨(R u120 Z2879 120),Z7749,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R Z3258 u125 125) 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,Z4431,Z980,Z980⟩,⟨(R Z1653 u80 80),Z5711,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2275,Z7364,Z2275,Z2275⟩⟩,⟨⟨(R Z269 u14 14),Z3538,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1148,(R Z4643 u103 103),Z1148,Z1148⟩,⟨Z1835,Z6795,Z1835,Z1835⟩,⟨(R Z2485 u80 80),Z7547,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z406,Z3716,Z406,Z406⟩,⟨Z1331,Z4852,Z1331,Z1331⟩,⟨Z1976,Z6918,Z1976,Z1976⟩,⟨(R u120 Z2666 120),Z7664,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 Z576 16),Z4007,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1429 60),Z5454,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2170,Z7131,Z2170,Z2170⟩,⟨(R u113 Z2927 113),(R Z7795 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3318,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1000 20),Z4507,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨(R u45 Z2306 45),Z7496,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z296,Z3591,Z296,Z296⟩,⟨Z1191,Z4738,Z1191,Z1191⟩,⟨Z1858,Z6819,Z1858,Z1858⟩,⟨(R u113 Z2515 113),(R Z7566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z3758,Z483,Z483⟩,⟨Z1355,(R Z4881 u103 103),Z1355,Z1355⟩,⟨Z2039,Z6971,Z2039,Z2039⟩,⟨(R u120 Z2764 120),(R Z7696 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z611,Z4032,Z611,Z611⟩,⟨(R u29 Z1473 29),Z5527,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2197,Z7158,Z2197,Z2197⟩,⟨(R Z2993 u124 124),(R Z7831 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3372,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1076 93),Z4531,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z5823 u103 103),Z1763,Z1763⟩,⟨(R u45 Z2337 45),Z7512,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3639,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u20 Z1213 20),Z4806,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z1886 45),Z6839,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2551 113),Z7599,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z509,Z3824,Z509,Z509⟩,⟨Z1385,Z4997,Z1385,Z1385⟩,⟨(R u120 Z2073 120),Z7039,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7722 u64 64),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4100,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1505 29),(R Z5590 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2229,(R Z7237 u64 64),Z2229,Z2229⟩,(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u60 Z3062 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 (R u15 Z786 15) 16),Z4314,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5601,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2238,Z7284,Z2238,Z2238⟩⟩,⟨⟨Z172,Z3385,Z172,Z172⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨Z1788,Z6115,Z1788,Z1788⟩,⟨(R u109 Z2360 109),Z7517,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3647,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u120 Z1231 120),Z4816,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1924,(R Z6847 u64 64),Z1924,Z1924⟩,⟨(R u113 Z2556 113),Z7612,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3859,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,Z5006,Z1392,Z1392⟩,⟨Z2083,Z7083,Z2083,Z2083⟩,⟨(R u120 Z2868 120),(R Z7731 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z4378,Z926,Z926⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5656,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2255,Z7336,Z2255,Z2255⟩⟩,⟨⟨(R Z218 u13 13),Z3506,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1132,Z4599,Z1132,Z1132⟩,⟨Z1824,Z6742,Z1824,Z1824⟩,⟨Z2435,Z7536,Z2435,Z2435⟩⟩,⟨⟨Z386,Z3689,Z386,Z386⟩,⟨(R u93 Z1292 93),Z4838,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z6871,Z1957,Z1957⟩,⟨(R u113 Z2605 113),Z7640,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3975,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u20 Z1415 20),Z5049,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2151,Z7102,Z2151,Z2151⟩,⟨(R u120 Z2884 120),Z7769,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R u120 Z3292 120) 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,Z4450,Z988,Z988⟩,⟨(R Z1658 u80 80),Z5719,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2286,Z7381,Z2286,Z2286⟩⟩,⟨⟨(R u78 Z281 78),Z3564,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1167,Z4656,Z1167,Z1167⟩,⟨Z1843,Z6803,Z1843,Z1843⟩,⟨(R u49 Z2498 49),Z7552,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3725,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R Z4860 u103 103),Z1337,Z1337⟩,⟨Z1996,Z6950,Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z7675,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z584 16),Z4012,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1442,Z5459,Z1442,Z1442⟩,⟨Z2178,Z7139,Z2178,Z2178⟩,⟨Z2946,(R Z7807 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1005 20),Z4518,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1736,(R Z5763 u103 103),Z1736,Z1736⟩,⟨(R u109 Z2315 109),Z7501,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z310,Z3613,Z310,Z310⟩,⟨Z1197,(R Z4743 u103 103),Z1197,Z1197⟩,⟨Z1864,Z6826,Z1864,Z1864⟩,⟨(R u113 Z2521 113),Z7572,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z491 78),Z3763,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1360,Z4892,Z1360,Z1360⟩,⟨Z2052,Z7002,Z2052,Z2052⟩,⟨(R u120 Z2774 120),Z7702,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4071,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),Z5536,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2209,(R Z7171 u64 64),Z2209,Z2209⟩,⟨(R Z2998 u124 124),(R Z7842 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3072 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,Z4327,Z830,Z830⟩,⟨(R u93 Z1533 93),Z5608,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2242,Z7310,Z2242,Z2242⟩⟩,⟨⟨Z180,Z3427,Z180,Z180⟩,⟨Z1108,Z4555,Z1108,Z1108⟩,⟨Z1800,Z6255,Z1800,Z1800⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7521 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3654,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1241,Z4820,Z1241,Z1241⟩,⟨Z1936,Z6853,Z1936,Z1936⟩,⟨Z2575,Z7618,Z2575,Z2575⟩⟩,⟨⟨Z541,Z3866,Z541,Z541⟩,⟨Z1396,(R Z5013 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z7087,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2872 120),Z7738,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3208 u125 125),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z4402,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1606,Z5675,Z1606,Z1606⟩,⟨(R u60 Z2261 60),Z7346,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3527,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z4615,Z1140,Z1140⟩,⟨Z1828,Z6753,Z1828,Z1828⟩,⟨Z2466,Z7540,Z2466,Z2466⟩⟩,⟨⟨Z395,Z3696,Z395,Z395⟩,⟨Z1310,Z4842,Z1310,Z1310⟩,⟨Z1968,(R Z6877 u64 64),Z1968,Z1968⟩,⟨(R u113 Z2615 113),Z7646,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z568,Z3994,Z568,Z568⟩,⟨(R u60 Z1420 60),Z5432,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2157,Z7107,Z2157,Z2157⟩,⟨(R u120 Z2888 120),Z7776,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨Z88,(R u127 (R u120 Z3299 120) 127),Z88,Z88⟩,⟨(R u20 Z993 20),Z4463,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5726 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2293 u124 124),Z7489,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z286,Z3572,Z286,Z286⟩,⟨Z1177,Z4676,Z1177,Z1177⟩,⟨Z1849,Z6810,Z1849,Z1849⟩,⟨(R u113 Z2508 113),(R Z7556 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,⟨Z1346,Z4866,Z1346,Z1346⟩,⟨Z2003,Z6954,Z2003,Z2003⟩,⟨Z2734,(R Z7687 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z595,(R Z4019 u103 103),Z595,Z595⟩,⟨(R (R Z1461 u84 84) u124 124),Z5479,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2183,Z7146,Z2183,Z2183⟩,⟨(R u60 Z2962 60),(R Z7814 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3341,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1009 20),(R Z4523 u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1753,(R Z5791 u103 103),Z1753,Z1753⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7505,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨(R u15 Z320 15),Z3617,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1202 20),Z4749,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1868,Z6831,Z1868,Z1868⟩,⟨(R u49 Z2527 49),Z7583,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z497 78),Z3774,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1370,Z4968,Z1370,Z1370⟩,⟨(R Z2056 u56 56),(R Z7015 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2787,(R Z7711 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4079,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1490 93),Z5554,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2214,Z7205,Z2214,Z2214⟩,(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3115 29) 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4338 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5620,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2246,Z7314,Z2246,Z2246⟩⟩,⟨⟨Z189,Z3463,Z189,Z189⟩,⟨Z1117,Z4570,Z1117,Z1117⟩,⟨Z1815,Z6535,Z1815,Z1815⟩,⟨(R u45 Z2384 45),Z7525,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z369,Z3674,Z369,Z369⟩,⟨(R Z1248 u84 84),Z4827,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1945,Z6858,Z1945,Z1945⟩,⟨(R u49 Z2579 49),(R Z7626 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z548,Z3875,Z548,Z548⟩,⟨Z1407,Z5022,Z1407,Z1407⟩,⟨(R u109 Z2122 109),Z7091,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2876 120),Z7745,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3244 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z941 20),Z4426,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1639,Z5708,Z1639,Z1639⟩,⟨Z2270,Z7356,Z2270,Z2270⟩⟩,⟨⟨Z257,Z3533,Z257,Z257⟩,⟨Z1145,(R Z4631 u103 103),Z1145,Z1145⟩,⟨Z1832,Z6775,Z1832,Z1832⟩,⟨Z2482,Z7544,Z2482,Z2482⟩⟩,⟨⟨(R Z403 u80 80),Z3710,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1328,Z4849,Z1328,Z1328⟩,⟨Z1973,Z6893,Z1973,Z1973⟩,⟨(R u60 (R u20 Z2637 20) 60),Z7653,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4000,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1426 60),Z5441,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2162,Z7125,Z2162,Z2162⟩,⟨Z2893,(R Z7786 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3306,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z997 20),Z4487,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2299 45),Z7493,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u78 Z290 78),Z3578,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1182,Z4704,Z1182,Z1182⟩,⟨Z1853,Z6815,Z1853,Z1853⟩,⟨(R u113 Z2512 113),Z7562,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z479,Z3739,Z479,Z479⟩,⟨Z1352,(R Z4876 u103 103),Z1352,Z1352⟩,⟨Z2034,(R Z6958 u64 64),Z2034,Z2034⟩,⟨(R Z2757 u56 56),Z7691,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z605,Z4029,Z605,Z605⟩,⟨(R (R Z1465 u84 84) u124 124),Z5501,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2187,Z7152,Z2187,Z2187⟩,⟨Z2989,(R Z7822 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z139,Z3355,Z139,Z139⟩,⟨Z1042,Z4528,Z1042,Z1042⟩,⟨Z1760,Z5802,Z1760,Z1760⟩,⟨(R u45 Z2332 45),Z7509,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z347 u79 79),Z3633,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u20 Z1207 20),Z4803,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u45 Z1873 45),Z6835,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2532 49),Z7590,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z502 78),Z3818,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1382,Z4985,Z1382,Z1382⟩,⟨(R u120 Z2070 120),(R Z7026 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z7717 u64 64),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4092 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1501 29),Z5572,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2223,Z7209,Z2223,Z2223⟩,(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3181 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z897 20),Z4352,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5645,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u60 Z2250 60),Z7318,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R Z193 u84 84),Z3500,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1122,(R Z4590 u103 103),Z1122,Z1122⟩,⟨Z1820,(R Z6730 u64 64),Z1820,Z1820⟩,⟨(R u45 (R u15 Z2397 15) 45),Z7532,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩⟩,⟨⟨Z380,Z3680,Z380,Z380⟩,⟨(R u29 Z1261 29),Z4831,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1949,Z6866,Z1949,Z1949⟩,⟨(R u49 Z2591 49),Z7634,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z560 u79 79),Z3879,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1411,(R Z5031 u103 103),Z1411,Z1411⟩,⟨Z2138,Z7096,Z2138,Z2138⟩,⟨(R u120 Z2880 120),Z7751,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R Z3259 u125 125) 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z983 u84 84),(R Z4438 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1654,Z5712,Z1654,Z1654⟩,⟨Z2277,Z7370,Z2277,Z2277⟩⟩,⟨⟨(R Z273 u14 14),Z3540,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1149,(R Z4644 u103 103),Z1149,Z1149⟩,⟨Z1836,Z6798,Z1836,Z1836⟩,⟨(R Z2486 u80 80),Z7548,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z408 1),Z3718,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1332,Z4853,Z1332,Z1332⟩,⟨Z1978,Z6946,Z1978,Z1978⟩,⟨(R (R Z2678 u84 84) u124 124),Z7667,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4008,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5455,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2173,Z7134,Z2173,Z2173⟩,⟨(R u113 Z2928 113),Z7797,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3319,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1001 20),Z4514,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1729,Z5745,Z1729,Z1729⟩,⟨(R u45 Z2307 45),Z7497,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z300,Z3593,Z300,Z300⟩,⟨Z1192,Z4739,Z1192,Z1192⟩,⟨Z1859,Z6820,Z1859,Z1859⟩,⟨(R u113 Z2516 113),Z7567,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3759,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1356,Z4883,Z1356,Z1356⟩,⟨Z2041,Z6979,Z2041,Z2041⟩,⟨Z2769,Z7697,Z2769,Z2769⟩⟩,⟨⟨(R Z612 u80 80),Z4042,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),Z5532,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2198,(R Z7162 u64 64),Z2198,Z2198⟩,⟨(R Z2994 u124 124),(R Z7832 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z159,Z3373,Z159,Z159⟩,⟨(R u93 Z1077 93),Z4532,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,(R Z5830 u103 103),Z1765,Z1765⟩,⟨(R u109 Z2356 109),Z7513,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3641,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1215,Z4807,Z1215,Z1215⟩,⟨(R u109 Z1905 109),Z6840,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),(R Z7604 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3825,Z512,Z512⟩,⟨Z1388,Z5002,Z1388,Z1388⟩,⟨Z2074,Z7041,Z2074,Z2074⟩,⟨(R u120 Z2820 120),Z7724,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4102,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1507 29),Z5593,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2232,Z7241,Z2232,Z2232⟩,(R u60 Z3055 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34041 ok34041)
