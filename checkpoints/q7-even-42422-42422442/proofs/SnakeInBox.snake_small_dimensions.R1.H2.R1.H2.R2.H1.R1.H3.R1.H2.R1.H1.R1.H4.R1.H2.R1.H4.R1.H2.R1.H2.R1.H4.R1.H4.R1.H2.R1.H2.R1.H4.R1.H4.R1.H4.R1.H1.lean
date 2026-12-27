import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s32932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 7181033515) (lf 9298023790048298139676) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 85221546557452) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 1071965570347876374) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 774711505823563816) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 95668786282536) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513262256791027728) (lf 882796796832153638) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13798700558169410289718) (lf 9002902928456405270596) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 936845489248256140) (lf 1135007169977540662) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424633159703) (lf 7527091332868290822190) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 108856348934152) (lf 1810643) (lf 1810643)) (lf 3514795)) (node (node (lf 99517413531813) (lf 7379472327789397770256) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091037) (lf 8265060184905422045248) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 8707800028486463782924) (lf 7852630117) (lf 7852630117)) (lf 3506487))) (node (node (node (lf 1597575) (lf 711647908310794256) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 6346436652957855711262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12175328511995280900106) (lf 738675560569667598) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 201218077835366) (lf 936838887815708708) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 112711552835717) (lf 783720896249823267) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524526737) (lf 7822338313941447966760) (lf 97318524526737) (lf 97318524526737)) (node (lf 8929188018558074372242) (lf 1071953478740197424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440393785) (lf 9076861042636729712710) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269787) (lf 13691543628) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 9150503890549486485550) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241755165) (lf 792724797103849480) (lf 6241755165) (lf 6241755165)) (lf 3457297)) (node (node (lf 88859811084653856798556166) (lf 7379517363785671557136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564847) (lf 138551887888456) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 7674584203072756809742) (lf 1892455) (lf 1892455)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 9664225296) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 8264952079822667284510) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 10402332692) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 936839987327336486) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 878301994572759086) (lf 9731956875) (lf 9731956875)) (node (lf 12282405043) (lf 9297942734051098345516) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1098986071620747332) (lf 65426780905495) (lf 65426780905495)) (lf 2072701)) (node (node (lf 34636696838159) (lf 15033720928) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558540946620442) (lf 8265006135112823734324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843421) (lf 1062957271447273480) (lf 1843421) (lf 1843421)) (lf 3440927)) (node (node (lf 22542605918217) (lf 138548129792016) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 123159664394326) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 792723697592205332) (lf 16040911047) (lf 16040911047)) (lf 3211601))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510375) (lf 9150593953745941037086) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027382927) (lf 129752774836246) (lf 14027382927) (lf 14027382927)) (node (lf 139104664461525) (lf 7674728336952530599984) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175837705) (lf 1008913530995081268) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573477) (lf 8265060173910305767468) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761481) (lf 1108013062084804712) (lf 1761481) (lf 1761481)) (lf 16510730430)) (node (node (lf 1843393) (lf 6420169578360718196752) (lf 1843393) (lf 1843393)) (node (lf 8389140541) (lf 9298276004821570879540) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 1099008059235991560) (lf 1876131) (lf 1876131)) (lf 3424553)) (node (node (lf 57727649128457) (lf 9150359765465805717532) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 85221680726024) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 792724797103849494) (lf 136904835670185) (lf 136904835670185)) (lf 3473761)))) (node (node (node (node (lf 286727) (lf 3211639) (lf 286727) (lf 286727)) (node (lf 8633859947400709554314) (lf 7896125283639350624284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 792718755963994124) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 1071971067906097174) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 24740957921293) (lf 810740302842593320) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189333009) (lf 8264952085320225423400) (lf 26941189333009) (lf 26941189333009)) (node (lf 14027399313) (lf 1062940781927301158) (lf 14027399313) (lf 14027399313)) (node (lf 16712130791) (lf 9002947964452679057476) (lf 16712130791) (lf 16712130791))) (node (node (lf 115460667555987) (lf 1008911876090232867) (lf 115460667555987) (lf 115460667555987)) (node (lf 93696104703966975552176150) (lf 9297978763947629002798) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728667) (lf 91262015422472) (lf 1728667) (lf 1728667)) (lf 3260681)) (node (node (lf 125906229469349) (lf 6715398548333900709904) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 8265105220901695832128) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 747675606019391502) (lf 7852564517) (lf 7852564517)) (lf 3309881))) (node (node (node (lf 1335443) (lf 819734300642795536) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 92369580261406) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 882790748645785614) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 7674737337554715590692) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046280383705464964) (lf 810742501865848876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766697) (lf 117659019165736) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544200348022960848916) (lf 108862053597240) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121131113) (lf 9003074071839315427408) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302683) (lf 1135019264605519939) (lf 1302683) (lf 1302683)) (node (lf 66524816023605) (lf 8265105211006091182126) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 1062940778772611080) (lf 16980386013) (lf 16980386013)) (lf 3293461)) (node (node (lf 127005338443943) (lf 7379562399781945344016) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806208975238779568176) (lf 9150539935839179931724) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 7674593210272011567118) (lf 7047274535) (lf 7047274535)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 756694358065217564) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 100066161770526) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 127553751547924) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528305913909) (lf 8560226090190170095654) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745239183) (lf 918829986596020270) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 9297969755648862617644) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248573974) (lf 1062958374113345606) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139104664527037)) (node (node (lf 12819095695) (lf 1117015860944044099) (lf 12819095695) (lf 12819095695)) (node (lf 1548443) (lf 7896107282434980642868) (lf 1548443) (lf 1548443)) (node (lf 876645) (lf 1044943972181000200) (lf 876645) (lf 876645)) (lf 3178789)) (node (node (lf 57727649128487) (lf 86871887822876) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 138552827412566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 96760781733908) (lf 15503777959) (lf 15503777959)) (lf 3539285))) (node (node (node (lf 108862792384647) (lf 774708756708950046) (lf 108862792384647) (lf 108862792384647)) (node (lf 131403519221903) (lf 6420241649148895789096) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040681615) (lf 90170355810340) (lf 16040681615) (lf 16040681615)) (node (lf 9298276040563618513076) (lf 936856480001851448) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035389090457605750796) (lf 1116991671687995444) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134153036538034) (lf 116559775957036) (lf 134153036538034) (lf 134153036538034)) (node (lf 1745097) (lf 1099009161364930670) (lf 1745097) (lf 1745097)) (lf 8120967233)) (node (node (lf 352291) (lf 6420178585559972954128) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 9298059833138968330294) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 792710503452540940) (lf 1892515) (lf 1892515)) (lf 3359023)) (node (node (lf 97318121824421) (lf 7895990175650529263644) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504384708614) (lf 91269867290632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150634525732254580904) (lf 882802288551657494) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 116558702215196) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399367) (lf 936833944040112140) (lf 14027399367) (lf 14027399367)) (node (lf 139104127393965) (lf 747687701855387684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 80999653353768227677749252) (lf 900812289283219496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 8264961092519480180776) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 96760781733915) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 9076861041537218084932) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931262867980292) (lf 13087801408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107989974220161190) (lf 105564793733166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 127550328324104) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 6641602578041397330052) (lf 95667175669776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575607) (lf 9150593972437638709312) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 891790796242731022) (lf 15638241477) (lf 15638241477)) (lf 3506491))) (node (node (node (lf 872488965) (lf 864770297789153296) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 8264916051025648255006) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 1062934733740933134) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 9002947946860493013028) (lf 1958063) (lf 1958063))) (node (node (lf 1171471) (lf 918841537910636588) (lf 1171471) (lf 1171471)) (node (lf 864788446912544936) (lf 138549740404776) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134704470319301) (lf 130852286480440) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554793) (lf 9076870070726705397868) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537050976269) (lf 14228676692) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511308769138242404392) (lf 123156980039726) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353229) (lf 108856349229064) (lf 16980353229) (lf 16980353229)) (lf 3375389)) (node (node (lf 6715398561535624495238) (lf 7896107262643771342864) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 136353133035596) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 9076590795872761413646) (lf 7986798663) (lf 7986798663)) (lf 3227975))) (node (node (node (lf 1543577607) (lf 810737553593761820) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 105563719991326) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 135250333057044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104933028083) (lf 9076861025044543668262) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6420178585566483398790) (lf 11678277678) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579237) (lf 8265006130714777223212) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 1044949473161969744) (lf 135804116164807) (lf 135804116164807)) (lf 139104597278908)) (node (node (lf 1581215) (lf 1135030264486920288) (lf 1581215) (lf 1581215)) (node (lf 1466539) (lf 116560312827956) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 1044949469739221000) (lf 843843) (lf 843843)) (lf 3309861)) (node (node (lf 31339370061861) (lf 8264898035527627112476) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713432342661) (lf 138555109113976) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282128667113555558440) (lf 936857579513495572) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539287))) (node (node (node (lf 9740061023700435124228) (lf 918821190502998046) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 7527046293573482151976) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855844003982) (lf 1044925283906158628) (lf 130855844003982) (lf 130855844003982)) (node (lf 9298276040562678857908) (lf 1044943972181000248) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114908697059469) (lf 878307492667850806) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 136350985551916) (lf 1499191) (lf 1499191)) (node (lf 2040009) (lf 1062926485121237000) (lf 2040009) (lf 2040009)) (lf 3219847)) (node (node (lf 1400995) (lf 6346436645261274316816) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 123157516910646) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 6494001588452941152268) (lf 1990851) (lf 1990851)) (lf 3178801)) (node (node (lf 96768366002340) (lf 9297942725255005323292) (lf 96768366002340) (lf 96768366002340)) (node (lf 14430036103) (lf 108862053597192) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 108856349229078) (lf 7315742795) (lf 7315742795)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 90671650296583557193433100) (lf 9150593952646429409308) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 1098963530625744908) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930401964) (lf 792723698129174564) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112709673787525) (lf 1008898686447255592) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908654132681310224) (lf 105564391079976) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916691) (lf 891809493645049904) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 9076734941847163109446) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836371475) (lf 13423370312) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220161190) (lf 7822338317239982850094) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820749) (lf 936838887815544840) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 7084360451406527102992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 112163608428616) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 1098956382188781582) (lf 15906676901) (lf 15906676901)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 918813493921341456) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 8264925058224903012382) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 90170355646484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577896691) (lf 792724797640802342) (lf 16577896691) (lf 16577896691))) (node (node (lf 81604190059559036492267526) (lf 11543273516) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 864788446778294416) (lf 7822203208151649861676) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1098999269653364932) (lf 936856485035114564) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905708437736)) (node (node (lf 10478164998020038606860) (lf 1008923977362178134) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516147) (lf 138550143057966) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 134148203675656) (lf 6510338079) (lf 6510338079)) (lf 3490077)) (node (node (lf 8486322024707295297670) (lf 116557896908816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 9298167936022699835476) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 8707800029585975410702) (lf 16577798375) (lf 16577798375)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 918841536836894748) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 8265096195010743402526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 107762541953046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104933028069) (lf 1062946276330897456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361898509) (lf 864790095440904244) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864341) (lf 7822320301741961707564) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761493) (lf 1107999867945271376) (lf 1761493) (lf 1761493)) (lf 2015470)) (node (node (lf 1581213) (lf 16912769148) (lf 1581213) (lf 1581213)) (node (lf 1548349) (lf 9150593965840568942644) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1062977062656868360) (lf 1892581) (lf 1892581)) (lf 3227943)) (node (node (lf 57728185999397) (lf 7527046286976412385308) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 107762542403652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835915945) (lf 1098992666072973332) (lf 136904835915945) (lf 136904835915945)) (lf 3539291))) (node (node (node (lf 9740205152083120300038) (lf 10940039198) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8781505959783715651726) (lf 6715398561528040243240) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 1107975678689460260) (lf 44535388905489) (lf 44535388905489)) (node (lf 13798705064518622167094) (lf 1108015258624950328) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 11879456909) (lf 1008913531129298998) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 792711602964119560) (lf 778323) (lf 778323)) (lf 3318163)) (node (node (lf 88253503491431971867082756) (lf 92368640737296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 138550679928886) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 8707655913298387664908) (lf 7315726437) (lf 7315726437)) (lf 3391797)) (node (node (lf 127555161366694) (lf 8264961085922410414108) (lf 127555161366694) (lf 127555161366694)) (node (lf 57729259987013) (lf 130852286480392) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 1044942872669356054) (lf 16040943819) (lf 16040943819)) (lf 3244399))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 11745468587) (lf 7527172387765978988572) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 85221546573836) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788191944442740780) (lf 1107994367903711254) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1155085) (lf 783718705078321192) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 7379508369780556333096) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432137) (lf 891803996086911014) (lf 14027432137) (lf 14027432137)) (node (lf 16712130803) (lf 9076689904751377694788) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 900825483422752832) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 7822239238048180518958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 114354578161672) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 95119098552453) (lf 7527046280379342618640) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 9076861010750892507148) (lf 7315693637) (lf 7315693637)) (lf 3178809))) (node (node (node (lf 1204363) (lf 756694357259911184) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 6420223629252828135454) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 747682759824424974) (lf 1679563) (lf 1679563)) (node (lf 1648378493627318318) (lf 1044925280483213348) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 112711552966797) (lf 783720904101576748) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783081) (lf 112161460944936) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 1098975076504469552) (lf 1744981) (lf 1744981)) (node (lf 8121147497) (lf 8707908152260916215888) (lf 8121147497) (lf 8121147497))) (node (node (lf 237595) (lf 13690830915) (lf 237595) (lf 237595)) (node (lf 66524816023607) (lf 7896161322331974303790) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 91263223513096) (lf 8389369885) (lf 8389369885)) (lf 3178773)) (node (node (lf 88859811120682653817520134) (lf 7527091316375616405520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564831) (lf 9298276015816687157320) (lf 1564831) (lf 1564831)) (node (lf 7449944167) (lf 8560027918612425900046) (lf 7449944167) (lf 7449944167)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 98966650126366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 107762541953044) (lf 121510062301381) (lf 121510062301381)) (node (lf 1108019665060905138) (lf 1044926379994841126) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 96216999387271) (lf 864786790463569966) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 1107993270875504708) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8389566573)) (node (node (lf 10551816850382935736334) (lf 15033172035) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 105565196386356) (lf 1564861) (lf 1564861)) (node (lf 15101305041) (lf 1098986069003108360) (lf 15101305041) (lf 15101305041)) (lf 3473695)) (node (node (lf 57727112241189) (lf 6420178592157042720796) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 9150593984532266614870) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 90163711868948) (lf 16040911015) (lf 16040911015)) (lf 3244369))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155303) (lf 9298167906335885885470) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730767) (lf 130852286480406) (lf 16040730767) (lf 16040730767)) (node (lf 139104664461493) (lf 8707800048277673082928) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361882121) (lf 12080930868) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460773) (lf 112161729380396) (lf 134702859460773) (lf 134702859460773)) (node (lf 2040023) (lf 1071986464089030764) (lf 2040023) (lf 2040023)) (lf 8389599329)) (node (node (lf 1008911880251736208) (lf 7379400270195359711248) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4094074925) (lf 8265006136212335362102) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1108015258624950280) (lf 1925351) (lf 1925351)) (lf 3375405)) (node (node (lf 57728185999369) (lf 6715398554930970476572) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664485213765386246) (lf 10402037768) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1117020816129425608) (lf 891803990382395414) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490145)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 112160655638556) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 85221546852364) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 1098992666072973334) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42333143965709) (lf 864783498371137576) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416622097) (lf 98967321215016) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206673) (lf 1071947981182058534) (lf 15101206673) (lf 15101206673)) (node (lf 16712130775) (lf 9076734940747651481668) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465171) (lf 1008911876090257472) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 7527136368864564609070) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1663131) (lf 107756703105032) (lf 1663131) (lf 1663131)) (lf 3293449)) (node (node (lf 99517413499013) (lf 7379481334988652527632) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 792711602964185102) (lf 6778560549) (lf 6778560549)) (lf 3359035))) (node (node (node (lf 1597587) (lf 819734301515366416) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 6420241643651337650206) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 891797947900542990) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 8560226089090658467876) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980976582794) (lf 864785697394393132) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390276241) (lf 123156577386536) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262509879316) (lf 114359611818040) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131065) (lf 9076861048134287851600) (lf 8121131065) (lf 8121131065))) (node (node (lf 1269907) (lf 1008922871206674499) (lf 1269907) (lf 1269907)) (node (lf 66524279119913) (lf 117659421818926) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101304989) (lf 96760781733896) (lf 15101304989) (lf 15101304989)) (lf 3162391)) (node (node (lf 100616656707719) (lf 105562780467216) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575601) (lf 117661435084876) (lf 12953575601) (lf 12953575601)) (node (lf 7986864231) (lf 8560036925811680657422) (lf 7986864231) (lf 7986864231)) (lf 3342661))) (node (node (node (lf 107763146522757) (lf 774708756574732316) (lf 107763146522757) (lf 107763146522757)) (node (lf 26941189316623) (lf 9150404802561591132190) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 129752774836244) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329169461) (lf 8707800042780114944038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671480971) (lf 1008901980485435427) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 7527091331768779194412) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038389123694614) (lf 1071965573368102982) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104127525053)) (node (node (lf 104464276209806) (lf 1117015865977405536) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564851) (lf 109963242962996) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 1062958370958917640) (lf 942181) (lf 942181)) (lf 3195173)) (node (node (lf 31338833174537) (lf 6346436651858344083484) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 136354475212896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 1062946276330831892) (lf 1908841) (lf 1908841)) (lf 3359063))) (node (node (node (lf 22541129293831) (lf 783713199668355102) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384971431) (lf 6641602578033813061672) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 882795697320525860) (lf 16040648847) (lf 16040648847)) (node (lf 9298276040563618382004) (lf 1044942872669356088) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10035389090457605750792) (lf 1135006070465912884) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134152566751396) (lf 117659287601196) (lf 134152566751396) (lf 134152566751396)) (node (lf 2040021) (lf 1108016360619688046) (lf 2040021) (lf 2040021)) (lf 211114555015232)) (node (node (lf 417827) (lf 7379409277394614468624) (lf 417827) (lf 417827)) (node (lf 8389107757) (lf 112162400469046) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 6125057699778824273932) (lf 1990891) (lf 1990891)) (lf 3408175)) (node (node (lf 128104447402149) (lf 8264925057125391384604) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430052551) (lf 96767425511432) (lf 14430052551) (lf 14430052551)) (node (lf 1117020816129196200) (lf 891809487940616214) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 9298113862040845713436) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 1044920335097200652) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598604) (lf 7674593222366639472676) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 81000834017446539126980612) (lf 918826693899681832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 100066832859176) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933395) (lf 96767425577008) (lf 5704933395) (lf 5704933395)) (node (lf 16577880247) (lf 8560226107782356140102) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981059645083369476) (lf 918844280247222307) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135252682399922) (lf 9298023799943902789678) (lf 135252682399922) (lf 135252682399922)) (node (lf 6510321741) (lf 747687700647411720) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 8412526040113757855906) (lf 9150368766067990708240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 9298167925027583557696) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 936826793187524622) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 900799095143424016) (lf 1409359877) (lf 1409359877)) (node (lf 130304812916909) (lf 94568603549726) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 1071941932995690510) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 9076734923155465437220) (lf 1990771) (lf 1990771))) (node (node (lf 25840603766799) (lf 1008900885470511148) (lf 25840603766799) (lf 25840603766799)) (node (lf 797232803100295312) (lf 6641611587432091074604) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804037) (lf 134150821412920) (lf 14832804037) (lf 14832804037)) (node (lf 16712130805) (lf 9076897092324469669996) (lf 16712130805) (lf 16712130805))) (node (node (lf 51129237020685) (lf 1117009263874179139) (lf 51129237020685) (lf 51129237020685)) (node (lf 11511308769138242388008) (lf 9150593962542034059310) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14832738461) (lf 114354578456584) (lf 14832738461) (lf 14832738461)) (lf 3391773)) (node (node (lf 8486322024707362447522) (lf 109960827043856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 138552156323916) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 936826793187803150) (lf 7986798631) (lf 7986798631)) (lf 3260743))) (node (node (node (lf 2617319431) (lf 819744752848519196) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 109961766567966) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 90170355646486) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905641320629) (lf 891809487940681776) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 11677491246) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 105564659515436) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254360342726) (lf 1062963871671484496) (lf 135254360342726) (lf 135254360342726)) (lf 139104060407996)) (node (node (lf 1843359) (lf 16644333688) (lf 1843359) (lf 1843359)) (node (lf 1466523) (lf 8265105214304626065460) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 1062963868517138440) (lf 843811) (lf 843811)) (lf 3326245)) (node (node (lf 26940786647049) (lf 92369446043676) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 10402881544) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751456828358694338600) (lf 1044943972181000212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 1008895937332641822) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7010555477762724118670) (lf 8264916056523206393896) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855441318030) (lf 1062939682415673380) (lf 130855441318030) (lf 130855441318030)) (node (lf 2023543) (lf 1044949469739221048) (lf 2023543) (lf 2023543))) (node (node (lf 11879456911) (lf 900827140072210486) (lf 11879456911) (lf 11879456911)) (node (lf 31339772796967) (lf 138550008840236) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867253227720) (lf 1098955282677071880) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3227907)) (node (node (lf 1466531) (lf 6420223621556246741008) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 9150593966940080570422) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 747674507715854348) (lf 1990819) (lf 1990819)) (lf 3211569)) (node (node (lf 1044931881915957412) (lf 8264952078723155656732) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8486466154191170060422) (lf 114359611817992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 114354578456598) (lf 16040960235) (lf 16040960235)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 9298167905236374257692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 1107970729880502284) (lf 15638012101) (lf 15638012101)) (node (lf 9298226494919463764140) (lf 7674638258362913259556) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95118293082253) (lf 1008913530189774888) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132547092496) (lf 7527172394363048755240) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16309215443) (lf 936845489918836784) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 8707908146763358076998) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47832447049751) (lf 1117002666804314147) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 7896125293534955274286) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 1044925280483049480) (lf 8389369941) (lf 8389369941)) (lf 3375377)) (node (node (lf 1368103) (lf 7379508356586416799760) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 116561655005256) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 1107963581577740302) (lf 16443547845) (lf 16443547845)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 1008895936393117712) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 95668115193886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 91269867290644) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662547) (lf 8560081975002093977638) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961376916589078724614) (lf 13087637548) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 7895990184446622285868) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1044942876092203076) (lf 1761367) (lf 1761367)) (lf 1024123)) (node (node (lf 14832345229) (lf 14362001475) (lf 14832345229) (lf 14832345229)) (node (lf 516139) (lf 7379517383576880857140) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 891820483057057800) (lf 6376054815) (lf 6376054815)) (lf 3522845)) (node (node (lf 1384489) (lf 117657408552976) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 136353669906516) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 9002947934765865107470) (lf 15638257863) (lf 15638257863)) (lf 3440973))) (node (node (node (lf 4764852231) (lf 954870333855924252) (lf 4764852231) (lf 4764852231)) (node (lf 91277957880799342247591950) (lf 116558836432926) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898083468) (lf 108862053597206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028053) (lf 1071953475719856176) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 864790088998453300) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950551) (lf 1062977065811017832) (lf 16711950551) (lf 16711950551)) (lf 16510730430)) (node (node (lf 1843357) (lf 16912449603) (lf 1843357) (lf 1843357)) (node (lf 4362575925) (lf 9298167918430513791028) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1099005860212703240) (lf 1925349) (lf 1925349)) (lf 3260711)) (node (node (lf 57727112224777) (lf 7895981168451274506268) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 129752774959212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 1108015258624950292) (lf 136904835899593) (lf 136904835899593)) (lf 3318163))) (node (node (node (lf 9740205152083120300036) (lf 10603749406) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8781505959783715618958) (lf 7379481348182792060968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 792724804284579878) (lf 53331750395921) (lf 53331750395921)) (node (lf 13798705064518622036022) (lf 7674737355146901635140) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14026940557) (lf 12215148598) (lf 14026940557) (lf 14026940557)) (node (lf 65424767508519) (lf 9150395804158429397038) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007711) (lf 78069083783176) (lf 1007711) (lf 1007711)) (lf 3350935)) (node (node (lf 88255274414894044227608610) (lf 9150341744470226436112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091061) (lf 8265042170506912530496) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 936825693676175372) (lf 7852597349) (lf 7852597349)) (lf 3424565)) (node (node (lf 127555161366692) (lf 100066027552796) (lf 127555161366692) (lf 127555161366692)) (node (lf 40136939708425) (lf 134150821412872) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 936857579513495574) (lf 16040943787) (lf 16040943787)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 109961632350236) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 738675560435449868) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 1044949469739221014) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 15944059559947) (lf 878297596123529256) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189365777) (lf 7527082322370501181480) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206733) (lf 936839992360697894) (lf 15101206733) (lf 15101206733)) (node (lf 136905775538391) (lf 8560226106682844512324) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1543675923) (lf 918839882200670272) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 8264961095818015064110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 127550328307720) (lf 1810587) (lf 1810587)) (lf 3211529)) (node (node (lf 125905692598437) (lf 94567664025616) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 8265096213702441074752) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 936826793187508238) (lf 7315693605) (lf 7315693605)) (lf 3211577))) (node (node (node (lf 1335435) (lf 774708755769425936) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 7379454321087469649950) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 792718756098211854) (lf 15772262603) (lf 15772262603)) (node (lf 1648378493627318318) (lf 1062939679261130788) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 6346382602072256233604) (lf 783720897659125804) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318524493969) (lf 116559507521576) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327135043605) (lf 1107982275759226928) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147449) (lf 9003056057440805912656) (lf 8121147449) (lf 8121147449))) (node (node (lf 253979) (lf 13691805772) (lf 253979) (lf 253979)) (node (lf 66524279136297) (lf 8265096203806836424750) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305045) (lf 891803990382395400) (lf 15101305045) (lf 15101305045)) (lf 3195157)) (node (node (lf 100617059377319) (lf 100065222246416) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 8265096220299510841420) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 6494001589552452780046) (lf 7986815079) (lf 7986815079)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 1134986279256612880) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 9150395795362336374814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 108862053597204) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 1062940778772758566) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 900815593925050414) (lf 9731956871) (lf 9731956871)) (node (lf 16308936883) (lf 8264952087519248678956) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 936857584546742342) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 114852565098911132447113276)) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 7527172400960118521908) (lf 1548467) (lf 1548467)) (node (lf 1843409) (lf 1107993268392067080) (lf 1843409) (lf 1843409)) (lf 3490079)) (node (node (lf 31339370061863) (lf 7526983236581629083676) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926090784102505085681668) (lf 9298167937122211463254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 936838887815544852) (lf 16577781959) (lf 16577781959)) (lf 3391829))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 136350046027806) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040681671) (lf 747687708499165220) (lf 16040681671) (lf 16040681671)) (node (lf 139104664330421) (lf 9002947953457562779696) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44533509398541) (lf 12080144436) (lf 44533509398541) (lf 44533509398541)) (node (lf 103366241173668) (lf 9150503889449974857772) (lf 103366241173668) (lf 103366241173668)) (node (lf 15101239497) (lf 1099008061853302892) (lf 15101239497) (lf 15101239497)) (lf 8389599297)) (node (node (lf 303139) (lf 85771570872336) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 105565330604086) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 639588116658765836) (lf 1990887) (lf 1990887)) (lf 3391789)) (node (node (lf 89462576903014139050622984) (lf 7084333436405832597532) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12027736542807803314182) (lf 10402054152) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129425576) (lf 936839987327189014) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3309943) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 9150503880653881835548) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 882790748511567884) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590573) (lf 1108015258624950294) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217707533) (lf 900812289282998307) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605737) (lf 7379517376979811090472) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 1098969578946330662) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130743) (lf 8707908145663846449220) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509587) (lf 12886237248) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 7896071250339426730030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120960373571738) (lf 108856348950536) (lf 120960373571738) (lf 120960373571738)) (lf 3326217)) (node (node (lf 125906229502117) (lf 7527055287578597376016) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 9298122889031309770816) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 78069083848718) (lf 15906709733) (lf 15906709733)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 878301992559493136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 7379472335485979164702) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 936833944174329870) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958119) (lf 8707800041680603316260) (lf 1958119) (lf 1958119))) (node (node (lf 7527046286980775231620) (lf 918828887084204067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 9298167911833444024360) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 127553751547960) (lf 14295916741) (lf 14295916741)) (node (lf 66528306077753) (lf 9076897076931306881104) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269899) (lf 14228414548) (lf 1269899) (lf 1269899)) (node (lf 11511056563710617616424) (lf 9150548926545760272430) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14832804045) (lf 1044931877552914440) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 127004935774343) (lf 7527172381168909221904) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559217) (lf 123158993305676) (lf 12953559217) (lf 12953559217)) (node (lf 7449927751) (lf 792711603501269006) (lf 7449927751) (lf 7449927751)) (lf 3162439))) (node (node (node (lf 1105927) (lf 783712100156727324) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 7379562407478526738462) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 130852286480404) (lf 121509793800333) (lf 121509793800333)) (node (lf 112434676557187077582258228) (lf 9002947947960004640806) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10671480967) (lf 1008901984982138926) (lf 10671480967) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 8264961094718503436332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134471) (lf 1098987171132375110) (lf 14430134471) (lf 14430134471)) (lf 139104597410012)) (node (node (lf 1302685) (lf 1135030262339436640) (lf 1302685) (lf 1302685)) (node (lf 1564843) (lf 9150485879449511854132) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 1098987168514752520) (lf 827427) (lf 827427)) (lf 3227941)) (node (node (lf 57728185999399) (lf 7379454319987958022172) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 138553498501216) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139051561) (lf 114354578456596) (lf 57731139051561) (lf 57731139051561)) (lf 3408215))) (node (node (node (lf 40133315338247) (lf 878301993499017246) (lf 40133315338247) (lf 40133315338247)) (node (lf 105015105872015) (lf 7084324435803647606824) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855844004038) (lf 891802896575283236) (lf 130855844004038) (lf 130855844004038)) (node (lf 9150688575524852891828) (lf 1062957271447273528) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9731956877) (lf 864791194952532022) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675319574692) (lf 123156845821996) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843401) (lf 792710503452475400) (lf 1843401) (lf 1843401)) (lf 3162371)) (node (node (lf 1351843) (lf 7526983229984559317008) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 116560447045686) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 6493992581253686394892) (lf 1925315) (lf 1925315)) (lf 3457327)) (node (node (lf 128104984289447) (lf 95667980976156) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 10402332680) (lf 13490512007) (lf 13490512007)) (node (lf 1117020815994978472) (lf 936845484885409814) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 117658213859356) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 1062934733606715404) (lf 15638012103) (lf 15638012103)) (node (lf 1135037413930598572) (lf 8560036937906308562980) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112709673787531) (lf 918841537642201128) (lf 112709673787531) (lf 112709673787531)) (node (lf 91880723694654925561987088) (lf 9150404808059149271080) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430150867) (lf 96765278093360) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 8707800060372300988486) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645553156100) (lf 918844288233209928) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135252212596902) (lf 7896107279136445759534) (lf 135252212596902) (lf 135252212596902)) (node (lf 8389402717) (lf 792723697592205320) (lf 8389402717) (lf 8389402717)) (lf 3162383)) (node (node (lf 8412490009117514285188) (lf 9297942718657935556624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 136352327729216) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 1044913185855029262) (lf 16443613413) (lf 16443613413)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 900809545336029200) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 7379481342685233922078) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 1098963530759962638) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 8707908128071660404772) (lf 7986913395) (lf 7986913395))) (node (node (lf 25840603750411) (lf 1008913530458210348) (lf 25840603750411) (lf 25840603750411)) (node (lf 864788446912544912) (lf 7084333445201925619756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16443416773) (lf 135250333057080) (lf 16443416773) (lf 16443416773)) (lf 16712130793)) (node (node (lf 10478020865789331144716) (lf 1135023662652096579) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499755) (lf 9298167915131978907694) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 127550328602632) (lf 16980353181) (lf 16980353181)) (lf 3440925)) (node (node (lf 8486285992611741450374) (lf 112159850332176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 9298276018015710412876) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1044913185855307790) (lf 6912794663) (lf 6912794663)) (lf 3293511))) (node (node (node (lf 4764803079) (lf 864780749122306076) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 91269867290646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664576213) (lf 936845484885475376) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9346855575561) (lf 13087653934) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 9298023798844391161900) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255893) (lf 1071971070926241872) (lf 15101255893) (lf 15101255893)) (lf 1139544861982818492)) (node (node (lf 12953313425) (lf 16643981379) (lf 12953313425) (lf 12953313425)) (node (lf 1400987) (lf 117659824472116) (lf 1400987) (lf 1400987)) (node (lf 942187) (lf 1098992666072973320) (lf 942187) (lf 942187)) (lf 3162407)) (node (node (lf 57727649128485) (lf 6420241642551826022428) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 85221547401228) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757367775272) (lf 1044949469739221012) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 1008893184392585246) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 94569274638376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1071946881670430756) (lf 1712209) (lf 1712209)) (node (lf 66528440148023) (lf 1062963868517138488) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14026940559) (lf 918834384642531382) (lf 14026940559) (lf 14026940559)) (node (lf 31339772796951) (lf 7527082325669036064814) (lf 31339772796951) (lf 31339772796951)) (node (lf 761931) (lf 738668406630367240) (lf 761931) (lf 761931)) (lf 3260675)) (node (node (lf 1351717) (lf 7379454313390888255504) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 9298167919530025418806) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 792710503989641228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244337)) (node (node (lf 1044931881915957412) (lf 98966515908636) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1646665) (lf 127553751547912) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 891820483057057814) (lf 15906726091) (lf 15906726091)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3178881) (lf 1204359) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 136349911810076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638077641) (lf 85221680775182) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413527748780) (lf 8560081973902582349860) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112710479126669) (lf 11275624488) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524526761) (lf 109962437656616) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1044931880975925296) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 9003056051943247773766) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 1008918477656555596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 31339772813353) (lf 8265060175009817395246) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820701) (lf 1062939679260966920) (lf 6241820701) (lf 6241820701)) (lf 3408145)) (node (node (lf 30239724216359) (lf 7822230214356251344912) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564855) (lf 123158724870216) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 6125057700878335901710) (lf 16443547813) (lf 16443547813)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 1008885487811190800) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 9297942726354516951070) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 96767425511444) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 8707655927592038826022) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961448974183116652550) (lf 1116987273641484332) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 8264925065921484406828) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 1062957274601717828) (lf 65426781003799) (lf 65426781003799)) (lf 1007731)) (node (node (lf 990895282651873420) (lf 14362894422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1007679) (lf 8264961099116549947444) (lf 1007679) (lf 1007679)) (node (lf 1843297) (lf 936856480001851400) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 26940786663461) (lf 123154966773776) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 138552693194836) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 9076861011850404134926) (lf 15638257831) (lf 15638257831)) (lf 3457357))) (node (node (node (lf 2617434119) (lf 1008895937198424092) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 117658348077086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027415751) (lf 114359611818006) (lf 14027415751) (lf 14027415751)) (node (lf 139104933028021) (lf 1098975073886732336) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361898505) (lf 1008905283517022260) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 7822338316140471222316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843415) (lf 1071984265065775208) (lf 1843415) (lf 1843415)) (lf 2015422)) (node (node (lf 1581201) (lf 16913031292) (lf 1581201) (lf 1581201)) (node (lf 4362575917) (lf 136351522422836) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 1108013059601661960) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 31339370061833) (lf 8264916049926136627228) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 130852286586990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 891802890870751254) (lf 136904835899561) (lf 136904835899561)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 7895990182247599030312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 91263223513115) (lf 53331750363153) (lf 53331750363153)) (node (lf 113038991888536552793096246) (lf 8560181070686570725444) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 114910844559501) (lf 12214362166) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424767508503) (lf 7084369475098456277038) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007699) (lf 1044913185854963720) (lf 1007699) (lf 1007699)) (lf 3449251)) (node (node (lf 88255274378863047984037892) (lf 6420241635954756255760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 109964048269376) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 7674728317161321299980) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 135250333057032) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071986469458493610) (lf 1044943972181000214) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3309935))))) (node (node (node (node (node (lf 90119) (lf 3309941) (lf 90119) (lf 90119)) (node (lf 15772016811) (lf 7822338307344378200092) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 747682759690207244) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 1062963868517138454) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740957888523) (lf 810740295393411107) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416622121) (lf 7822230227550390878248) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432081) (lf 1044926383417786406) (lf 14027432081) (lf 14027432081)) (node (lf 136905775538359) (lf 8707800059272789360708) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5570224147) (lf 954868679756505152) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 100067235512366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 129749619998728) (lf 1728715) (lf 1728715)) (lf 3227913)) (node (node (lf 99517145063557) (lf 9150359758868735950864) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 116561118134336) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 738668406630432782) (lf 7852564549) (lf 7852564549)) (lf 3277113))) (node (node (node (lf 1597579) (lf 783715955024183312) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 8264898036627138740254) (lf 130304007577771) (lf 130304007577771)) (node (lf 1925323) (lf 85221681070094) (lf 1925323) (lf 1925323)) (node (lf 1958123) (lf 7674728330355460833316) (lf 1958123) (lf 1958123))) (node (node (lf 7526974222789667537028) (lf 878297596391964716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783057) (lf 8265105207707556298792) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308438262509879364) (lf 107762541953080) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528440295481) (lf 9076843033735778336848) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1286299) (lf 1117004865827602499) (lf 1286299) (lf 1286299)) (node (lf 35737953542185) (lf 116559910174766) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 1044926379994693640) (lf 15101305037) (lf 15101305037)) (lf 3277077)) (node (node (lf 96218610196615) (lf 9150404794865009737744) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362543153) (lf 116561923440716) (lf 4362543153) (lf 4362543153)) (node (lf 7047274567) (lf 747675607227482126) (lf 7047274567) (lf 7047274567)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 734173611149213724) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8264961087021922041886) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 114359611818004) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867061) (lf 1098969576328593446) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938927759) (lf 918829986595848227) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 98967589650476) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 1044943975603830854) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104664527069)) (node (node (lf 10551960982613777399822) (lf 1117015863829921888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 7822320306140008218676) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 936857579513495560) (lf 843877) (lf 843877)) (lf 3522847)) (node (node (lf 26940786663433) (lf 8264852999531353325596) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 136353804124246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 91263223513108) (lf 16577781927) (lf 16577781927)) (lf 3424597))) (node (node (node (lf 13356032135) (lf 756694358199435294) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221927) (lf 138549069316126) (lf 131403519221927) (lf 131403519221927)) (node (lf 13624729743) (lf 792723704772952100) (lf 13624729743) (lf 13624729743)) (node (lf 9298276040563618513108) (lf 9076861030542101807152) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44533509398537) (lf 13087703092) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098981675319574692) (lf 9298077842039919706156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843413) (lf 1108015261108060268) (lf 1843413) (lf 1843413)) (lf 8389402689)) (node (node (lf 319523) (lf 9150287701274697891856) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 7896107283534492270646) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 8559928838321111941132) (lf 1892547) (lf 1892547)) (lf 3457325)) (node (node (lf 89464347790445215167578120) (lf 7822203199355556839452) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 98531217821732469624815622) (lf 90170355646472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 96760781733910) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 8265096193911231774748) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 891797947766325260) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497500845) (lf 6494001601647080685604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217805837) (lf 900812295390167080) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055115281) (lf 7822239234749645635624) (lf 26941055115281) (lf 26941055115281)) (node (lf 1008921229187940496) (lf 1107976778201088038) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775308983) (lf 9076843027138708570180) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465887019174) (lf 8265006131814288850990) (lf 104465887019174) (lf 104465887019174)) (node (lf 1810525) (lf 114354578178056) (lf 1810525) (lf 1810525)) (lf 3178765)) (node (node (lf 125905692565637) (lf 7822203192758487072784) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228243487) (lf 123158187999296) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 882783596853772302) (lf 16443580645) (lf 16443580645)) (lf 3473723))) (node (node (node (lf 1089541) (lf 864780748316999696) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 7527046288075924013086) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 1044920335231418382) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 8781587017975575740452) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980976582788) (lf 918828892922937388) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7084346957107568115856) (lf 136350717116456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16443416787) (lf 129752774836280) (lf 16443416787) (lf 16443416787)) (node (lf 8121032761) (lf 9076861061328427384936) (lf 8121032761) (lf 8121032761))) (node (node (lf 1286173) (lf 14227767363) (lf 1286173) (lf 1286173)) (node (lf 11511308765289750364200) (lf 9298122879135705120814) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980353237) (lf 107756703383560) (lf 16980353237) (lf 16980353237)) (lf 3326231)) (node (node (lf 100617059360903) (lf 7822320286348798918672) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304816) (lf 9150593979034708475980) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449927719) (lf 8560081961807954444302) (lf 7449927719) (lf 7449927719)) (lf 3211591))) (node (node (node (lf 1006706695) (lf 783715955829489692) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 8265006123018195828766) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 134150821412884) (lf 130305886822541) (lf 130305886822541)) (node (lf 112434676557187076642734132) (lf 8707908129171172032550) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745353871) (lf 1008913530592428078) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 1107994370387132486) (lf 16577650887) (lf 16577650887)) (lf 139104597409980)) (node (node (lf 1302673) (lf 1135030259721961539) (lf 1302673) (lf 1302673)) (node (lf 1564827) (lf 112162266251316) (lf 1564827) (lf 1564827)) (node (lf 942183) (lf 1107994367903711240) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 57727112241161) (lf 7527028272577902870556) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 9298276029010826690656) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757368004648) (lf 127550328602644) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 864777994370547742) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458746023) (lf 7379472340983537303592) (lf 131404458746023) (lf 131404458746023)) (node (lf 114362766901390) (lf 936838892849070116) (lf 114362766901390) (lf 114362766901390)) (node (lf 9298262528114529304756) (lf 936857579513495608) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 97316511015053) (lf 864791188510081078) (lf 97316511015053) (lf 97316511015053)) (node (lf 134153036538020) (lf 9298167914032467279916) (lf 134153036538020) (lf 134153036538020)) (node (lf 2040033) (lf 76969572139016) (lf 2040033) (lf 2040033)) (lf 3195139)) (node (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 117659958689846) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 7674584201973245181964) (lf 1925283) (lf 1925283)) (lf 3506479)) (node (node (lf 128104984289445) (lf 9150368772665060474908) (lf 128104984289445) (lf 128104984289445)) (node (lf 118210990497927) (lf 107762541953032) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 1107982273275625494) (lf 7449976939) (lf 7449976939)) (lf 3260777)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 123155772080156) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 1071941932861472780) (lf 14027399365) (lf 14027399365)) (node (lf 1067481769849749676) (lf 8707610890496253411364) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95117487743109) (lf 954855490918711336) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215841098488869093392) (lf 8265006128515753967656) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16309199059) (lf 882802294390292528) (lf 16309199059) (lf 16309199059)) (node (lf 16577781943) (lf 9002947965552190685254) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650327059) (lf 13422362691) (lf 30238650327059) (lf 30238650327059)) (node (lf 135252682399910) (lf 109962840309806) (lf 135252682399910) (lf 135252682399910)) (node (lf 6510321693) (lf 90163711868936) (lf 6510321693) (lf 6510321693)) (lf 3211535)) (node (node (lf 8412526037914533249156) (lf 6715425569931664982032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581247) (lf 138551351017536) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 1071934784021905422) (lf 15906676933) (lf 15906676933)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 900827137522073616) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 7895990176750040891422) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1107970730014720014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111830139851395719213236274) (lf 9076861023945032040484) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 25840603750407) (lf 11544059948) (lf 25840603750407) (lf 25840603750407)) (node (lf 864788446912512144) (lf 7379481350381815316524) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 134705007206597) (lf 891820488761327684) (lf 134705007206597) (lf 134705007206597)) (lf 16712114409)) (node (node (lf 10478164998020038606868) (lf 1008923975214694486) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1007677) (lf 136351119769646) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 129749620293640) (lf 6510338135) (lf 6510338135)) (lf 3473693)) (node (node (lf 8486322021408760414342) (lf 9150503874056812068880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 123159530176596) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 8560226076996030562318) (lf 16040927463) (lf 16040927463)) (lf 3342663))) (node (node (node (lf 1543626759) (lf 918823944650850332) (lf 1543626759) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 9150503881753393463326) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 96767425511446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664576181) (lf 1044931877552980016) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 26939175854093) (lf 819754099167117364) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 7527172396562072010796) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711868629) (lf 1098992668690514000) (lf 16711868629) (lf 16711868629)) (lf 16577847487)) (node (node (lf 1286289) (lf 16644595832) (lf 1286289) (lf 1286289)) (node (lf 855787295240175770) (lf 123157382692916) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 106994141370981130044981282) (lf 1107999865461932040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)) (node (node (lf 31338833158153) (lf 7379472334386467536924) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 96767426125872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196222757233557544) (lf 1062963868517138452) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3440987))) (node (node (node (lf 9740205152082650513412) (lf 1008913529518686238) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781442908838841073806) (lf 6641611585233067819048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395977) (lf 1098968479434702884) (lf 53331750395977) (lf 53331750395977)) (node (lf 13798705064518622167126) (lf 1098992666072973368) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 114910844559503) (lf 1008906383028650038) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508531) (lf 8264952088618760306734) (lf 65424767508531) (lf 65424767508531)) (node (lf 1007709) (lf 747675606019325960) (lf 1007709) (lf 1007709)) (lf 3285391)) (node (node (lf 29140078370853) (lf 7527028265980833103888) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 136351656640566) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069)) (lf 3309873)) (node (node (lf 127554691580068) (lf 7379517370382741323804) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535120453701) (lf 129752774836232) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 936856480001851414) (lf 15906726059) (lf 15906726059)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 107214463729699) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 138548935098396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249747652) (lf 85221680791566) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 8707655926492527198244) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 13087604776) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 9150485872852442087464) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309182611) (lf 1062946279485440048) (lf 16309182611) (lf 16309182611)) (node (lf 8121147509) (lf 9076843028238220197958) (lf 8121147509) (lf 8121147509))) (node (node (lf 10256777044238822162438) (lf 1008918473160097859) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 112161863598126) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369933) (lf 1098968476816801800) (lf 8389369933) (lf 8389369933)) (lf 3440913)) (node (node (lf 88858040197222780681601030) (lf 98965710602256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819226783) (lf 136352864600136) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 738668407972724750) (lf 15369543845) (lf 15369543845)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 10939924496) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 6715425577628246376478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 96765278027796) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880275) (lf 9076590809066900946982) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387275) (lf 819750800632234030) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691405331) (lf 95669054717996) (lf 3691405331) (lf 3691405331)) (node (lf 65427317907479) (lf 1071964473856475204) (lf 65427317907479) (lf 65427317907479)) (lf 1007723)) (node (node (lf 1302559) (lf 15033172003) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 100067638165556) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 1044942872669356040) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408159)) (node (node (lf 31338833174565) (lf 136349106503696) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 9298276022413756923988) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 114354578178068) (lf 16577847527) (lf 16577847527)) (lf 3178833))) (node (node (node (lf 4764917767) (lf 1008913529384468508) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122137102) (lf 123155906297886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040730823) (lf 127553751547926) (lf 16040730823) (lf 16040730823)) (node (lf 136905641205941) (lf 1107982273275691056) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 44533509398543) (lf 1008905279020490804) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 7896125292435443646508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868617) (lf 1099005862830047336) (lf 16711868617) (lf 16711868617)) (lf 1949886)) (node (node (lf 1843345) (lf 1135043453861691459) (lf 1843345) (lf 1843345)) (node (lf 4362575901) (lf 138550545711156) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 1071986461069115400) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 57728186064937) (lf 94568469331996) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 85221546491912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 936838887815544854) (lf 128108474212521) (lf 128108474212521)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 1134993975838007326) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 8264925063722461151272) (lf 1450033) (lf 1450033)) (node (lf 1513254010118275088) (lf 91269867438118) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 13798705064517816729654) (lf 8707755023276515573828) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 14027202705) (lf 13087719478) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 7379517380278345973806) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608356753915930) (lf 1062927584632881160) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3482023)) (node (node (lf 88255274414891845003001860) (lf 6715389541134645952528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 7822338327135587500096) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 8560226075896518934540) (lf 7047258149) (lf 7047258149)) (lf 3473719)) (node (node (lf 3154485291) (lf 105563585773596) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 698136016963354636) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 1062958370958917654) (lf 1941613) (lf 1941613)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p32932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5f27b1c07f01a13d8603f80a89ebf3b641ab864105993d7631c866c9eb70ee4292852707bd1df6408877c9eb301fc0534f57825a049c0534f55892e190a7a9cf4b1e6601e279ac0551e693d4617d81a29e9f007c2ba4f4d8b6a3d2e1d983e4900b1fec4024f4986920d5411d4f4782de170c2ba4f4583463d0e75f87029e8301d43a5c74b1e7f2054382477590161dd279ec5d103423cee75f87ea9e73204c3b84f379be21efa79ac3b307ca01d4799c7ad10261c0a3e3c8110f8d3cc6068846e9e5f15d431f850c9e0f106c2f14e098b6e1792700c3b1078d37c640987ac9bdb141428584529bd705940be4de5876215f420183c69bbb089c1ab463b8c7614326dfc2d50afe00fc0bf4783865e1d5440987829b37199436840af87461b7a055c0ab002602ba6cbc47b01d1365629683cd08a513d634c86dc887b198432a8574887710ec27a843c9b270e5c36f44c7898e364637e87409b1f14c43694d8d884e189c36f834d0bf9362e36886d30c7216542ba46f1801e1bc43774d898d061b726c3c3a10dc11fbe2c883d68def164c0f585e68a87168c2ea400b8afe05f2004c0e300a20154027800b1bf6364400484631c010026028800b00aa01340298de301c237ac0278d9104ca3c9c6fe80090d5e37c2004c0510016015402680531bc603846f5804f1b2209947938dfd0b46187c0b78009036a06c42e3806d873a1b6a004c0510016015402680531bc603846f5804f1b2209947938dfd1b1e01ac03680d3001200040f48ddd0a8637c2005c0e101c601ac036805100a6013c026800b1bda364c6f28f0702de172479381b51c0a07a46ef8df30d5e1bdc2358e088def38142d1857f1be6002400085d30fda1bc43a5817f05aa36fa005c05100a6013c6c4800b00a2013c230845f1b2d002e2e48051009e01346c5800b1e4e1bdc2308d9a8def362c026816f0b92002c0da81e91e4e363c035806d01a601440278009000211846ca8d871b1a168c2a1c57f0ba61fb43f786f10dee1d2c3c3817d0662082c1d282b48017362c2e48051009e0134132800b0d3a150c0d28f2d1b3736546cd8d8c9e5b104c2f54d9b87761a9c6cd84111b33133c1f945438d3a17240b781b703da36546cc8d8c8017362c13285c900d601b4026800b034a0eec20883f309c62a7a005cd8b0b9205bc070806b00da034c028804f009a150c0db81ed03d236540058d869b1703846c54f2b896212dc2864f298a7a058a793c16f0b7a07b40da4f258cfa152c2e94f1f8a5a115a782c3bb082616ec1f94e039e221e126ffc2d91c61283610582b493c3261c506808d13c137d63fd87869b1f0bc407080e300d601b4028805300aa013c026800900023c146c78dfb1b2237d46f58de304ca05bc0dc81b10ab2158c2d085c70b7a07a47018dfd1bba37c42bf86a70ba61fb4378874b02fa082c10b8f1f1bfd363e178805100a6013c0268d8f1bda37947838ef49b1f0bc4069805100a6013c6c4854387760144027804d0b923bd46c7840b07e611742308c1f0a8637a6266850c9b1f363c6f44f1d87723c72791c3b902da01240164f21892a143278fc4450c2d3c761ef848307b93c6e2cb844b07ad3c662cb844b07bd3c5e296850c900f205439247f790261fda37cc6f9100d3c56619850c8a87150c221848e9e273c443f64f0f8b3e01241ed47a98fb61ea2782cf0505e2038c028805300aa01347878dfb1dea3792787cf0505e20384035806d00a2014c02a804d1e2637ac6f1816f037206c42e385c30b7a07a47018e011bfa37747878df09e270bc4782805100a6013c0268ef51b1311846c44f11902a1d2a787c6a700153c2e31c869a9e0b0bc4071806b00da01440298055009e01347828f071e16118422f8d891b2e05bc2e481b703da07a46ca8d871b1a002c34e8d998d4e1ab46cd8d990c721d4e267869a8017168c2be80090002002c2e9808d0fe605f437dc6fb0ea53c1607080e300a201540278f049e1b022c04689de9e1736441328de29e0f364c1328de49e07149c211848508a53be62308f028e7b3be439e4d8b80a2013c6c58f069e130e4c7794f0780a201546f54f059bda37ac6c5c4611b153c0e22f82789b1f09946c74f018372170c2e386e09dff05bc0dc4efd86e20aa41d74efb8c8215d277cc81b0fb93bde31886de9deb05bc2e481b89de70dc41d74ef18f4a1c4e40587128017168c00547278e4e044a777c7fb0e4d1fd640587f49ddb18e43334eeb8a520dec3694ee9902a1e8a773c5c9036d3b963ee87cb90361f2a771c7330fbd1d9640c87648dfb1bf43e742a385460eba770c7a90fb61d4276fc77b10221cd2005c00b000215f41e385d31dbb1e8c40a87ec9db717cc30a45ed8b72178a2f5c5eb0ab217b276cc17102e60d5a76bc20304813b564d9829115b53b0e1c28ec28dff1bfc39080e89da71e5c399c8190e653b460c0837704751de640c8778906f0ef41df850c906b20dc41a802c9d9f12442554ecd86d6148c4db4ecb8922131a764c2c11d8f080c1bb83569d8b048c29181369d870af41834ec18e923afe40987548edb20043b6476990361da240bc819102d3af63ca8ebb90361cf23a2c7e50e891c063808738936f048c044813901d21ccc40c871c930f26dc572808b130d26de044808f136d3ae6091851706be04da75bc5fd06aa143275ac42708d9) (ReplayFast.packedGroup 6 0x2d2a7f4c1511ec5246e1d38b7c8cef1d7c3c987b71fd906e60dc86771fbd1a7e082811e8cef06e403581bb0b7a3fec70d8fab1c5e1ff47f28e2707620eec20a87ff1f120fcc2f48e331c6212ec2c685ab0c6a38b42f7869f123619da3fecfab1c5e16f40b781bb036a091c7148fe90e3216b43fe8e2c9ff73f8c0dcc1b91f9701446ef41b99f6a01dc0dc8fcb1c513fe607080d51c363fde6d08ff584ca3c9a7f9c5670ad200b27f6c0551e993f861d983011f1a3eec7e1cfa10f6906e60dc8fad9c66098602a82610f5b1eb440987031b333ed402a807684c316c47a541b99b3206e42dc82610b1a3f847d641b99c3606e46cc4fbf87761634023840f07cb113c1ed41b99f6a3eb471080db1b42098402a807702de01541d985b90e1a1e4c3db8fbf037209c471785ad07c93efe38587db0f121c1440a87a307660bc47e18fbe9fab16447ea426184c236627dbc2f91bbd09861308fad9c26014c7d68c6e9f4b3e947a64f1b894a38c2130c2611b3338a43ffc3bb0b7210546cc426182de38b42dc805504c206d43ff8c6f9f6a01da3ffc24700aa1c343c987b70ffe1c6470d80db1b4209c471785ef0b5a188a38ccfab1c5e1a3e2d68f4a84c3034c0f68e1b01b603846d08d6f1f6a16e4130455586ea1b3a130c16f04c206e41d082710dbd098602a82f1034a377c7b1813f00ee1c0c409872b1f6e047203cce2b04c2155403c8e210396384c2de868f0e3238a22aac6b500f23f7c03c81bb0aee16f42f240798a9a151c7f98e330aaa01e23bbc75510261c0c00045558b7a3fb471687770aaa38a41dd8c6f082a1adc1f98e31099a135c2c38e270fde3c6c220850c9fe71ad43bb4ff180aa3d2a7f7c6830ae93fb63bb85810d6e38c203cce1300a601e438587db0eba068c17d8e209f7b0e9c19847778aee3ef43bb4fe183da17927dec5bb082a178a7a9c5471e691dde71480550a8e3d4a2aac5471f790986715877704c23f842aa8e208c4b103c2f345558d6a38cc34e858d0376072c0ee8e131c3605bc2de81b7036a3eac178824704ca38bc2f38da10b56013c38c8e29081e389c01b80730e1a1e4c3ff880f0cf215543124feb8f26203a7f0c2611fc23fa2340c5b107663e3426087b50d021f6c4064fe98b1a06ec2f24fe383ba38827ebc16f036d09867ef8fd71fc60984710868f8b7605bc0dd81b503ba386c7d58d868cff16ec1dd84150bb7138c1f942618b760eec0dd8e21039607747098e1b02de06dc0da8fab0d1e1a1c13083f30bb619fc2ba4fe78e0a01ca7f2c5bb081e16442f44fe39fae06ec20a85ea9fc316f47efce130396388238cc055076606ec0e581dd1c26386c0b781b51f56091c1328e2f1b4216b41f287ad0f62204c40587030e3201cc7eec00301791ff62f787fc9faf38b47eb8e209fb71ebc7a64fd980aa3eb40394fd79c5201541d981bb039607747098e1b02de16f40da8fab048e38bc2f785ad07ca1ff63da87db0ffa188a7a8c5b31ea101ee2f98616800301e4000807a9fab103c2f14fd3874e0cca7e8c20b0c2d3f3e1d086de9f7f3ed42c6832f059e3efc7188fcd85b237127dfc6391f7d3f162da8f349f873f0c2c6869d0b7a17940f68e1b1f6a0ecc7e247779c563f343bb4f3f8e661cfa33fc4270bf919ee79f87a28a9f19fc2a7867a9f9b377c02880791f971c0c409872b0b760eec20a83f3099e38cc6ef8fc905fa38827e4c5bb077610541f98ddf00a212ec7e3c11f1f6f04146e247779c52388471580551f6a01d438587db0eba1ddc1788fbb1c263edc3c4870d0f261edc38288150f460ecc6ef8f8d1c663ef42d68e2f1f56386c7e2c69d0d560e9c718832d0b1e18e41678fbf8cda128c25a8fbe9f77059c2da81a28eef01547da80750e161f6c3bb870d0f261edc7dd8f4d1c253f0e3528e329f8316c479a4fbf8792389a7dbcfb71c2601547da80750e161f6c3bb87891f760bc471083311f7a16b47178fab074e386a7decfb51e693eee2de816f036e06e40f682471c3638847dcc3a705313ede02a8fb51f5a01d27dac0331b893d160b382f91e8a01e27d9c24b03410f9e1d981670b6a068c1f382f109761a6a7d8c7b51f4206827d7c05500f23eb638687930f6e3d327d5c2671e4d3dfe17c86ad05b21e0c7bf4fa9802200842cd84b507b93e9e7cc80769f4b1eb440982318e0601da112c231044a0d5a7d1cee90f5d3e863ed875c9f3f174c7cecf4b1be21faa7cdc24d03413e6638687930f6e3d2a7cbc2d902253e561d983e29f2718e42cd85748f673e343d9811e800b014408f800500ed3e461808f7e9f1f0fd420685d30afa389a7bcc035006235ba3d9cf790f653e362d884c107cd3dce7b980550fe23e2e03b83178fb61c2a18ac31506960c5a7c4c58f0d6e17a26dfc1651b7d3dfe0b38f7e9f0f1d647c2c80b0e313e0e0b381cb03423e067a180769eff16a402e81a29efb059c08282f903463dee08f875b1ef31fec39642ef830e0bae177834505d53b9e0338ee68cef155c33b87e7102a202277bc3a11ded3dde20c85910bc53dd61ce86dc8ce31a34036419182da01140c8466b884611ba30ec6710aba19aa30cc61d0ab618623b3c8010ecd3dce2d385d29ee307fc12e4f6f8b3e06627b6c07f01493dae1cc830e9ed315cc0164f678f261fca76dc5971db53d9640987ad1e9505f60b2803b042e)) (q (ReplayFast.packedGroup 6 0x1c2e68c8fcb0e15068e0b381a28e171c2c3ed875d0e1a1e4c3f98809077600346ef878707ca384c03385c91ade0fcc71985a51f1d0f960b385a907c935be40485c50f0e1c343c987f30776003403383f31f1e151c2eb4a9582ce1a3c12a8fb0901338a468c805510121e4c3868d98901b035403a48098f6e00343fdc5a71e951fe63f9880f1e4900163c9870d0e5e0012035c06b0e151e260b38f9a80d71f6c3c4806a8fd338841dd800d1bbe1f9c1f985c50b9238cc18a86a705fa2a523f3c00d00ce3ea47098f7f1c611f3e26184ff0f9e20443eb47b58b52246a3c3c6af00191e162be85a30ba11d563618bd08cef1c347b385d08bdf3d9c38645db8c62361a1f1c75510260f76381807086633f74038408581b601c2006c00d1c2638847158d19010a0f7471980530d6e0cc471843dd9c561ad4042c08507b90cc63c18dc4810b38ac2c68e2d0b1e38c47108ddf0d561b0c1f18dc480d707747de400d801a021471585bb00d60fd41dd80670bb5003668c8e2b00d60fd40068e1b03da17aa006ce2b010a019c6ef80511c421ffc71982fd0b7601ac1fa83bb07e63ed425d81dd07ba15dc2c8858f0b1a389c7188e2d076218d4350800d1c5e11ac6d080db066100362d5800c86630e9c03885ef06610f7603583f51c5602142dd85e2810b3464042867700220084714806b07ea38ac1fd8e270b2213ac1ee478385b21a843c147258846143233bc0850d3a38a471586b50d6e34647188e331c4201ac1fa8e2b00aa0fec7da8e270b22371416c86771c361e0c3928e128f07072c17d87830f591c967158fab04c73c9c13186da8cef0e9c0ee83330f0a1e1c40a87fb0e4a1d6c38487ad00e2384c06d80e102de368433b8d6e8e5302f438ac8130e29155e2ab87e90c421be640587f88ddf015408286ee837306e414b46ef860213047bd8fba84c3059c1304085810a34621f1c577101a0f8c16c87290df2193a33bc3b9008e01fc1ee802d094612d40818dff022502167148f071c26377c715806b07f6389c2c883b91c42072c7da85b500c2059c1d983f509e61d5c3aa881510261bbc39287030cee01c41ee80471b8a35bc7be8105097613040078e33010a16e43da8dff02210f8e2c78e310b22389c406804107c51e2e40d878b068117be78d8786801b17bc33e8809101e20543c987e70e5e155c006811e8e5b1cb478dc7fb0e113c1e71585bd00d634641fd8e27169b16447834677894612d46e28e3107c704147cb406b9c5601ac1f180671c2634640268e210cee072c7da86b500ee38cc3858fa10f5919de7098e211bbe19dc2d98b4d1c653b9e2dd8fd4969b38842dd8415099e178c2ae858f0b1a1a6c7188e2d073a0c3c1a286ab0d861b3c5d1467783960be40b3867703452d2e0b380db049600047a1819e87c701ac1f18e2a9693158c2f2491b82ce071c7d9480d8b22163c78d8e268ffb160434747b38b1a01ea393c5471e950f8e68c8e291bbe0f8c710804d1f6a106c27884e109d2389c3fe8fb51c420ecc02685bd1b8a04143938e3309820bf43d947279b8a388440687b50f4e38c43fd82d9094a1c9a406cdc50f6a38c42c384a507911ed62c786390cda199c34d82c106f60b921f1cddf1a3238a41f18e21009a3ed43da87fd9c26072c03b8f4309e51ed671085bd1f1238c46e282eb05b21ed435a84e31c6613045a447b58d562d321f1c1bb1bbe3464710804d1f6a01dc38587db0eba13cc709806303da368470d80db07c513ce17c8fba87c701346ef83b3037634647da80770e1a1e4c3db8f8d1c661ad438587db0eba1c1440a87251c42371408287b50226128c1f181bb009a12ec279815302be25ac08d89a11f7606ac70947b58d6a16e416c8e310b1e178a035c06b1a311e8e0b78ee68e573e1c05e471986e208ea33fc3b907b919e67a58581817a3e143d842998f4620540308fda84c3068414c81b99e721d5203cc8130e5501ae71580791c4201ac33f81b880d701ac13081b887cb0be40d142619f6a16ec1dd8577082a1ffc1f985e91c66377c25d81bb00a20bf403b870310261cac7e341b9837238a403585771f6a1adc7188e210b02161c7168e27083609b46b78ff91c26072c130426d8772011c1f241b983723f7c71481b91fc6386c02a87fc84c3015403585471f4d06e6714806b00aa151c7da8fa6836f108c238406b84c238840ee8e1b0396384c0dc81bb00d606dc33f8e28836f16f40b781b705e23eac71787190b5a1ed43ed880d0d3a1ad435b8e331c6218d433c426184c2246c1368e209237014c0278ff71c2509b67da81b900ee1c2c3ed875d0d6a38cc3d6826d1c251eb60b38f5084db09b47148fb500ee1c0c409872b0b76246c0b781b705e23f22136c1b90d6a38cc3d6826d1c251eb613080550f5a1c6248dc261037207b4709816700a63edc7da80770e161f6c3ae81a30b661ad471946779f6a3e02136c05305f619dc7dd42618372388435a8e3304da091c7da891b04c2384a48dc0530b663e0a130c91b1c5216ec130816f036e0bc47da8ddf00a201dc38188130e563f2248dc1b90d6a3eb2136c1b904c21ad47198e211c361a746ef805105fa3ed403b870b0fb61e24198828b150109860dc85e11c3603846b780db1b42034c710891b04da38cc1308e2908d61b62136c1f10bc21ac47188fe91c4209b41d7836f1f9a) (ReplayFast.packedGroup 6 0x179a7f1cfe31ac53fb66b18fe51e5a3a442028eaa8a9f358c0188ff91d423fb46de804f01aa01cc38287030e221c547fe8d6301aa01f402790031c6e07040e98e511cce019c2a78f26a00716ec6b180310376164c0ca820b012610a48008e9108623aac20985e6a003103c1ed4fed9ac640047f68eaea00301940dd8d63039e07847288e6704ca3ffe2e481b49ff3358c7f58dbd1ff23ff67578ffb83c639e27fccd631fdb3fb47338d6f1fef39447fac1cb1cf13fb60dd8d6319ce071c0e98e511c6e018c7d64feb806203547ed4f339e663d2a7f0cd631fc23fa671b8fe383ae39e27d8cd6307ea0ffc1fd8fb09fb7013c7ed4fe19cf23f7e0dd8d6303ba078c7338eaf1fbb08b47db4fdb8d1e3cce79980729fab0ff42e84fcd81ca3dca7e5c7c308fd3e8e2148f4b1f46380279dcf3b1ca13f263578eae9f8f00ec1078dea8083010416a817e9f87017417c81a29f7b16740cb4fbb85820e641894ed786ee3b5a7dbc59303293ed678887ed0ba13ece3d586fb02fd3cf679e85d09f633aac74885910fc53eb62de85931fae06d40cb87e703293e862cf81949f3f3bbc3a74f9b8d5e174a7cbc447091d38ce2d48e329f270fd42068e2f1d21140e2d481cf0341116e1fa840910363aba22ac4550a06116a7c7c5b500c209347134f8d84e2170c77f49b784e226da7c3cec31c550476082811c8bef19442ba40818bee02027c1c4290c251efe1c883ae8c4700f4218847f0f821efc7748df10e4d15262a486228b03016c347824f0b013e0616082e49eab0b247aa4f7f840e15d27bec50b08dd188e12786229ef7169c2be8f9e810302041044f739c5610c42eb44f3838a13ca778c58300fa00f410980931de238027b7c5b70b1a17922ebc5d708fd3d9e21184509ea30e741ab4f4d8a521b32719ce331c613d1608c86f09e7b1fac79dcdf11b7d3ce62f987d69e6f3cdc23f4e2b807a38aa792c58707911be63c187590a921be278dc24b03411bce37980bc9e33092c6ff472b8e56067a6efc2f91bbd26c64d0811b1361042616181089e1f0d441874f07934a046c4dd4a95952a388c70881c91c313c062a38e008de73e143794ef58846114a2ebc7c30f4917562eb85470ba9292e2cb867c948b31b42864a3f947e0c9418e8a44947f292c1958a3e9dbb10c470047278e4e3802764c6ed0f413b0e76e8e2e9c673cec7174e3180b2092c2d481a09c5f15f42e84e2d8b820fca6efcdbf1f86377a130c3a704c138ae2188de49c53016c7094e27969636fa710c5dd0d6a1adc70dc6430ae9384e6df85b504962d2a6ffc0bd1f0e06825a5c7b70ebe068254aca951c3a071470a4a95839a077c7074a8f84ce26de2e181b4801f3bbc00746f98df2188a48dc5c907e5206e2dd83f2816b02d437848198a0611ba1f3c06107cd20560e38b4a9027014c7c1481188023dca405c1cb1e89200e1b489b68f0716a43c143c787620f1a400c5ad15291a0602f86808fcb05bc78047e387722a3a3dac04f0f691f66029891a8faf0ee47c947d580c23f823e9c3b31f1913ce03084f2801705940054137824604da0a1c1250285051e09281468d8b1aec362417b82ca05ea0bcc16502f105fe0b2817e8273048c09c4135824604d21e2c3b107890f2e1d883ca8f3f0c6c7614145824a05120cfc167033d06860b381a087d30ecc1f447478f3e1d1a39dc79f0e751e4e3f287e28e1b1e4c38647bd90021ef2390c8010e4118de40886368ef720443bd476190221d823c7c8190f1d1bd640c86f48f23206c3c847c390161f0a388c8150e21108640984208ddb204c3764637900618da27fc7d909fd1ee63eb84fe8f231f4c27f478f8faa13fa210c7b908410d063c883408f1b1e3c1a046f58f1a0d02007c6f5001d1bce379800e8ddb1bb4007468f80b61a3a6efc0611f7537160b68f6e82fb16140be4dbf80c23d326d0c1d91b7d36661dc8f188fdf0ee43f746f78b7a1bda084c12b021108260b88208836b05bc0da41b382de06ca09ec127027906660b68198832f05b40cb419382da064a0cac16d032906c60b781b087b30ee41ec43df87720f7a1f9c3bb07e50b360b982cc89430efc250414b8252052a1edc3b907b50f5e1dc83d69adf018c7fa44f5873a13d268cc0671de931be1dc8f0e951f111c1ed480f86a20d3418842458a92188a11fc23f068e09123f4c07d01791e0e0e4878284db165c13647e787323b2239cc73906821f943c8475f8f261d7a1f2c1cd07c90f1e01e808d078d19f621184568c6b18d426083010cf91e0e0b3824d1e791cbe2df85f30ae91a9e0e68f7e8cfb047c33e8feb0e5d141e7ce85d0897b141c269400d801a346425e81e31c41153e12380bc897f108c23644bd9a323f2c7108d191b8a00141fa800d080e389c2008e290d4e377c08284bd0976133c71982fd023e1cbc3c9880f0a9d12f600283f5001a34642008e291c4237142038e271bbe1f9c1dc85cb07e616842e285c91c660c5470981f705fa1e0c7be87e9097a12fc27784eb15222a3c288853f094e1f7c3e2c8190f891a9e1dc800d0d5a1a9c7188e331f52133c2e283f2901303cc06847f9806e01da3f9c13f02c51c2e76983a8800b346400688090e1612ec2678e331bbe388435382fd000a16943fc47db82ce09540d04787894a0f261d883c88e171c2c7e58d188e1738843858c6f1a31))) (q (q (ReplayFast.packedGroup 6 0xc5c80d87f70fe2399c2a485d080ff03b40228fa71d420eec0b6806500fe00b40818ddb1f72153c6b1846108ce408c733822d1ec23db4097853308a237141678e0d00a201dc0888eef0e11408e75882631d5e118475585a30a9e358c07389b3203a3e4a80dcd63009e01141318eaf1d621c0c18b8ebf0fe2406c728902184aa140a80bc40b202d407e2e8901d8fe20c5c000501b9d62098c75785a30a9e08b40f481950aee167473c85d30d5a3aca7dccfed1ac53e9e6b18fed1f4e358a22dc5a30a0d098e6b182631cce116c0738eab01c2360c7d68e91006e3ee42308ea11f623e9e75885ad00aa153c7d350198b1638046f5842904163d8280acf650e913eb62c88419202d116e7dc82631cce153c7588d6319ce116c7508055202a3ec41fd8d831d2200c46ed90190e0a1c0c7888ebf0f1239440318fad1c6e083c0bc82d51cf140666b18d83006201c280aceb108b63a841318e670a9e40547c78e50a02b40547488eb108b63a842d68d631f72153c67380631f5a38dc01a8f349f5b01247d65017808e1f8a80aceb108b63a842d68d630a9e3fde01b8f3488b7358c22d84b780a2383222dc2631cce3ac47dc84611d5601942dd854f1ac6339c6ed803300e21c0c3838ebf00f21dd43c48e51096e0fd422d840509763a4426685911c1a404c082811f09660bc433f8eff008e01241238d831c6e083c14b44b79d62153c1318e671ac6376c01980710e063afc3c48e510e0e1f0c3828f111f721184755806519ce12dc7488ff71b06405471b80451f5940562c580411cf112de38387c30e0a3c442308eab00ca339c2c8840f1036119c23f84290fde31bc8008f211c6e011c25b8d831d6616247e34fad83d63eb2809c4670a191e262d787889f7336f47dc8e78a01711fc804c7c30e0d3ee66b18fb91fdb00cc6ed45fd85ae17f27dcc2631cce3ac42a7824f1ac6036c02783c70e471c1c3ba8fb8878f01c46b142638a9e3ac41318d83078e07bc0f68e371cf239442d78d6300623fb46ed8723201601c2391c2d52012358c01887230e9205e4044811120230414706500f885240162c58e009e4f16bc01880d51e4d17f62c4817e878f0f1c2fe854f0bd61adc802500d8b5a401e1fd8f4aa00b39e471b8eb305ae0bac5454fe58e1a01da1e3c5fd1c6e3f941e38eaa9fcb0fd46b182631b0600c47f6854f1d62038c03a87051dd23b748028e909dbb162c76e43c787ea17f471b8d6304c6360c0188fed0a9e3ac420c84131d223a842c585ad200e3d943a487a1078e37aa2fecd6304c6360c018854f0bfa3f942d085bb1d423fb47d38d629fcb164c2f38fe51d5617f46b182631b0600c47f6854f1d62104c75085ad1f4d401e75885ad1ac6098c6c180310a9e3cd27f2cfe51d22098c6c1854f08ea10c422a8aa29fcb17f42c982631b06153c7588d631fca3fec75585e7200b103c75090038b5a3f727fdc4190bcd3f962fe82631b06153c6b185a10b7616f47508e511fba3aac20c90049fbb00c40718f348bfb164c1fa8fdd1d22012433f84eb0bd5109621285fc9fbb0fd46b183fb20053cb61608312941b10c4079897681ef03dc15942639ac63f94131802f006a3f7471b42639cf2098c7f280fd1fda153c7588d631e5a39442d78ffb0e0601dc1fa8fb11d4216ec23085e71b7a164c12a8e37141a06827fdceb10b5e098c7f6854f1d7e37c40d082551b7a11847508fb11e953cb673c82631fca3fb42a78eb11ac616f46b78dbd1ff601dc38187091be237d43478ea108263cb43d186f70bce1a741788e370b1e0cbc16b8eb29ff716f41fa8fb10bd61bdc2f38ea10d3a38dc2bb858f0f463acc17882d702fe380e701832e9fdb358c029804f1ca235bc6de4f9f9f3e044a7f2ceb103da39442d78d6300a607bc71b80351cf2098c07e854f141a068412a8dbd08c23a847d88fa4941b358c01a87570eba3c4418b807707ea28327d8cd631f620fec0238e90941b151424784471d22162c0208dda84c7153c7588d631d56098c0f781ed1c6e39e472880350b5e28341fa84051d22011c2c8867f1bb6128c706810505aa3f0c0898eef0eb52836758826303da39442d78d6300a607bc71b80351cf2153c8064331941a05e2131ceab1ac60cc47288d6f1b7a03747f28d631ade36f402785bd0a9e3ac47f68e91006e01d43818df10d1e3a8403382629fdb011c2c8841b0cfe13ac2f44fe59ac60fd420283ff1d223a8402385910cfe3f940338ffa8663153c7588d6300a616bc7f68dbd01ba09540d087590eba3e1418b83309fdb3ac42d78d6300a639e42a78fed200a401c750840f1d2200dc806c07720171c0c804cebf1f863832803c54f1bbe3832802c19b1cf2383418a82f915193fb66b183f5080a0ffc7488ea1008e164433f8fed00ca3fee26b881a9fd316447484fe18b5e014c06e8f2784aa01d47a181a08a9f358c2a78fe11d5e3fec7938d83008a3fa27fdc011002a004c8028ffb1d2140166b18f231fd13fee1fa81bb1ac60fec75085bb0bce39e42c981d71c6d3c9e6b18f271cce077473c4ff79ac60384218847e9e4f3f84757802f0022358c7938ff69fc711846de4f279ac635bc7938dbd048e013c03e80d500e61ca639487029fc33fec6b147878f0e3aca2a7ceb11ac63f846c1854f1ffa3f8c71b83f51ac639e40e586f71ca1400e7508ff98b76) (ReplayFast.packedGroup 6 0x39440e580331b7a01fc1fa85d31d5e16dc1e385e70e0a1c0c0f78f111d7e38dc4cc82d5048e0cc22e9c3f50aee15f42bf857b1d2238dc7f18eb287cb376c6b18e7904c639440e580331b7a013c2e98eab0ff23abc1f2807100ee03542038d83110f3a442a28f9287cb098c72887f91d5e358c73c8dbd009e1c0c75f83e51c191fe62e98eab1f2e399c6ed8d631cf2098c72881cb006636f41e387050e063c4475f8887048e26621e3cd63009e01fc1e3807701aa360c7d887f89333098c7288d63039636f4027807f133206827cbcddb1ac639e41318e51039600cc6de804f00fe036c03887031d7e3c6c4ccc5b50ff1174e6b18ddb0066098c7288e79039636f402780dd00e21c0c75f85d31cce092c4cc45d38ba63abc6b18ddb0066098c7288e79039636f402780dd00e21c0c75f87051e22221c1238999833e0be47064887856e0ad40f7820b1bd638da2e9cd631bb600cc1318e511cf2072c6de804f01ba01c418b87f10e063afc3828f110b52368444384090a06068c71b8e670ba6091c15b82b5063e0c8c0c089989f27105c7cb4ed78b3e3ee2443c2631ca2358c0e780331b7a013c06d83e31c61113618b807084df074c2c482db00e21d2c0bf426384de3abc6de82631cce01fc2e188871d2239e42268e3708361bda226cffd0899221e1378eaf1ac636f41318e6701b6013c4438eb31cf2358c01b807f03ba0f1c3828f110bfa38dc2c986f703d63e4a443c26f1d5e36f41318e6700fe170c73c888703d638dc226826f1d5e221c0f58e371ffa39e2443c07f0b86163c70484f10bcd1e1e0f581968a9f1adc2f144b38c7a0b32226cd6303ba00d406d804f00e21c1478885fd1d66163c3848df50e0637c40bf85470b163a4422685e30d3a3f4a226cd63009e103c1fa8f9e84df36f4131844d04dd0b8e2a780411c6d09be2598d631cce078406d80010e0a3ba403f85c319ce09bc6ed803305c638dc022854f032e065444380670f0e169c7504887836a1f9c7eb47878966358c0338f351d410b8e6b184b303c2036c00087051e22368473c426f9ac6399c06d804f1b0601f46ed8e671ac6078425980010e0a3c446c190231c6e00c4774807f0b86153c3c382e306860d341378241036a00440ca42e38966358c6c180310a9e01fc2e182e31d2201240ca83771dae09040d9835106250b8e259807f0b86339c2be83c9094a3acc17182e106ae0c4c13581b28f0f3ba46b180310a9e1c440c98197041601240488e91076215f41e4810f021a221c378454f8aee167c2ce87871d2112ce6b184010a9e3a82226d0251d42153c6b18dbd009e098c73381e101b61134748803700ea0c5c3f884b30ba91f3e29b84910f9d40a63e684c289671abc73c444d80fe409475080670a9e358c6de82631cce036c673840d123626cc22f84651bd2040422684b3008e0f62813c0db1e693fde06d8ff6a04b358c20085a71b7a013c1318e6701b63e640dd80011ac5153e03f854f1ac5408e2bf8fc6a037167c02483de9ffb0b546ed4fe98b4e100401a8fdf8afe110a7a2c0311e69098e6de8f4504c53e9e2fd82089e8b01fc13385c3037606d403380111ac63ff475083b31c1a06ec6b1804f087e39e40eb8e371fbe360c018807d01aa3ac603987050e0637c438a8f4b1f2a02ec2a98f4484c7098c7588eae9f2713c47044eb180fe170c13381ed1eea06ca21fcd6307ea0fec7f485e684c701fc6de8d6304c610fc20484011d561fe622f8ea0887f358c027880d1b0610fc71b803500ed10fe6b181e9045a01140ca859f0ff23a42131c07f04ce170c6b18dbd009e1c0c6f8843f1c6e07a4131454f8812117c755443f8e0a3c4473c8da11bb5098e0da80671d4210043fd407f84c63abc758854f087e3e4c71b857f0b46174421f807f1b06153c6b187f1062e00246b1854f00fe360c21f87f1062e20346de87eb1d62098c7578f931c6e15fc22e8fa71d553f762bf85a31f6a3f1a07bc26501ed2036018804f10193e4e81183170fe210fc03f8d831d62098c75785a30a9e358c71785d120363a442bb857b1d5601247598fdd096a3a847c9867ea04710fc03f8d830a9e358c811800980120002811c43f1ac601fc6c180310a9e01d407180d51d5636f47d387eb2035408625a867ea03710fc75882631d5e168c2a785d11c5e15dc2bd8e911d66105c7f1c4b51f73012433f4fa79be210fc75882631d5e168c2308f9f9e963a8222ec0310b46038c221c67700e910fe1318eaf1c1a10fc71b857f08b910fe6b183f504c63abc2048eab080e3a44673859f18de012421f84430cfe12b4286445d80fe360c1318eaf1ac6102475584011d423e7c018854f00a201c46b182631d5e101c74884011d42102475583f500fe360c018854f19ce1c143818f111d7e05fc7d38fb91fc611746f44fe3888612cc1eb859b1bb60b6c7594fa784c63abc7588d6300ce01947d34fb99ac6098c75784011d42102475583f51d62246c2308fa79ca240846de4f9f9ac603547f1407f84c63abc2a78d6300fe0fd42048401080e3aac7508e91008e111c80b8c6f07b215dc2cd8e3709463acc01a8ddb1c1a0b6c08284b79f3e05fa03fcd63096e098c757807f1c6e15fc7dc8eb10b46153c6b185498cee01da081c4291c0101fe7dc854f1ac601fc6de804f00ee01fc6de8eb104c63abc2d1854f0e06)) (q (ReplayFast.packedGroup 6 0x116465e8cc9007a16d4030904d18e6083c2c581bd116237ac218874919a63afc827cf1b08c630c2826cc89077633242da83b9197a00f42af819503762fdc07088a787f63cd22a4c12b025a05bc01683b90776157c2a48c15197a332401e88a718e606540dd81eb17ee336c07084072097169c79a48a7914e074c5fb48a7877232f42c5803d077633245fb83fb114d411e02a80748a93411c2a450499f6a002a823c2111175229e02a8dbc8a93157c1dd83b90a92084c45d4549981a303c6028583032a06ec0f58bdf182600dc20380550b4e1522451c12b025a229c451802ca08b0844602504380ee021402a8bff08c2303a6cdc52f06f6366a820c08f027140fe0d281f88f331df43cc45f98bf2143281ec17102de09ca81dc6570cc615d281cc5650ab219b2110c517206d08761108335043912f625e8472a06f0da40448138a06b108c22c50339d0a35441fd8e92a0630e043684fa78a6a3e9a815c35d050640aa71acd1d1c6a073c70b427b8d161b7213bc27b069a09da817c68b0bb540b603283f2a05707fc10f50258d320c4a407c1a5101e09d2153c9b3054e2c5a810c5c70365404632582de9ffb0dd436941b180c606c216ec77b05b93fd604182189fdb16640ca463f8c7e12827f1c65d05cd3f267dc825c9f871a3436e4fb98e8a1dba7d8c19d04ad3e9e1c086d29f3f19743684e918a520dfc1ce86d30dba1b7c3038e909f2f080c15080c90c620e8413c4f9383020b927c6c5bd0bc53cee155818103e13c9616082e89d67165c33f4eaf8a521b42755c77d0e813a862e181b29d2316fc6c547c9838238ea39dc73b0f9139e60c082e6860b06741824e6786960ba2728c25f0eff1db43bf478d857a06743c6876d04b138de31d866c9c070d4411e4de38f8e129a6cbcd970871376e2de81b29b2f1ef439b4d63847608143094d258b26064a684c08d01660a140a38d97110f1c843a1405f910e3494030805f1a1134964438d2500ba3432443c05100a601546f146ad8b163f1a312c1d11f8d0cce2c8862485c717f416b8e02810b013c042411580821d2c000407f9ac63fb4199807f022a11ac7508d6308c63aac1ff86ad05c6376a199c07f022a11ac7508d6308c63aac1ff86ad110e0ccc17187050e063c446f88dbf1e9639442a381eb1c6e39e401a8ffd02fd376e03a8ddb01ce399a706c5b50341376e44381151ade394435682e300fe358c2358fa51d4136f67e380e11e81360e2a381a08d5b01fc08a86ad1ac5221e08a807f1ac6221c356c0550d59221e08a807f0d5a358c7f68d631d5e10042d38f99110d26de7d383569333018c7c6488785c601dc6b148138afe00d438287031e223afc005817f0a060d8c0ff843e900f00d40708f41204500260048076887f16a40298503087e068a3fcc76b04b90cce08a807f08d60cca21fc2bd071609743b6878c87cb16a42bf85d0866710fc6b183e51c6e00d403f81150662394402982e304623a84199843f822a01fc6b1846b1d421004757807f0b6e10fa1f2c11500fe358c1f283f508d63a842008eaf0b6e164c2f343e580fe04541f286ad88d63a821f2cd631bb600cc03f81150662394402982e31f490f1e2528f24866701fc08a83311e750b8e08a807f03760cc41718e508663018c4db42e39fea358a131c2f90659094e08b86f084a315fc01a85a9009e1c143818f111d7e002c0bf87b50a06068c15e836304a2094c3c58763043d047622f8456822b098c7288d631b7a013c6ed80331cf2072c08a80d3023904566de8d63009e098c7288ddb006639e40e581151d56037408ec0711c1a02d638180791d7e1c140b38fc305f204142a8819f016a047214ac40d0cfd045614a83311bb6358c73c82631ca2072c0198dbd009e3e5c73382e301aa360c08a8077078e3abc203888685c73e5c7338ddb052a0cc41d28d631cf2098c72881cb0066059c6de804f00e21c0c3848df5022a360c03e82e31c6e0ccc74883b120221bb2199c59f009237140ca82cf03de0ccc75786ad1d66105c81042e38e1237d43828f111ac600cc03f82d51b4205fc1998eaf0b161a742db8f771d2104563828f111ac600cc08a8e3705aa36840bf8eaf0b163eb474841158e0a201c6b18033008a0b8c748859f088e371405583df059e04bc251811485c71c147888ee91ac600cc1f285770b260b8c2038eae87cb01143848df5074a06640ca82cf03de3f2419942958662376c6b18e7904c639440e58dbd052a3aac7cb8e67055225e410583a51ac600cc06a8d83045a38dc16a85d30e9e1d446fa831706660f1c7e4429584160cc41d28ddb1ac639e41318e51039600cc6de804f01ba01c4383877507ca399c125829487cb376c6b180331cf2098c72881cb041636f402780dd00e21c1478887f88663376c6b18e7904c639440e580331b7a013c1f2854706623aac06e80710e0a1c0c7888ebf1e3606847338247056a082c3fcc7f90ba638da3fccd631bb600cc1318e511cf2072c6de804f01ba01c43818df10e0a1c44105822d1b0601f4049842908623a4463783f51b7e1034750433187ca151c6ed8d631cf2098c72881cb006636f40278f971cce0cc403b88130e0a091c3888f11056e0ad410585d31c6e07bc1168eaf1b0615f403e80d51d22024c214841718dd174e16a817886633e5c7338ddb07ca15dc6b18e7904c6) (q (ReplayFast.packedGroup 6 0x7ac60385b51e3541a660285850af13106017812b025a3c8c6068c010b0638041e3842f20d23062565c1dd181519de017844d0886304c2318c1107fe19dc0dd81c70662301a33bc05500ea3cd438285470b6a3c44603833103d615e64588deb180911360738463182101ae45d811d005e03840358acb188211342218463185d110e02a857903c210042d38442889b0154070802f0cee41cc65d804918e2074c0be844d0ea141ce07083fb1de119de2bc81e10802169c33b880c988300bc22f8cc703c231043828463010a30aa620c5790a1604ac2828509025a3ba4788817d148a3c8c65b8435080e3802565c06b117604740178c41159610cc2178cd1198a01240f0800d20c7408c3a8831708d602146164acb9882142c282845700d6038410988bb023a0d241aa824113060404565821320e22b5c831846b083d41c6204846b198d418e024802f08d631b4663904f83a6408c7e3c751062e0022620c50b0a0a115c0358213023a0d241aa824115c601540708433085e334402481e11fd20032035c0e111760474017806b0b0a074c7e38751062e413c83181d30b0a3f1c3a883170e9a1c4c0708213005e01c4003804f012610cc620504f80d622ec08e845f03a616147e38751062e0384017904f20c7015403850558d862bca827c34904260d54120834f075e18ac6544c41985a2b2e2358cc48c570e9c569406b917616dc0708213023a00bc1a483550482142c0958505025a01ac31581bb03e23c8c2c9818708b2413c5658435085e329c640805300e21c0c75f87ad19861ac4573c41d0bc52b2e1a485050da62b2a572c12713b2043c2748adc9597049c4ec8ac315ce2b2c0878add09ce1adc57086e315c92b2e561834f06a6310435b8ae50cd20c7c31c83111595413e282850b08b20d2409385090daa12e48278ac313b22b9c56e864b021e313a827c435194e330462182d9158d29b633d80748c5701ac109834906aa0904315904f14e918ae1a483550482142c0958505025a3c8c22c862b14d93dde2528adc94db084c63f8ca7038e4152315c21306920d3c0ee83af074e29b2035c21306920d54120907303ba29d483988bb0b6e0384109811d005e005c00c83530a1207ac3158c2120e201ac03e90750e0a1c44049843518d638847bb462b83ba0384831870708c611ac3e1800d18da10cc1ff847e80d741cc45d85b701c2084c08e802f184241c403e90750e0a1c44049843518d63ddc035862b1dfd41d60ee802f010901ae34e81dd05e201ac8315073a0e607ac634507391760384095812d066231a479186f707ea309c6538ef1886a3bc2838c34906aa0904285850508ae04040068433130541be0e88beca0db3c443b9506b97de01245f35065981a0fec8325069883a3e22833c46119a941966068c0f080a1184608506381c200bc038805118a5418663583fb18d9417e2f78074a0bb0c5c038805118b9416e0428bfea0b3093c06b8296a0ab10d4538504d8376142c2828509010a01c478a805508c2332a823c5ef001141161a7835307ea100465b8f659a32246c709c4cf0625047608e88bb869e1b7a458c8b1208a3052458c20f042631ca434c869049e092c64548698a1614142848c23049a3c522a4c12d0252121c068411d86920d54120850b025614140968549193e30244588c67042e22ec22b8459077200b40b7856118f6384c0dd811d02fa32643a485b500c23afc0d0812910d2118c2438c2501662092709c16f18f615a42b0888103863fec64e48bb98ce085c095812d20a210cc21a8c9b192e0ee4016816f0ac231ec1ed841917d607d40e088809163302464f834906aa0904285812b024e1414096816d1e46157c0168459192e06ec1dd84350b0600f464c88b110b202244518e010f562fac386904691470fec5f5454986920d54120850b02560d3c282812d0a9241347b28273117641540b68f23005a11641dd88a3180e2ffc6068c0f00b2384c1fd8bde9147084c82d88a2a0ab0d3c1a48355048215247b28273209a142c0958505025a41641099055114600b41dc845920b7414421a8c81049630a282ccc0717fe30141258211114541561a483550482413410988b691771524095812d20aa084c45d90568abf04ac096855ea0ab06ec82c4f65a09a0d241aa82410a92142c282846308ae3d940dd905520b3301c0de81c9180a3edc6095055825604b41099051085e10cc7918c85037a00327b2c46b08c604ac096905504264144217843307723c8c6428cc5005a00342da80610ac205f41ed874907ea3d9282ac463025604b482a8c050422414421783b920af22dc016505588c604ac096816d1e4600b42178924a0a73d0c03a455f832a05b42af802ca0a304ac09688af116200b2217d051086610bc6065051982210d465c504fa09e06f40e98be8a09f31940e38be6a09b0d241aa82410a9204ac0968c1519124134016816d0ac231cc10781bd1102413c65e811d199216d460a816d18e6083c093884b0076158482888af07b6022c1fa8f3517ed414660a816d18e6083c285850508ae121c231882501ae30c208ec50b0a0a414408e83daa0a3103c0fa504f86920d541208c8902da31cc0de8c15041e142c28283c10d5a11643a488af1d7e10c4669904f08be3322827c5b500c2413a826c34906aa09042a48c89182a142c28283b90776) (ReplayFast.packedGroup 6 0x3264801880d087d228e25a8c3d05b6328a3fac40917d51e9e28585050e1d05f664d8111193a3024285850507720eec64b8453080610c420f89148223142c0958505025a04440be802d07721e9c64d845318120ee464b843112491e9e096812b022205f4016811d00d60eec64c83b9192e15b42c6835506920d3c2828353083a110c21786b50da23294649861504761bdc4518c7b06221e9617d88f282fb044408e806b0b1a0d541a4850502da15bc11d817d083a1854396c42f0da105f61a4835502da08ec2b7811100d61634604850b0a0a326c0be870f88a6185a0bec16d18ce00ec0b78c7b0692049c1a9841b187a19fc25a8ca305da0b6c42888a9011205f444481bf192505f60b78c7b037605f45f546ef8cb61b4208ec12b025a3fca088cbeb0222047464b8c0900d61bbc64d80e3080a1c3c20a8c9900aa188a394c5b708d91c3e5f5806b02221bbc1a7870f0c4a1b7a387c50b0b6e16ec23646ef8376163420e85e7192616f40e58c7a8cef1eac38680088223047464b802f18120d541a786770b4216dc2de85bb04ea32645f58111114d19de08e8c97005e01ac2c68c09024e30f445d85f30c4a0fd420a841d1932326c6f68beb0096015407184310c2e01d40c581830e0a2a144e78ee9021e0f12221c58d15cd0476035804918ce2fac221841b023a22ec312c017003216341a985090c0717cc2f18e210bcd05f60be8c990b6a0ffc79a45d788360d242828445085e1b4430c417d80a6206c3ff8c5709763294082857906021cb408f411d987a2fac2de85bb0b7231ec3128c98822304b409480d301aa0344612406b823a01ac0888c970092319c5f5817d0887075c649417d823a01ac64f8c090222325c0248c67042e2fac017817d0e9a1d4438983170bae32742218c9b0866038c2048093000e01d2221cc9d18ce05f43a8831717d6160c64c84010885175e0248c67193e30240be8751062e30f45f5802f06920d5412086030b06175c64c85bd0b7231ec312cca50dde315a301c41b1812327c6338217187a0d241aa82410a1614141a9845719361fbc21984b519460bb416d8ac28baf106c6338c9f042e30f41a4850506a610bc36a8ca305da0b6c3618ac88b07118462b8c2501aa15e2221cfc702f904460358c09193e04741a483550482142c28283c10b0610d422c8443042e319c61e8beb078200bc09385050a1204443018e010f561c3431281930b3a328c25c84a5140e02242eb462597d600bc0dd80088c070d541a78353080e0fec2028c9d1932326c692845f0ffe11840f58ef91942329418c8c25192631ec12a82fb160104465f5834906a6061c088840707f6327464c85bb0c060ba2088c2cf187a2fac0178e010f4e1eac777870d0bae0224088810518ad175e039854f80a2315a221c5050a160f0422c806b1812327c21a8583023a00bc1a483550482110c5f5854f1926175c561818714e2078c0e58c9d18f616f43018ad71c021eac3868415083a326464d805501c601ca301c3f51f11175e61e812713b22b940878ad715ba101c1fd84d9193a206c64c454f987a0f042828509194612e47bb44438782012c08e406b80d6110c5fb449381623df2221c06b06920d54120811d088632f460a802f01c2153c66d81e1080e175c3018cc908d6338c2d18f870925180e20385f183c2412a2ebc06b06920d54120811d088632f40178c150a9e336c20381e101c230c440687050e060c5c7748ebf0fe238ac7188cd319121e1467185d708be3cd466445d78b4a169c6738cc9099e104448d454f997a03842c2854f07f610146648cd308be11846718c3118c201f4127804f0e5215e22c2c1dd195d153e65e854f18e6164c62585850e0a1c0c3848ee91d7e37c46fa83c719ca175c2f88cc91b7e32240f585bd03263f5c1678caf065b0bc41d3832c8be3164c2dd86b7082a1ffc2f4807f03d632243d68cae8baf0144630458581c216122a7c1d30d5a1d4418b8009010a0fec202854e888730540178049116231cc5fb8c4b03a60384221858598c215e602880708a9f30c4664849388c2334a221c1d30e0a3c442e98cae88430d24093835313b22b7408782e515850f2e03e80d7012501ae1a483550482047445d806b17be084c017850b0a0a0f2c22b8bf3086603944c18101084241ac5f7858508862b5c235854f17e21d341fe87f517ea180c3f784b50d862fea221c585083610345fa8bf103aa169c7ea8f1302f91086109843301ca160c21083f50bad108656b846b07ee2fc21e5c06b06920d54120811d11762f4c5ef8213005e142c09081270a0a04a423a844307820ec42c1843508b222b44ec8a2f0a8a118c5708be10a72145c29f807d01ae1f74049870f0e26117c3d28bf1079615e437684930f2217c42104443823a22ec0358bdf005e41ac0b2854f08be2fc41d9857908c62f8403e84428af3016c2318be08a9f16143128bec88872f8c3a486ed020a2f92217c58f0a9d01ae45d806b0886303c08e802f025604b422f8c1101ce15e47918c0d085e160c20285d78bae38022bcc06b0886303c45d811d005e30142c281d30af21d4418b846b20b5110e03588bb023a00bc1a483550482141433b8bff01b6110c60985b7159631041fd8c0d00922d3445886b70daa415460c4c41805e036c2218c1300aa01d438287031dd23c4475f90691882))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc2048c0e10062078440f87111e222764610807d009e093c04888a1114a2acc08586f0903f038401887050ee615e482c8c1e8f9f038401881e10a1614142848a4520461d4418b857918b517c6226800907ea012c0358bdf17f22f9c2d1820f0afe0754811874d1e221dd43f690590b9e2f842308bf107f22fbc2cb844507ae12d43548bfa889b0024025835502560d3c0968f23089a2f7c5fc8bef07f22fc42308be104f2035c12785f1037607247ff8be88be304b4095816d077600b40938a81132227b40c18abf011e121c58f4481811e25f2226c12d02563c8c0258355069e07842038401181a32fc65b80e10b46118413c8c2900fa013c78c9045190110ae38280708013012c44f81e100121204215803101c211343e7904b0be11f3e226889f00960024240842b025a04ac79181e106aa0d3c2308ef911461c0c18b8ebf00f21fc4208881f1866013c3da8c8b0b92246c25d87ce903f1e1458b824f18511f3e6198c4d18c61ed40828c8b023e0bc477f4677809e014460f45f1806204b40958f2303c2332c65b90470f09113644f804b0012120421580e1006204b40958f2300d616640b681e10be6113447983b10afa118c22f8c2b00fa013c40687050e063ba43888ebf0e2a0f2470087b5017a10a464182470c2e170c0da820b03060604048802d188a0434087881f0de1113644f804b0012120421580e1186d10ae096812b1e46012c606842b089a305a215c12d02563c8c60680370afa012c0f085a30f0a10ac3f58c0f1be23fc2226c03708be303c22685f08a87165c453444d889a260a240c0090096227c0f0806b090200c40708543139a0d241aa823b024e117c2088ae5140a2b6c04784871731150e2d3805515ce01d418b87f10ba238bc2bb857b18d631dc20b84450a0f12d41eb448180960784602857f006a10ac60785a700aa141a215c04b03c2117c60b85a3115a1742004c04b113e07840358121188200245ea8c111dde3d941f08c050afe00d43fa87050e0e0c5c77487c30fe217442d185a5182e223c2678e2d081a11ac606848108fe04041e4851108561f3c4dd40098096227c00486770a161414096812b00123c8c229806b0b3205b444f804b188207841dd802d0a8617cc30b8183140e25e22a1c04b113e3104004812d025605b41dd802d0a161414791845303c201ac7b98cbf1ef6168c2a185d10d3a15ec6608c5312f2057c0ae8aab0dd22a62629c599030e060c30b856b0ac619b427484d907e50026025889f1eee012c44f8c41186e27341a48355047607842e5800d18a631d42d18f8718d610340044c538096003444f8c41186e27340f088a30e0a3ba47158c6b081a281c4d949cd83c2142c2828509148a201c448c05118b519de0188c4103c204ac0968f230cee22368258cb68cef00c433b8cc50b4e01546754677806219dc71540098062049c0048c3918a607ec3818051020a22444468a6f139a021c3764f7b8062411a7b9c03103c2411c3c28f7319a93dde018904e9ed3362c30e4f6583c23bbc1dd812b025a05b42cc8f23005a30340178c010fea1c1418b8ee90fe20f1c3c28e2f1832305c2d285a90be6306c60386391e8d3bbe095812d181e2f5c2d380551e46303401b8ceba0be38ba620c0e701c2304261bc0310be12f5e6028c0f15cf01547f44ae588c210440258355069e0d4c13c898313163d94434498381b603845ff489f95ca227c025898317de2f7c5738fcd17e52b9e208846117f20d541a78be104f2093c58b4ae58096227c5fc8bdf17e228bc5f08ac315c30d24093834f025203d42a28ac9875e058a561c50b08d928be03e80d70b01281e2358100913f01ac2f98bdf13062fbc01e857d00960d541a485051f9a2fcc22f8bf10b4e281c71787ed1dd23c441e48e0113b2128c2148be702da166430b86130da228bc35985bf1b1618e43368ed1113d28be5fe86a300b7118c7bd805b17c1281e0ef8bec93b30754811498397be012c095812d1e462f9c0ea90231e221fb44c186af17d9260e096812b1e462f9c0ea85d491e7117c65b48ad8fe20c5c3fa48a7888a01ea451c03100111fd682187f4911f078460d8c79100e3f7402a804f19d6333c2358c368feb000400480e71821160e2c185c30b7e323a2c1cceb0b8e322a246c5f31e8d083664b8c9b02fb165c10641118be61b7a025c111193a012c3fa8bea8097044464e817d1022012c0178c0900d612341fa8beb080e10242008c9719363264024844518ce0f5c451817f0ea20c5c2c1448d822232740be802f18122fac004848d192520462be857f192e012463347a7831608ea246c3170fe21c147888ee9091a325c2be8e2b19363e6c2d185a71942117c64c448d8092319c6d08c3c809705f403585970b32012a0bec17d022201ac096812b091a1e9c01647f583c6324a246c06b02fa085464b8111193a30241aa834902da08ec246840717d5123664e816d18ce05bc63d81c3024e07d44478881109202240478823091a224a3d3cc9d042a325c1dd8c990afa302401e8beb1926078c3578810887f04ac09685711ed108562cb8417041b11141ed417d822232745eb8c0900d60d540958121069204b464d817d005a05b40b785610ade08ec6338c7b007615fc2d481c30f4e1fd42e887ed0fd61fc47888ebf062e37ac0bf8215041a228c759840d17d6) (ReplayFast.packedGroup 6 0x31042a485bb0776142c282897d180e014c503870708a6186c03a87031d7e1e2460b8ab3882a060a535c0751e861e22503c97d00f630442028707181925f64be83bb0a9216ec38383f50062012c03d8c410a1614142298183140e0f8c642840519010f8e02983e30f11281e66a8405197d060e035858d06aa04ac1a4812d0be6185c2f3823b030605b4016497d809601ec62085490b7601ac2c683bb0a160d5409583490a0a04b4383845312fa17cc30b8613047605b4016857503063dbc4d4c6510da125f601885bb12fa014c03a87050e063ba475f8789197e31341e38ce9082a10ba4becc85190210c48058000904b3b8476e47078a9204ac0968f230baf16ec0f883328a9301ec004804b06aa04ac1a4812d18262fd46688c8701c2071c2a48cdd0bae32ec791823b18e207d41078a0712e1175e2a48cdd00a6071c07080310862101403a87050e063ba475f8e010a8e1f64412454980a6071c0708031025604b412687890eb21d743ba8317052e01d4107840518e23c8c65d450788c230ba03dc04b001215245fa850706aa01ec1a7846104f2175c6098c2f00fa3374127804f01c200c405e8f850e0e02122ebc1bb038e3ffc6434507801215245fa804b182601ec035812b025a331c2838cdd198e16b45fa80e1006232ec1fd80551e65141e2cb8f23088a175c20b85068baf3124638805501c200c41378cde8a93175c03d850b0a9216ec23945498bae0d5403d83490a9208ec035858d12fa29aa4c1cc071916320c5178c2292fb05b4095812d0776104c01681830bcd1fd665483fb194d1a8e39686128c5716341a485050bce17ac2b186b70da2184a30dc031006e30322ebc12d06920d542a4823b00f60d3c09480f501a21a8c13a454980d6163403d804b06aa0d3c2eb861b0c56120c4be80e11306303460b84610a9200dc607827500aa0fec2d685bd1e96179c3db81bb0e1a1fd24bec07b00d6175c30d862b0906012c1aa834f12fa09d413c8ab301ea118437b89a920ca4184107898493533b544d4497d86920d3c1d7897c95670d241a783ae94d7142c23949d9838e27360ee8c7e92fb18ac025848711e326444d588c985062612315c06b0692141430c862b0da1231e6668ce90d1e30d2456c5ad1e69229e4528c0b1952329c63480550b1636f2452c1d311470774634462b883a01ac2c686170ac610ba2ebc58d088a185c2b185d68c3701ec5fc8bdf00d6012c1aa834f0c56186430d8be904ea16bc2a48be100fa035c02c8f19114307145f6461b809601ec035858d17be18ac30c86150ac6120c2f38bdf009607ac30d462b97f216341aa834f0c3618ac13a858d0c562fa41268bed06920d3c1d783a7162118ae1a483530b7a07ac2f28d250cba0ba230dcbe7041e2fb41a4834f075e18aa048cec1034101ee30d807b01211cb61a485050e59227e01a8031180901ee03585f30b1a01ec30a85b706920d3c28284830bc61b4435886dc8a87074c356409180d6186c2a180090096304c5fa8cbb00620384447809118e21ab42c58751062e1e946de880d00aa22823d2c3fb113d02465fa85f30b3202443d28055009e2286663882588d630ba3d2c59900f610a44478543197601d43828ee91c02151c22f8f35198d186e03585f30012012c1aa834904761664048861b0f4a2094609489f88be331a412c12d02563c8c65d845f198e0ec4412888f83ba32b2412c0e10062015403a87030e2a37c43828463185e3cd47ca807d0176154c378811918bd1e9603585b70e261ad42214713869e1b72351c41d0ded186e025800900d617cc1a48355047616640488bf50b6e16640b685f3069e0d4c2848443083a1ad42f386f717fa2fb41888e210f4a2fa2048c12d02563c8c0b68349069e0d4c28483f508be0f2c5fa85b70bce178c37b86b51c422fa45f68311075e02445fe43cb87ea05b41a4834f06a614241e583fb198e16dc2f385e30dee1ad47108c8319520c441d78091199d0f2e1fa816d06920d3c1a98509197616dc2f385e30dee1ad47108c81194e0c441d78cc301230bec1d388f0801301ac1aa812b069204b40048091079617c4791823b0a8517c622f844d080e1004479444d97e20fe45f743cb80d602442f9800907ea012c1aa812b06920d4c284812d0b9e0ee42cb8f23047611345ef8be717e6083c01d81d520460ff4072874d17e21c4c2e0846b1c5a2f8408084cf07962094214857507ae186c32a8642889b04b409580090b9e3c8c048804b03c210242008c111ef200348318cc481230024095812d0122113479185cf8b9e101c2048cb88b9f2fcc2018bee889b024400483f5009611345ef8bf917ce2fcc2d1820f0afe075481183fd01ca1d347888bf10eea1fb414b85cf049a2fa448d84cf0d462ff2226c1e1081231046088f79001a408c82e8750812300241fa804b00d60d541a4844d047617c42038401012230146068c0f006a165c22283d708c2300425a898317fe3064027826e812307841a48353006203843e7809118ea32fc10790230b2e11141eb8751189a12d418b8ce905da413440fc2db14d5024623081e1012231ac40f8c28812311840f0834906a6165c22283d7096a0bb40488c39183a207e107902320da4162048c355069e118413c80e1006207840938091041e308403e804f049e27b40478af50856023c08588c71192)) (q (ReplayFast.packedGroup 6 0x11d40038be507662f7c03e8bd301ae01342a28be3020a00e43798121024e04a40b4816b109a232c4358131026614e429f81410f161f72343c3e1016201a4003454d8be60d3c1a9858d1ede3d1c343831289e716342f34263841e3fb45f340d78a9a098c06b80db17bd098e2a680d3000e1dc45ef8bff188201940318c0f180e300c0e38c0b09e61d6c3ae8df5062e302c0268127025215140b183a51802098c01982d900ee30641fa83fb1f5230323b8c54d01c22f842a680e101ca2b845f945d788c62fe22a6cc090a9a309406a8bea8a9b2fac0718ae119351086609820f18e101460288c0c8797142c2828509181e083c5224183985e092c643407b98ca092c6104073935a258c047898080a3083c635404b86aa0d3c096812901a211ac13a400987c22b0a003c07b000e2fcc0288cc500aa0f440258c41182200242eb850b08da11bc039867b190a0cc421081bb03060032039c07b00a2001c6628bf3009600242eb806b06aa04ac1a4812d07ea0fec0bc8cb91e4608ea003c06b0096002403d80510bae1634285835502560d240968007085201cc62083d108da11bc2f987b304763c8c1e584210a9a10c465b8727990219ee0e38fc48a9b303c7ec8c0687a304ac096889f1e46186a039c0070852012c004807b00a2175c035850b06aa04ac1a4812d17be10c45f78f2304761532003c06b0096002403d80510bae142c0958505025a01cc5ef8bf101ca0f445f38f2308a62fbc56187b30416001a210c1eb0661001e1fb803d08fe188c3e080070e22024a1e8c07300a201ec285846d06920d540ba823b17be012c107806b001201ec02885d70b1a04ac09685f30b6e1ecc30a8ded0ee20ee41e983d120ad0f4e0f885e682f316341e9407380d6012c004807b00a2175c2c6835502560d24096807307ea0ffc2028cb71e4608ec0bc8ccb07a717cc2db872d0c2905e6285861f08d901ce025807b188201440398c0f15960154095812d02f23014791861b181a0f1603a87051dd23d4c700417980aa00d438740738096002403d80510bae01ac28583550692141401883c502ea074c383823b00e6114c65b87b3200632fa039c07b00e6012c1e2834906aa05d411d8c4100a205e48288ad707a6108433d8c4482f30ee41a4835502ea08ec095812d20ae0d241aa81750476012c0e9803100f63104028812707a20f544eb8ad90cf6311408780010e9605e233dc1d3006201540c143c5809601ec00480510bae01ac28583550692141428483c5047629144518055006231042c6900300ea31d438185f30f6637c43b943c580e600c4025807b1882002402885d70a1604ac282812d1e46114c1e2867b037607ac64180530e1f402c03a467b825a04ac0b681270cf629c454d89cf112a00b40c58c45150a043c2748aa08cf7077465443c580f6012c6208f3700aa01ec096812b1e4600c40258c41001201442eb83c503ba01d43828ee90e1e07ac33d470f8a1601ec282845300a225dc080850b1b7e3d2c2a3846d1c020cc4640467b9b7e3d2c7808c80878b0154096812b1e4600c46538fe71dd21c9a039c04b00f601ac00480510bae083c039870f18d101ce03987031be23afc382804b041e082c018807b00d6002402885d70b1a077433d83c520061c3c63a85f30f661dce30a8ded0ee236fc6324771877216dc09583490a0a04b40b78f47005a0f444d485e28e1f082c285812b0a0a04b479184530a9b1ecc23643c59dd2083c105850b0256049c282812d18da3c8c2298cb70f660ec47008ccb0a9a1e2464181eb188a273c04383c48cf7014433d407380a201cc33dc055112101ce025803100f6310403945d78a1604ac0938505025a304c5fa8cd1198e00c462083ff0766015438785d7041e31c47918453083e32ec5018913010e31247f383c59dd21bc408683c48baf304c5fa8cd1198e3104387805507fe00c4285812b024e141409685d718e205b47918453083e32ec5018ad7122a00b40c58c49168a043c039867b0789175e02a83ff0062175a387c05507fe00c4095812d086232ec7918c710baf074c0c1cf531b79014603d80090096060c2eb8bf500a2304c096812b1e4631c410781d3077605bc0168c49188200bc62f85790e0a3c442e98cac80a3012c004807b0bae33445fa8c41182604b409583bb030605bc016802f19761014218805118bd1c1e20288250a85175e096812b0776060c0b7802d00f601ac1aa834906a614242c688bb0be63d1c2eb81eb0476185c30a8ded07a23b9c48d86850ca2190a2ebc58d077617cc7a385c90a1614141a985090f460ccc7b7868708a6190c328861280a3014423f900900e515261a783530ffe0c4a0c1c07b00960d54095834f025a15244be8bdf17e62fa407289d9030609d45fc824d0b5e175c7918be70076083c14b87730ee23c443fb82451bd5175e5f48bf317be142c1a7850506a6114c5f784310ffe2ff418c8be506022c020c1c5d707ea01ec2a485bb0776060c3838dec8baf01ec2a485bb0776142c0958505025a281c2eb8f2308a62aca2ebc06b0a92281c2f9807b0b1a142c1aa83490a0a08ec2eb870e940f25f45f4807b17be1524025835502560d241a7812d04ea2fe41268a071e46103c11d8be7041e2ada503cbf317be142c282845317de10c458f49d992fa2fa4450804a92fb012c4ec804b00f6) (ReplayFast.packedGroup 6 0x68c64483ef199215e407381c71f5d0fbe0268579034632240838c15008a11d428581270a0a04b40328bf71862318406e83ef197a114401b80ad045a327c12581c700ea1c0c75f8603033d0fbe630806518622fdc0268579034632240838c1508ea0d541a78129081e11741168c9f04e6092c0e38a2314f60fbc53e811b1029103e61880dd18c215e40d18c89081e336c2d4880b195d103e6308c3119120d541a78353081e07bc64f8273195e0c3c12582f915fd15e60d18c89020e305402283f50c6601345fb83ff081210146648cdb197a31840328fa91862312c06e80330d0206ec2bc80b5195d1a062c9834906a619e617481968c67041c60a804502da04ac0968f23005a0eec65e83f71991068e23a850b0346018c319445d808a142c0938505025a02b47d084508867078c00041a3820e3054022816d08ea142c095812d005a0eec2378107182a04b402284750a0a142c0958f2308a2059e0768f56820f11d404181671862068c21981071912018c03581e904cd10ce0d18bf708ea142c282808308ae0fd42028c6f1979041e5fb855103462fdc0718167186211d428585050106115c095812d0866336c083806b1e4607bc5068cbc820f014c0cd8065020d10ce5fb80e30062014c03a87051dd2068c23a850b0a0a020c22b8e2b197a31bc274901a83472fdc01880e302ce2f6c0908c730346336c20481db0afe10cc644805308ba01d440388128867059c6188083025a04a4031806b04ca2022133c26500c62a3c21941a382ce30c404181a3191235bc0318006834731cc1338cbd03460d54041834904862fdc0e08678834716441dc8bf708ea142c282808308ae0d4c28483f507fe068c1ed87ef19923adc00880170b761ffc25a8e1a8cf32fdc02985910062038c0b38c3108ea142c282808308ae049c03a87031be219e41ed8073002203cc0354679881e36fc664426797ee00c40718167186210143838edd193e1eac6b7870d1912014c0e0807482cf2fdc05884750a16020c0b38267000e18ce033846e84cf02c423a850b08e232bc0b3803101b201f404181a304ce06ec0f481ed101a31cc66d87051e223684625426784ce013c1318cc918c20ecc75841679912059c2a8c1cb195d059e644804f01b201f404185d719c6068c4068f4302cd068e23a850b0a0a115c1fa83ff081210146648cdb197a164480087ef002238b426b8ee682cf01f40278c8918c2059c018880d0e0a180c0d185510de20414625460385f232ba2ebc2550b5e37fa05cc1670e2a3afc0d0819f0172154408b86ec8ba7070420485a91fbd1536125898c892732240e78cda89130ffc83844338a16098c236442d8b9e33ac65c43e9993633543c48c84852f32742008c9884c7019c7ff42618ece1e6a107c98712cd06e60dc820f01aa03645f9420f97be037460841b997c22ffc0718c2c835f049c09481628263142c238411397ae304a083cc8918c233246578cd30b6a0ffc405405b800e016c5f0806317d22f945f682f917be2fac0838bf704260d241aa824106a60d3c18780d712fe03d45ef8bf70426142c2828bf308ae04c2083c00700b62f840328bf100c62fa42da80d7009a044c5f6810702d72fa45f58bf9049a0982089cbe911422faa083c107000e04cc1fa841d0225050612681b90f1104ce2c6801f00420d4c28485b70c05044e5f98107000e016c5f08be500c62fa40328bf117be035c02687d517fa16e435a8b4d0c462fba083c00700b62f840328bf100c62fa42da8be517be2fac06b801f17ea0724083824d17f2044c5f983fd0faa3e1c5fe8bef0b7e04cc2f987d717f615ec79e413382262fcc5f58bdf0a160d541a4850504822fdc22b8213026310cc5714113800e016c5f0806317d22fac06b8bdf020e09342eb410797c2018c5f58bf503f2018c5f481c9009a01945f885b503421d643ba810717ee0044131829680b72fac003805b17e2019c1a780b106aa09cc5f4824b02622f945f4834f06a62fb418781c505f229e2007c00f022504c602d8bf103762fac003806717d22f7c03e80d7009a2fb41258be505f21caa083c213052d016e058850b07c211bc08381bb0d0e2fac098824f17f20ecc5ef807d000e00441aa834906a604cc0f58bed17ea016c2cf8215082e3ea412082e90331016e1f08bef089a1abc02d4133800e2f945ef8beb009a2f9c5f1803b041e05940dd81050dda1d242e98bec820f2fac0038be507662f7c03e8bd301ae01341aa81210692049c094816b04762f9c0b2820f007604cc23a906f0a8a05045398971139628845f785390a2e14fc35687dd0e92121c3768a71020e10b43c8416b87c202c4285846f0d0e2fac098824f17f2091c750816b17ea0bc40038be507c22f7c06b802102822fbc2268ef117ee17cc2cc8f470c661a4c3408bfc82d7001c008802106aa0d247db854d048105065ef8beb000e00441aa834906a6085420b8fa904822fdc5f18bfb04263e845f382ed20de207a098c00701ae2f7c3438be5026206bc099804d02d60502131c20b04c505ae5f283b300fa01342448487017a1c5c0b583e90de204145f143e9807600f45f38c6f17dd05ae1f0855302ca19e45f38c6f0dee05a62268bf482830ecc03e812917c6041401c80bd0e2e3e1437887b10aa62084414811b07d104ce1f0849282630f84058850b08de))) (q (q (ReplayFast.packedGroup 6 0x58c657830f18c21b4c0e582f916d201cc54689a113ee3b341548ada80e701dc65780b5189500f601d801100420d3c1a98bf7080e0fec01b8cdb199216ec3018c8918c200f463981c1085e32bc1878ce505f20b8c34e86a10bc6339c2ae8752807b00ec63080210022180c6448065186216ec026803d193e32bc035c1c704960be40428f43033d00f62c981ef0bcd00ee0d18cdb007632f426d8091182a068c66d806b08ba00ec65e816504ca30c403e857d007a0ec4282850b08b20d541a4812717ee035403989631066090c0c58c4b1336043c08583c9009e3b22132c0ef19a604b4094826482cb00ec65e845d012201ac0d18cdb01de334c096812902ca099623080d1199209942d383f9191201842a881cf17ed059601d8cbd0346336c618816509b7101c5fb416588ba024460a812b025a20d4086c0d517ed00ee5fb81a319b604b40958f2318e60ee401d802d02de32240e185a908ba024403580ef19a6014c0868c3108c233242008550821b04b409583b9007600b40b78c8908ba024460a81a319b603bc6698355069e02c406a88350802332422f8ce304fa0954413403b81223054096812b1e4631cc01d81a319b603bc6698bf71896136c1ea810d1992118461880d5009e076c65780710e963682086c1a319b6076c0488c150076059422e806b024e0ecc2d3840100aa1544618807d01aa20344b189af0e0a04343784551825a04a4068824704ca3d2c5a58c8889b71174077855f19a5117622e809181de334c07d81a319b603bc6698447197a15f426d8cc908be338c048802f008a2fdc639840703b6154470084290abf151424745518b4603bc66984471d8632f2048c1a319b603bc66984db1992117c67185a30776111c65e857d0256049c09680a50c0600b4230820b191205b46188c7300b2095402181c30121136e0d18cdb01de334c2238cbd0afa049c09684db0aa2157c2148579014a082c1168c73008640143d586fb1bd6076c5fb45798aa203bc6698447197a15f401780451c022fdc63987ab00aa076c7f2455f8b4e03bc6698447197a15f4093812d014e02ac017804504162fdc639805503b637ac25c8748888f011c223455188022fda223c4471ead136e0d18cdb01de334c2a88447197a0fe40778cd30aa2111c65e84290346336c5fb857d0b4e00dc26d8e008aa30d541a48127025a029c05580450479136e02a87a1097337c4803445d80d60a6607780ff19a5068e5fb80ef19a6068c7d68cbd025200dc22e82991912014c25c84db19920fec2da8dbf144a3cd43db80d30ebe068412380b31ec630c226dcc89097203bc669835502560d241a78353025a0eec230845f0b7630c4671827d04aa220c01680451f1231cc6258ce505da0b6c53b44b9838e070464f8c73008a08b42af429988ba03bc66981a31f5a32f41aa8349069e14141a985090b7a06d414c83bb1df2180c07e80450bce31cc625858f19ca0bb425c82db094a2d1c4ce806f150d0a6622e80ef19a6068c7d68cbd19920a641fd8c9f0b0a2a7222ec0ef19a6068c7d68cbd006e06ec22e8c9f1896136c639858b195e01043a487511be20c5c0428c3108c2118c6648ce300aa403226dc1bb01de334c7d68cbd006e04ac096816d008a07ac0168c890776014c66483fb1f4911760dd80ef19a63eb465e81ed03de32246398caf00a611443a487511d7e0c5c3d68ce7006e01dc1fd87ff199111462c580411895068e0778cd3182a01ac0d18cc908c2117c6188ce300fa2fdc06a804f08a206ec0f685d7191111460778cd30b763c14035850b0a0a0ccc2f5845901fe03bc66983d189b6123a0d1c0ef19a601ac60a812d02520f8414c8c8900c216d40d18dbf0f6e03fc3af870d07a2068412380d1186220345fb43d18aa22fda0d1c06b07c20a646448061182a2fdc1e883fb197a16440d142998a1635bc7d58472834704b40958f230252068c06980d518623bdc06841a398e607041a48353195e0b9403887050e063c4475f85fd0f5a339467386b30c7212d4336410785324012077ccaf08a20ee40838c15008e15e43018c8917ee11740778c31009e03740d18c73006a318462580b500e1180e095812d02de019c016445188a215e6077850b08ea11ba228c1a318e632f42c5845101a62fdc202845d18960454657445d837603bc0d18c7308ea142c0e981c1193e3224033840e88a311d4282850b08a232f40778c31034631cc0838c1506aa0d241f78f57041608f40088bf701ba1014027829d03760704644840f951e11c214ec58b00863d046f540ef834631cc0838c1508ea04b4094840f193e03bc1f7820b08ba019414e80d1197a091c13482650086162c6718c890b5e2fdc0e08053012302446f5445d820e30542078c9f01de068c639847508ba2fdc0318c89038233245fb83ff18c2377c657445d8a1604b409480d104d211b214ec107182a011c1dc8475081e327c07783ef034631cc095812d02520194068802d023a099414e8c890666336c0e1889c881f068c0838c1508ea0d541a4827f047a03b41f7c50b024e141409680ab014a011c22841a3820e305423a850b0256049c282812d02da01140d18c890af20fbc791802d197a11441dd8f57015a3324069822d193e2fdc01b867a87df0fbc23a850b08de041c60a8045024e04b42078c9f01de08b4052440f97ee) (ReplayFast.packedGroup 6 0x1d7418b80750232095453481a300a2101c21041a3993a101c64b41938b5e1e240d0818384aa3092024c00700ce07e40244131990e322c3c28c80823330bc2038c288093001c03280d7007a012464e8183193604c42048118830730240038065184a019c63d804d007a00ec0c18f2708be32820c1c3f5080e325c08bc44518dd0126003806500ce035c01e8049030621a408b811980ca0fb422f810112e9045e434840908be32141258c2c80930d3c003806506aa019c1398a80807b00ec01e8117009206ec02d8beb17ea017c0ea8be6822f012408b81e303c2324a08bc88f193903be35a85e88123260c63d40498376012402f805b012216f407740f786aa0d3c0318279036503be07789cd18f503be0e381cb192502460dd858d0a1602447b785e908861054236409189e213ca02fc04501dd01260248beb20de2f9a024c049114a319a024c1d703a6324a01ec03b0376142c1a4850506a6017c07b8599007a08bc02280490326114c17480910232099c08b409181221adc5a4411983462fd45f481cd17d9045e285805f01ee06ec01e8011081d043661781e3184d03de02f81bb0a160214133810d17da046407b8bf4821b017c0dd808504ce142c08680f704dd043602f81bb010a099c285811701ef043420a846e810b0c645f38be9037e2fb202fc0ff037608c45f28be3020a03dc5fa858d083a179c19980850bd604342d085b917f62fc434e8be900be18d45fe40f78462049c5f681bb0a1604640e686af007a08bc0228be900222f7c07b8a8f04ca13c4271891b08e5099657889bf01122872118c1bb0532166401e822f008a0044024819303760acc12382b906920d4c1748333034603dc5478231195a329c6058cb1184e101c06a807d009e1ff46548411054d08c60f18c13185e337406a807d009e08c41fa84110ffa331a118c50b046211ca0d1c1a304c90cce20e86b70bd50a660dd8299083a043418cc31903ae072c632431998fe07046344299822e09be65681db18d1045e0f1811684cb32b40e78c7e846306ec1a7835303c6072c64385c90f46019c70983f283df331c1fd8cba8347078c0e58c8682cb41845f3411983b2078c5f3411797ea075c638410d8b7a13ca077c5990472065205cc4491ead02462c68616810b16347fc407f8692141430c86170b2a1b42039c12b025a15b42b7802c807b08bc7f6403b81de334c01d803d083a336a01ecbf7007603bc669803d0822332201ec0850b4e015401e8cbd006e00ec1fa823100aa00f425c8cbc807b03bc6698417007703bc669803b002200f465e807300fe32240488c3100ca33245fb8c610802336c7d685911f52305433f8c4b19ca02e401884a3020a31cc0e080fd8b120b6c25b40918122318205cc5911f5a0d241a9867906aa0d241a981ef04820ba46e24091807a32f401d801101de334c0488bf7006a00c46398c150b3e1f8a048c03d197a03bc669809101a6111c0868c14812303bc669803d197a03f42238c1500fa045c0dd80b100fe322401d804d17ee01a408c8703012202e208cc03b009a01c207ec117037601fc644803d197a00ec026801101de334c5fb80fd182a01f407f8c9f049602e41ee40fd9f5a1f8c07e859f03e9045e5fb803d197a03bc669811701a603542238c14822f01fc01d80b100d200f465e8117092616ec199411780fe00ec0588069191203bc6698355069e045c08c897308be09f208cc0ef19a6024612a8090822f0a64058807f191200f465e803b002203bc669835506920d3c64f8273038e092c4b980fb04823e844588a6880ff01cc01e8cbd007601340778cd300c6019c6188cc917ee100466d8fad0b2216f47d48c151896339401880d50bce07b40f58c9f04de31ca039c03d197a00ec00880ef19a60d541a4812900fe2fdc039806300ce30c46648c61022e034c07f80fb193e090460a8031101a01f438287031be205940d38119146a28b4141815d149905965378fa1116104661d9804d02321bc42a98f34823304647ca4117807601cc0338cc9076631840318c3117ee01fc01e8cbd009a03bc6698129088e305401880d5101a01f44b5883312ea1c140d586f1022e2682039cbf7007a32f401d80ef19a632240d18c3101ea01942238c15006201cc0b241a398c202c46448bf700fe00ec02680ef19a601a40d180d301fe03ec64f8c15049600c4406807d01721c0a0d1cbf700fe00f465e803b009a03bc6698447182a3c9c048c45f19c501fe5fb81bb007a32f40778cd3069e0d4c284808519b616447fd85bd0b7616e46448cc900fe0c642698c6109820c045b3408583c632ba01ec085193e2fdc2c2803b01222fdc01b8085193e018c61880db00ce332401e804d00220d541a48127025a01d43828ee91e22068c2a385a71c02336c21486f718e608f46f580ad1161068e01d809100ce33240318c31007a021464f8ff717ed0246042803b012205960778cd315c201a2048c085193e32245fb81c7006e00f401d804d01de334c1aa834f00ca30c41398c610496036c03a898b0e0603ec05c807d182902165fb8caf010a322404881e303ae336c37b8c72812300ec01b80ef19a600f407f83c1009a00440938505025a01dc3828f110a8a123c81a80a508a208b46394085806e00f4039c19b01de334c09480ff04fe00ec0268349024e0d3c28283530a8a)) (q (ReplayFast.packedGroup 6 0xec093812d00fe108413380d3014e02e40528297041608e43d581130009099e210807f04ce10ca14bc429052e0932219c03d0076049c0968cc5089202e407880ad1856082c11c804f18da01d43a5800a884301fc01e80e708421c1403a804d00aa103e027840f01da30aa210c0e7007a00ec28581270a0a14240968ee91e2210cc2108de5085202b410582390016099c522443381ce00f401d850b024e1414284812d0b2e113c1ef80ad096a082c11c800b148a31dc02a85a70af601d42f78fd4884300f4446407f807617cc01e8011008e0114219807f085202642108ee9052e32dc1268c6b01ce2b9a219c045002200f428585050a12082c04b84211e22002c522826701b6039c61084630009108620787050f5e01d406d80e70ff630ac2318cc4881f04b4094805500a6013c6418c2b04e2034203fc045008e00f409380ab01a601fc205c705000101fe01e803b1e2201fc6218c6b0afe05fc30b82db0b2a330203fc03d0afa099c6228c6d022a32a2034c03d0076326402a8069035601d43828ee91e220f2c03f83dd885211242278c9b1bca325a1e5c03d0076082c11c800b18cd06ae093812d035501a602a803b024e04b40698069005e00dc053844f192d01a6069803d0076049c0968069014e02e40528429089e326c1058239192e379463387ab02271bec005406981a6169c01e8127008a319c0898047192e20442d38fa28007012401d800301a601a464c8ca100aa0f2c28580b908d90f2e01e881108b5044e055820b066501a6069803d0076049c073806900aa169c0898cd5089202e4055802f008a082c63a8333a02a002a089c5a7007a00ec0938113049a3d5c055802f008e01141058c6b0afe4122089c5a700aa00f47ce878480d300f401d81271996331422480b9088e02ac0178045196e082c63687851e26002a001c049007a01a40b781130006099c66585a3066640743c24333807a00ec095812d196e0ee4023802d022e01347ef4267807a412a132c20b01590936224844f1971000e0b7803b025604b40178003006e00d4019824d022e16040d68063005a0ee462141178a16049c2828509025a291408b8cb6849b049c0968cbf022e31d20d6c127025a30a408b8c208227012401e803b024e04b408981ab805e06aa049cc9902de018c79a812b025a00bc01b802d0772325a034c049007a00ec093812d00d216a40498c99017a3cd40d5c037006a325c6338117889e02ee11c80ac812701a42d48049007a024c66580bb017b00bc79a40bb81262f740298083007a00ec0908127025a2b0c22480b9015a03c411c8c3318ea00d41288074812716a4029803d049a1be43c44069809200f401d8c8315ce3194028c1f900bd012601e803b000e035c008804d009201440318069012602ec6038c83191600c48018075190a0c5c3f88215026102ee01e800700a2018c034803b0092024c05d80bd006200cc60040bd8b52001c02680d7007a01d43818ebf0a0602f41268f35193102f6003804d0b52035c631880b196102ee003804d01ae32746098c8719ba00c45354093800e0044133809304ca331a049c401022d01a60288463000e0144031804901ae02ec0348c9d198e304c64380310cf501a602480510176035c01e8777007a012402880bb007617cc0038063009a007c01080d70692141403485a71e6a3d2c30d80310f62165c60880930f8616fc6c58f8308fd01a601e804900a202ec01d85f3000e018c026801f0042035c28585050a1232646078c8318b6201c7c88a45199e16642df80690ae902ee2448cd108023312049cc131806301c60d84010fa901a66638c0f1906316c6628031081201d438183171d7e1fc47c885d5199e1aa431c8ccc80a30124003804d0042035c01e803b00a216640348cc7193230ac607807d0062045c40687050e061c4475f87151c62320c62d80bb017a091c1278ccb0be6170c7a38093035617cc026850b0a1211bc18c81ad0c26134c243848313610c662f9801f00420a9e1a485050533362c38940938076166400380210be63d1c2e1801f0022035c1a98509032e06540d9820b012610a434986132076190a08bc409198a0fd42038117196d01a6003804d01ae00f403484010b4e3d142d384011f3210cc60542978afa3802034cc5f007632746178c13000e00441328a2f19ba17cc06b804d007a00c403a87030e2a37c403e80510b32012400f8021069214143e9806919c2170c7a38d8b035b17cc285861308de120c3498691090e26c405d40518092001c02680d7007a00ec44f826700ea1c147888051198e32641e5800b18d9014602880d7007a227c01d804904ce412c00381f5035a035c026803d113e00ec024826700ea1c0c6f887051e22007c64e8c71182630bc62f86ad1b7a28bc3e98cbb0b123374670826f9e72337a133c00700220a5c133840104cb09941ff8cd084cf331c3e78c0e84cb10041fd821519750466610868f18e9044e14b8c99193a32842d18f3480a301247be803d1e92035c0938979022629d44e9808f090e2a8a024c0d7000e00f40338065009207d4028810112f101460038067009207d41a7806506aa09cc0268011007a00ec22f823100a2321c6328c7b180e04646404231881605f2028c007009a01446508cdd18ea305c65f8119880e201a028c89f1e92001c02680d70326) (q (ReplayFast.packedGroup 6 0x13c06d824f13da01c41f187050e0632047888079123634640bf84bb05e2042c08f8c5880170eec01e803b024e04b430180b9015a3204078820b047216a46148c6b0fb200d4760800a80070004024803b07ea09b40d1803d19761014668800300a303ec05c4003880a33441fd8cc7006e0fd41aa834f002204c43d28c4919ba11846178279009e01c41f18703190e01e448d8d1909760bc434f8c5e800300f41aa834f025a04a40008c9d0226321c0018cc700a2004403480d301ce036c6688c2f08c609d406840698b6a02f2028c0010226321c0298049193a00ec03f805118e1000e0008113190e014c0248c9d000632ec01b803d0076049c096810300220194034807f185e01d463887050e0608e47748ebf015a3c6c2148f0082070eec0008049025604b40818c7102da011401641038092000464e803d000632ec098858b02063122089c0010092327409081130263039c06d850719a1044e0008049193a000c65d81210776180c0228c710b16044c6244121800632ec01b803d0076049c0968cc700aa04846388239008a02b403484290789048602a8003197600dc01e803b024e162c624812101a6039c06d8cd1185e112423180ab19ba082c2d690151bd504862c58113807a040e08a8cac80ff000c65d858b006e00f401d8127025a01a403a829d0e0a082c7748103015901a606980e701723342001c03d007604ac093812d0772165c023844f07be02b47ab820b0472034c63880350006321c0b78603005a331c026806300ea30bc62f87050e063c446f88deb0d1e1f4c2c48cdd19c2160c1374003806a034c02980750e0a3c446f58589096a337a000c049007a00ec093812d000601a4000802f006e00d4019824d188602b409882390009000603480030092000403f829707760f84301804711e632e203fc049000601a400083bb007a01fc3018047008a32e464b83c901b61184614407f8092000c034800100fe00f401d812b025a044c7918131001a335464d8c850afe098a089cc810226014c64b8c2901b6048403a41318b2e405a090cc9710d204c203fc03b049a020c01e8121024e04b4008804d00ce01940568f57030608e4069823118d601d45ec8c8104a230a2000c0690006012401e803b024e04b41e0800100fe004402680650306112422f80b9015a034c105823900ea0a74633807b0261060e64d8183190901fe0008069000601fc14bc45f190a014c133803d08be11ac0c1cc2d01b6414c3da407f800215f41e0806900060eec024803d06aa0d3c13a807f18f6326c6508053052e01140fa841108c2060c53d42978076112401e812b024e04b405c802d015a034c0b6820b053a319a03fc11310d201fc027813101b601d2098c703062e3afc3f88503026101fe611807f04c7014c3c141138162012c03f80d301e2168c642805308590006034800307760124301804500020f740898355069e326c230826282270f7406983bb0c06011401e803b024e036c08987ed0fe23ba47888317052e01dc055867704161184005800c87bb11ac22f8c9b0797036c61641ad987a036c60e4001800601a401e901d0002311c3c2845f1899000601e80030776180c0248045203a01a401d80010e0a3ba47888297078e06b42f9845f001a335c00585951fa1099e22f8c9a835b0eec301804506aa0d3c0d6826384f207ec13141ad8162044e3c2807f8a16141428490671e2901a60018049007a01fc0348047008a044c0d6826708d60f242be901d0f0a31d4626811519610f26635857f197e168c80f4267808e06b402283bb007a00ec1338c6b188630a42bf804f00ea1c1418b8f110fe205fc2e882db0b4a168c6608cc3079632fa133c047035a011400b803d04ce1eac386800084cf00f4205803d203a3c442be83c9094600f401d8e2f0baa169434e8267187231440bf82cf0c92313c2ca8f5c84cf00f42ea869d1c5e16943c2857d07920eec01d83c704ce31d463c8c77079717cc31c85951e8d099e78884a30afa17241dd803d00760d24282817f022a0b3c6588cb3196a17cc7b441ad807a00ec09380d301ce037464b8c2508d632842d18e2f0fda3ba478883dd079602aa089c0690022000c08980d301ce03740258c24822700f4000804900d20114023801700fe000c01e83170fe2044c0d680530ba506b618b87f10e0a3ba41dd803d007632040988c3b0be617041e38e2f191a16942ca8c8f0c7215d2089cc6b18ca15f42d485d080d301fc00183bb009200f401d812b025a180c0348429089e0f94089826700ea1c143818ee91d7e0f746f28c6b190205b43da802d00ca06b2133c12b025a0134029802d02da3192089c04900fe01a41f280030776180c01e817503ea099c03a804f02250f9601d8127025a034c07380a507963b841ee4113822601d2133c03b089e10a401e8705062e3ba43f88de507ca3202089c12b025a0134029802d184603b4411406980060eec301807f009200f4093812d015a3d5c10580d300d2002c3a8831700ea014c02780ed184501a67ab80d3007604b409380ad0472082c1dd8603007a319c63280530b52050403a8c750e060c5c75f87f10f6a38bc034407f8006012401d80370066310c206826c80d311ac0d64003809200ec00185f300d201fc0178037006a00cc089844f1885044e093812d015a08e461c407f807a) (ReplayFast.packedGroup 6 0x4a40488c8118aa308c1d8843100fa20e44b682531345024608c809118b202ec60f4119994e309c05dc4310a9902461a7835305f201ac1878c290862268a03bc04d00423314608860300ca00c46428c5d185a01ac65540339bda10a4003801f0042035c0248041007600042c68355069e00cc04885bb0c0601941398101131621a42f9857500ee3b9a048c007009a035c002803d181e00c438740339bda106c0004005800a00c40198c01007600040208005001200d401b83e10a160244635844f03063d5a048c03b000201040028037009200f4093812d0472041c05680a5089e320471480ed1851002601a8037024e04b4089861b18d6112405d400580aa0104000803d0076049c0968091000a00240898449017203c405680d3041608e403a87031be2046414e8c290d1e32fa004c0050011041e0f5805e800b02441f08049007600042c6803d0be6068c309861508521124227820b0472027c002866b035a08340738c85020e0932106c055053a1c9a0d6c12d025209c403180d08357039c1e5400580aa001463580e70789068e02080910076068c1f0850b01f6060a0d1c127025a029c30880a482fb00847a741218b6e15c42b98130812300ec00080070042007c04885b7024204c62f982a6824300ec00083e10242024408a858d0be6184c231841b1bd90456003858d0b6e17cc285846f09060c64309409180aa00f406b80750e1237d43818df11d7e0124020803b000216341aa834f022a09e404885bd1e6a151c2d68c171b7a04640f5878703660b3c1968cb08243001c000803b0266002401d8001000e04cc02a803d01ae01d43818ebf009201040898115012216f402a80750e0637c437b81190e0a3c441f088a70bfa10bc463409187c202444348e0c822b035c00380630cf63cd42d68c8a8127178c03bc34f1b110126000803b012604c465080490266001a024c03b012604840208049193201dc08a850b04da325c0be818381da11ba0bec03d0076049c09680a7014a10a4105823918ce162c08f4131807604840498115193601040248c9900ee015401e8127025a16b48018f351e96302406980dd0f5e09b40528c251dd23c4464b82392032319a090c03103563022049c115193600ec0208049193201dc000803d0836325c01b80930b7204c408e40938242000420d8c97006e045401d80410092326403b850b02fa024c236801f004200ec2c6803d069214142f985751b1618e43098615194610a410582390b0e319c08fce011dc237aa049c00102fa1ad4090841b192e00dc08a803b0082012464c807700aa00f4285843f023e01d43818ebf1be20f9c63d846f008200f4024803b193201dc08a811f030632842d68092830704b4094827101da034208fcc9b19320154285812901a603746128f6308da091c138811f18f505f608a80490a1611b401e8049193200ec0208077022a326c000841b192e00dc098817d194a16c40908f350252034c06e8c2504e23d8a0bec17d194904c6652813101ba3094031817d98f61f5462b41319f823292090c0010836325c08a8c9b007601040248c9900ee015406b862318110456000841d007600040208113192e00dc0248c9900ee015401e81150852112406b83c4822b00ec024800101eb142c2a2848f01f603d4003813308e5044e20c817c80ef0fd41fd83ff0419012603b83f50092019461283bb0082180c63d8053000200f401d81331942064c12a87591f0a044c06b87e91811044e1fa83bb0c06049c0968fbf192e101464d84490c5602b4081c23903e101de0248065184a0eec020860318f6014c000803d007610540998ca11e4e064c604875d03560c5c7f080751936034c05c4049877601043018c7b00a600042dd803d007604ac093812d000e00b403981ab1f7e05b464b8c670b16012403b87051dd23c448028deb00d310a413240498b1a0fd42028c9b08921a8a020c011000e011c0248c9700820fec2028c9904ce22ea020c011000e012461e804518ce011c64b802f007a324c2a78040809300440038045008e00bc000803d0076012408180690226048408a80550262060c0d1807700821c0c6f88118834732fc61480db1fb5060e0178c4d035a22b2098ccb1184e16b4813404180823e2c3a84115996e31146368c2b1952162c06d8114824300ec000804900d20044003850b08da1124078841d0abd044e2de8011000e011c1fa80a108921cb430c80970abd01a600081030b7a004400380690075040e08180490022001c01d8001007a04840088007008e320464183fb005e322c03f85ad204e308a081c19b00920044003803b000200f40818113024316dc034411f8b6a389a089c19b005e004403f811318563e3c619411380a6036c03a87031d7e37c43c48dbf1995042e2db8624817b004400380450892107405e41038022001c022804707ea028422480bd83e218aa050c0a107f6101466240a1996e0ffc65c407f86aa0d3c13a8007025a04a456180f101a101e6076804a80d3005c00c858d069214142f982990c26028430a40498002012401d40418b160102024c5bb00220d3c3ff84150c4a1b82005c2d505fa2cea001c58d08920f442f14001807a00ec1aa8127069e012400083f504da068c00184010812101c2e7824d196e002c008802f008a17c46218c6b197e118413c857f1852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f94039806501da1ffc0258bfd020e2fb42a48be717c60b94005407380b600cc2858073021611c2039cbe100b600cc5f583bb0a160d54095834f025a180c5f4827304962314016813308e101a6000803b00b609b45f78beb000a0eec01e85cb00e6180c0348be901da38cc5f040738afa004403987ed0f0a17445fc85a51c5a133c5fe40698002016c1dd803d0076180c03440338692049c1a78129006500160008349024e0d3c094805b000a00ce2a280fb159100160008033000a00ec02d826d089a2fbc2be8bf10b4e00f42858bf31faa1fac6f8846d08de36fc07681ad17d101ce788804517c62f9c035cda117d901a602881f515390016002800117e90146093812d04720292024c043023d00ce1fa8005000200f401d805b17d62fc45fa8051083e00cc023844f17d23d5c714804880a3169c000805b07ea105c5f780510002018607d805a80a70f1c16d8fb280a315f401d8449007a049c05c80ab008a082c5f38fb5008101260768be080672fd45f885a702de0fd401e803b0256049c096841f0772011c227802d015a0134105823917c62f9c01f8332800b0004019841b17d6107401e8049000a3df42db803b0be6000420d8bef00b60fd401e8127025a014c0288239008a03b4052405380b6163435b85e503e205b411c804503321854029903a80930004019841b17de107402d83f50076163401e850b020e0124028846d0c7217cc7a3805397da2fac1a4834f075e0e9c488405197da2f9c0218bfb0bfa1d443d483c717c501260008bfd0076016c083803d00922fb45f58349069e0ebc35283a7172901265f68be706920d4c2f086b705ce2fec16b8a8a806700ec2c6834f006616f42f186b50db900ce01d858d00a600045f5803300220134000803d0076049c096805b17f22fa4136878917de00143ab84491e2202b4105823917ce0106021858b1bd500ce01e800100762fac003826d006602f400240338076001c136858d000200f4039811d0e5a184c224807f000a326464d8ca118f6325c612806107ee2002004c12b025a220c442802c800b2fc45f98bf917de2fa41fb8f8e800300ec02080050066000400485bd00d601441fa80490b1a00f41a4834f0dee179c396842f075e01a40268063034e01d406b889f1e9223c4080811302ca1fd403887050e463c4412785fd186901d61fa826d0142112407a406987ea001c039806880d70fd42c685f302661cb400380698c2609b422480a0801300ec000800507ea163400480538b6e04cc0bc85e70206001a004c03315860014019803b0002010408980690092014401e800900a60fec1f18c8280d3034c05c80d680a70f8c640405199960fec1ff8cbf042a3352019c033000e00ec000834f012616ec00283f50b1a178c35a86e080670eec02086030066019403c4033807600041a7803301261ffc36e40338a1611c401d804100a10016024804100020d541a78033000a0eec301841308c209cc22f8869162d001601d8001008200cc0048113000a012401e8cb700a6001c06b804d00ea1c0c75f806900c6320c3c48463199501a600285050a16142401d8001008200cc0898cb700a6303c024800901ae00f4003804d00ea1c147888543148a1c246fa87031d7e16340488ccb0326320c2de81eb0f0e03dc2f282cf05e21a741978ca880a700f401d8127025a112405c80f1015a034c6158239009e01a463640338a1601ac236806b000a00ec000803300a6041c63685bd02de0124020858d007a17cc03b8cb70772113c2ba81210c2501de66280e700d201342074053809200140358cc501ce00cc020803b0002163401e8349024e0d3c0968c8300a601dc0b681750472045c0568037195210a403a87050e063ba475f8e010f121eb42c38ccb199e33342f985b70c720e9c2ba83af122101de03580051906014c0248cc501ce00cc020803b007a31b40348cb7089e059c7be4069806a01d43828ee9024e04b414e8069200901ae01980410776180c035807907760104301807700a6013c6114077869e0eec020860306aa09cc02481ab025a04ac035802d087e00cc000803b1f7e01dc6148c810496234203bc16d000200ec7df83bb0082180c024803d006e01d438287031dd23afc03b80bb08524014700807b1b0502ee01e80410776180c000803b1f7e05b403b803700ea1c0c75f834f06aa09cc2dd80490b1a049c09680ad04160f4c14e83eb00f6220c0d0819f0bc216cc178869b18f101de093812d18ca01dc034829c80d700cc000803b1f7e0eec0208603009200f4093812d009a01940d5809310d201ac11c80ad085202ec01b80750e0a1c0c7748ebf0fee38042a381a1048a322a05dcc59190232fc65385af1015024e00f85bb077616342f9857507da024a035c1ab017601ac65c83e9006e414a05dc127025a31d465f8035053a01d41058705015a3ba4807406b824e04b4035820b015a10a403b87891f961d6203bcc65190200d4536900480d70504632829d190100ce035803d00820124002800701ae01dc019804d003e008401d80010b1a303c01880750e063afc7be806319061e2466585f30b6e04c43094091800e0454099406b807a01040248005000e035c03b8033009a008401d80010b1a0d541a7860300ca400413981010c3601d43828091180e300c5ff806b181502461a9834f061e) (ReplayFast.packedGroup 6 0x5341bc8535027a020c7d385ff0912098406982b5023a0f2c0598dad07363d8c104806500c605b402f89450846181422481f90e5240ea244c45b01963e9c0a683790a6a04f411a823908ae2cc41e580d314be02cc1cdcdad1ec6018c0f8839a88e719cc3704261947228c408182612055111e0f984fb028d032e77b844708b611cc06982c106f6058c1ce8129015e0d5c02d85fb019511ce223845b01a611cc0b1447f96622f0452f8bad03ea3cfc035447386f60b0405d80af00b63e4c1984431886229fa230c8371b15111e77b844688bb0d7c5b88bad070a1c2c035445b83062f32223c183088e0f2c1368bcd142e0d7c22d87330f2e115c1d4445b9b362bb407b8bb688b30e8c1e94447942e0ddc0c18bcd00ee111c22bcb7106462f2a223c35f079609b41d487970e6601ac5d644358752040c1af89dc88330d7c03543e7955a067459a43e3943201ac5d7419594fe02cc513410b827a01140858194879308640ba82ea83073bdc0c143c5886a39a217fc68d06250816102835683e7049475d876905fe1e2a0c1c3e301a60f9c15a83cb06c209b40f9824b16622dc452f8aed014604940ff83c508ae060c39f876b07a21a2c20c418386f21aec3b286f503060aec2238bac878b0d8435d87310e661c043b4879700ad07ce06983e7056a0e8c1e5824b015e02f46c483c90b7e0e6c1e281890bba07ca22bcaed0332285a1f1c39d1f86092a051c3e3166101e6051807888a3271c05989ea87cf034c1f3824b00fe11443138d8d084e1b64304868b091e3ad4816847088a30ddc226830b089f0b1432982e8889b063432f82ea88970e7436f444785ca14cc0ba8ff50279110e37f874287db2af40cc89ea87bb0fb456640cd819a0f7221fc6e516650f9632f83e4886736340304431944e07d4553442d87ce2e3a210c38f028d10661c580b30286095c18082f91cbd0b0e09582c31d8d105e12b833f061910566d681b11c71104e160812706f204c4172859d054e361a208c25703360c3a0fac0b3071e07d2207d02b081b1d9c39b440b8162016a1f6c19913f10fa64f5806b163908267b180111ec1032e065820887cf13c412543e586ee0ba21f1c0b314bd0f76065802c87a71f94031805a87a32cc452f8b71178202cc13243cb85162cc21e4c99902950f1e0ce8e38878b189c185439b96622dc45558339833a0cce1908e38865b0d441a3835505390c661a8834705cd0c5e1628642861725044a28574861323e4190889a85ff095c17f8142842b1a5c10a42a787421a5c349829d9db23dfc1ab429987120e14523429785160a4455e4271808a3db2136c38704d909be0318fd680973aac025426d870a2c12133c2c506ad099608d814284c7283c0358ba484ab2ccc0598a6084a715742ac869a84a30d5c76c82050ae9093e75e83a8849b0a4c1458a7e84971b945e542458c5e15d2118c293155508563498574841b3bdc15a41838c02060a0fac53b028d07ae2418d94835b120c33e41ab8c5210920d3c19b03ed068e08d81a18a7605120cfc18903f50666291903683270d441214183811a087a0bcc25d0ed21e5205ac18103f5017602e80b482d70e3c68441678be2173a078c42301e1059629b8eca80171624005414185162322099c39d204904c61bc82e882430ddc73c411f8d7a18da08ac369022902e61bd80b881230db4048407b8a4e01ea028c59900a1047629a90308233019c48d4117872e364c39786dc822b148482041138a421c2c820410b834a3daa083c423090a11c2081c35d05220ea207bc51d206d01ae290806a819f0e7c067814a81eb171426883f281e3292c22940ef898e051203ec147110e03aa007c07d0072003a05ec3a30db902ee1cd830e8173197436740a186a20d140c0823c81270ddc70182e68123148c09c407f8c5a1a2436c407b8846121422b406980d211c203cc533027901de3088d8e80eb189c2ba40739d761f7429f406b811604e2034cf6300ca11b2030c6891fdd016e1d1814a80af0e1414181ff07520d04029c2f304ad0146022823903310136220844b0a19012e18583390611012629684231e4100ce2dc80ee805f00bc01981e1039e3692019cdaf038e36aa017ccf719f2072467e400b85b605fa002c4830cd5000e2c580488003000401e800307ea00142068bef082a2fd41dd800b0c06016c5f1804517ce00bc5fc80330f0900be000805b000a0eec01e80030016180c01d83f5081a2fbc20a8bf50afa00bc5f1804517ce014c5fd85950be63d1c31c8bfd0b4a38bc019c7ed1e2201aa005c40d17de10545fa857d17d60fd45f48e3317c211ac5f483f517d62fe43c1805d17c9000e000805b000a0eec01e803b025604b400180d300162fd40198be702da01140838239005a2fa40bc8bed009a2fe42d7816a80670004001805b01da000401d80050006002c5fa806117d6016c2858be1006605e4238403397ca015c01d826d17de010c2c583bb007a082c04b8deb0c061d245f48ebf1e361e242d98bf917fa04cc3ff400b8002000c02d803b04da002c07d85ce8007002c000805b007609b4002800317ea00cc2e7400380b60eec2c685bb0006180c02883d2800716ec02d8011008a206c00187ff17fa2f9c5f18be506920d4c5f98bed0a920b9417e82d5132e11f426e8b3c8017000402d800500760d241a9806917ea)) (q (ReplayFast.packedGroup 6 0x142e1e38b71033a028c2854225803a12cc04282248b5302040b6859d1f7a006404086dd0c72130433445a7848208f40228fbc8b4b13ac33741958166298a086c195021a29fa2d1c025002e029a2a5c64f0a9619322d0c35d0435091631482448b3f3cfc07b458b8c022eb22c4c5930b1e0baa2b5c56b0ac61a6a2c3caef051e2ab2040cef701011616755830284030dbc1004583808a0baa2c0c37b1f3d15fe1258b8e8823104459a457d9db2155e29a81271f4e0bc42f980ae887f14c46c7860505e1104621f8b0e85cf127428642978ed21042075c59905cd02060758081052d1036172859d05d10a5e0758b8e82230a5c0888b0e87931abc6b240eb82b203aa1cdc4f516090d063a283408267187c7e4411185160a1456840eb81d60e6c1bd81330d9e1b442988110843f103410f439b942e0e6c1e4445b83fe08621e4c13301d6116c5c98b0f15a20dac0cc8089050a07fc39b87670791116e0a880eb1662154c1cb836f0266155c0ff82e908b60b042bc8a630af702cc224457983e6297a22dc08906d21d8c1e4413388b6054409985790af615f443988770abd15f61cb81ff050a19941b780b3089215f442e885f0abd15f63b1873106d202242be821f0bfe363a224c38f0ed2112412e457d86d203dc131457b919a233c2af457981d622d4459855f872e077436f413382a2155c52f8b31179a157c1608133142e15b60cc87311d7607d45e0455f81d6154c50b81f386d61aec1c780b303fe066439881f316e1155e0758aec8aa70a145764551881a0862029c73f0e861bd43b680528a9f067419284148a9b076471d454995de022450d45479a46344c0ec8d268a17142c67b454382461ce2285c19d1b4e075c6ce421d966a27ac55e83ed01121cdc3b3821c8a0f141c142828914e5141e53f828f1579140e33a84f9892203be29d80ee83bb189c0ee44939ec600447ac423184622e3a216c34d02e2362426041e783ce38743e48d2c83cf079c0e781db1c1d0bd606983a302c50bc605e80af0b7e1182126c24d152e0a2458740eb81d6116a100c393075d03ae1bb80eb0552140c1d741e79a2a070c69040eb86ee03ac0f2c393053e0eba098c235027903ae0a88aab072e03ac0a1813116e225044a281e18dbe1b74313821482630ddc1cb83af02b2297c17883c701d609fc1bb8077071a04c459880b3033a2f2c0f0832505760f4a0f0ca1717962eb4192808b1ae631fc11241dd8c5a40ea0a1c3770cc61834367413181d6197405c822f05d504361448b3081d703ac1d0810c823f07740f081c71c8503ae086834b06ee3e4c1cd810d072e2a5c1d180d302c60e6c0868397179a10b45bd8b0f073a2d8c0ce849305120e8c52780b3121624241c1834b06ee12e40988b8105ca191423c817500fa03ac27c871b0e3e3aec3b487610286097c12b81e503ce0bf417a85a30402173408f85568a070ddc1a58f9289f70db476244c789361a143298316821b3bdc086427d8c6209f225cc37700f1124e037842d16f509be137805a89130fe46a3410d821a116e1cd8b8e886338e471d81e31a4104360868377075d06561448aaa832706745b8410d86ee116c2448193098e0b040ca84b90626171c0da80630d1a043421883e2821b124c051810c89270b041bb849289e733d467d81d919f910c60c6858f05cd04360868be0832b066c13f8a7f09e60654513838f09ea10c43a1876d0a12097a279c0af09b70cc402d44c788b60f1c0c9c45709b6131c25c8489179a05645b8819316610f8e2f28e090b721b6a0c9c27f06ee0e2c0ce8a5f0166064c19283d318fe0aec249419381660e2c4a3894b14320db4239811b17861b7c36e861f0b7e1a4412f876b0e6602441f180830c4e15d40c6860f032511ce1c6847289b7116c55544d189421432263c4b904fe13446c484fb1b1213cc26d827b1b12141c281811b126e24e426345098c3e364a283c38b0a0602cc239c1430e861d043b6877d04be105c30f84728a0736244398877098d13ee46688cf098d13ce6c4819d09b723e447b84c689a3116c44d88991b12131e22684c180fe01d436f44b982a2122225bc639022d124e172822306ad122622d80d3056d117616282e688b70e6c1548b8e8097066c025445785820c3a209c397075d0f9e059838d07ce2f3c20987430eda097c224c61f0dbd104e0fa827b17890f9e1c6832507a71b7436f86730c3e39441824093831a024a1e3cea120421b6a1cdc3a501010cce12583098d1a02f2125c24b17990bfe1f38b74854f117450b426b89d62ee20c9c37703260b92065c5ff0d9d020677b80810196060e160818284c31a347ba4183873a0bfa065c0810196116c085c65d0239032e065837b0102197405c86d10a62042c088c2eb05d216641a581110c2d042e0658081079602e4303860d0cba0dec17582e902da0604117834b0dba018481088cf11f20c241e3889a81970204069810b056a060c0698163166a0a2c5ba83a307a6032c10483e706662ab2104c65f03120baa085c18301a611340b180cb92a2253405780bd0c4e0182040c1830196049c1bc8209058204c4172859d01021f9c130853502150986160812706f20e641ab82e5026216744a882a7062209ac209408184120b04065837905ca049c0c18bcd0a6a04f47d3823901023d42104cef71662115c13680cb08b6) (ReplayFast.packedGroup 6 0xe6c59442a785160bd4178852f04c60a9c1af838705161ccc3cb83a906520c245e542f586be0bd41f487330f2e104421ac30904da0f2c21a42f586660a2c153407789662cc42c3807701020a2c136835f16e215ec3ca87970ed21ccc09b82f5176d01de2c38111061201dc12542df86ca0b7c09b45ad804a007c06845a7873a15b431386e08b4b181c306821485e30e8c0948ed905e21b4a2c3c579171d0bd6296838b074604a4057861f00b602c412e81fd06ae0bd4392457b86360ea22bcc39702223bf455542f18c0e0bc22b8c3710552104a2b6c575042a18b4370455386ca04dc76f819489330a7c7844497892e2d0424c8b3c892f154c24c84968aa72e4418f8b62893f127c321402b8ae200ac16645498046005405343e78c7a0f9a131c365026e098a2a1c5ff0c8a1b12153cb7106360a9a291c37f00ed142e76981368a0f0f2c5c744b18a5e1bba257c6450d9d0b7e08782de89330c6c1918b58892f0ca45b9447f86360b42239c06108a314c4228439386362dc2088cef702210a8e2ff8ffc84330e4c151411195da0444069821902c5114630586590d990b762988d8f0da2181430585f685b70dd4209421985b6086450b42db8aa62cc210cc08116ae2cc408883970dbe187c0518219071e297a088c11115d90b4e32d86cc843307fc16987f8833712c4366411182a2044404080d3056a08644f989eb13fa066c194831b14320c244fc419b93fa0e1c0ff808113e60d8c6488c9502061e543cb87690f160af44fc840b033508660408b5702a2034c15a82dd04322c3c1ee8089022204a40698d75015614c402d8f6d008a38646e4842305b6043c2868e5d095e2c9221ac3a907bb0ca418d8b3306122c12169c0890e660f7427b90368433054406982b5022208641c38b8e843302bc30f81ff01120da40918219206e13dc1ee876b052f102c12e421983fe1cc439b876704320a5c16a82d3192a1e2a14bcdc9187e0d8c14b43e78a5e19b21eec36902461ccc3b286f5026a0f4e169821885bb2f3416e8a1685ff17840fc42dd95da0b7417f8ef716620a142bc42ff85ba13d417f8ef716610bfe2b68a5e85bb0b7457781511726286c17f824a8677190423942ff86d2048c0408b5b06122dd415e831b070a0b443ca87970e6640dc27b878b03fe033c59a419b83fe0e1c12b86f503360aec05d42dd82a20b7450b426984d20ad216ec57f05ba12ca17ac499092e0b3216ec30905ba2dc418d8b8e85bb2dc457682bd06da066439a87330ef61e5c0ca82d109d62e12168c38502050a5e39887370f161d9c14b42af8c3e0c440cd8258852f0cfc168821880fb01f4555425f83fe112212dc0450b26065a126c4eb176d01f677b8151179a285c0bb810d09662cc412684f50a460d9c52f80a3178211fc5e5838f03ea14ec323873f0e66205c048813700f909361c88fc2835b097c19d825a80fb020c5db86c50a5a17fc33e81ad08ea01f45ce421d8bfe11520f9c1d71b4506ce1c7829682ef05dc555419183221e7a0cac10f202105de77b817683231e641d4417782ee034c0b182b7010209340d98b7082ef06540408371075a06445ad8b75063a05da0c8c19506e2141c1d68081032227cc4f589f9033a0c7420a8e3908b211420c8c151032a0d0c1b8850703e60eb40c8821d160a2b341ee8a4703fe15ec398421d8a0e0f1c71c819d043a0b720c8c081032107ce040815116e20c740c8caf7158a07cc520413786ca1474087813682ef2d6c2c38aef0a9205dc6ba81911c31068e1c681a2844b0cac5b9419595563bdc5b88081032a09340698163056e06ce25b8b31033a116471c419583662dd40408b5b063a2cd414481950756054459a828907cd065617f8b35075e10541ca8194836706cc17a421d8a0e1b0c55e8177043906ce0d98b7080fb01bc03e41b38366054411282af0c96191c15e850b08260eac21a838b033a028c1e94307823614ec1838eab0289142e1448435964a13ac59942af81022bdc144819d055e0eac0a8843488e70054166443581022bdc0ce838b0512290405983c70d8631fc1e98e4505763772157caf7075e10541ca80b3148106ce0d98225055e2cc21f6c27f08250abe144819d1cba391c1d583c6844b020418e832502a22bdc5208b59051206740598413075609ec5a9811b08e506ce77b82250c8a020406985070a160fb415784b7036638e417f82dd07ba2d8c399826d0f2e10d216ec081033a2bdc15e82dc8a1702045448a7314fe2ab454889d1057a07fc1b5819907161aec2a143ed844a0bd606982b308250b761b38abd07da05dc16e8734844b034c112816305ea0204285839f873e02bc134814a8a170e7c10181290b4e16542bf83570c7a169217ac22501a60adc17a41b3836615942ac850a85eb0894069816305ea2aac1268081096e0f1c05e8e390afe1ac42d4ce57039e34aa17ac22505e912de25b8b3d064e2d8a25bc31d06422d02112c1e502a2089216fcedf05bd08961cb83af044a2aac13f83c7096e0f9c59a44b796622dc40fe827f033a0e2c35d84b306ce0c7463e85090f1912ce0408b56844b0e5c1d785a9044a090c2ca84b31132226c25b86dc896716542ff8081007a3b641ab863d096619a401584c08a17169433442259556034c2d483c7010208945988f630a150f9e0408b5b16ea0bfc53182bd07cd))) (q (q (ReplayFast.packedGroup 6 0x34b40e68d2a8463073c0e58e5684570fcc2b284a0844f2c340d18afc844b0e2c182420d8a6e130a102c5010c85079e09b81b59e7e068a0c9c3a3087d05f62978d8d0d9a1b4c21e83430c5a1b7a098c52f05a5044603f81110c0a3632088c2dd08e60d0c36e410d8b2a185a01ec505054600f2051c52f087a1b4203bc15d00a300ac4de40458c920b7a015c081008a064c015839d074201dc06982b704622e3c051811107261052015c19302fa00ac25b804500ee3bdc36f86dd0c3e19cc086402b805604c41be805082fb011455540518056049c76c81930dbe1b7413086270c5a01442bf4131808a064c1188077171e2aac52f8b5715da0e2419381030f2a3bdc59880a304bd04360868b3101462aac52f811116e22d5c1c781ad057a1dfc1824051824e0812022c04504fe00ac77b81b50a0d01160408077008a04c40f3820d005605f408e8fa70b2a049c29a8ef701a6125c02886d90c4e18b41128077014636b2112c4690c7601d2028c5950a6a0e0431c866d027a01440fd85b909d2178a106c02b024e0e7436e86df0d2e189c0be83810a6a3b6423042058a6a1182098c1e7005605f406981310419079e0be83970dba00ac09385351f4e04742ca8381072e3b6431c8837022d065e1cb86dc830b18bc34d417d808a00ac0ac857e80eb16b40be8574808b3bdc0228081005606141c08535023a3e9c32c8651040a09840cb80d30056049c03b8225030a176411381e700e9089e01581271b5a36c436c88370c4e12342ba8da505f623da112c5ad00fe01d636c883700e9081629a83810d62065e0fd80510279011602280770db200ac0c281b50146098430f8b7116620e2c0408196808b01dc0c2802b036a1a343458b71010219cc02241b586e6104a0c2cef7030901160da8044830b061403b80a283cf21cc05988cc832f138c0f34185830a01dc36e8383032e098430f80810326138c59881e783ce1d0c75d876d0f2a097419a8b8f07260ea20c2c077014606120d3cda91b761a9c6db4185832e1b5c015819301a60ad41be81271db21a0c130861f128a13042ee81850d1601dc59881e70e861db40d381ac83cf2dc4598838b07a106160b68185045e10ca0daca5f02362f020cbc6d90326034c15a802b02621a2c130807716e22f040cb811b14bd065e0c9867301020984022419382b200aa0c8c023058e26da088cb3103262aaa03ec3a3024e0e042be4077829a00aa022cb71171e2f341b08b8f16ae0e140c8402b81a606d40b18077037606d4118802b0102044405783a300fa15fc1bf8197074604a4360826d037602bc26d8045096e16a471c419787c63dbc1f4404586fe02bc05e81bb01760d44022823d1ede079a022c37f02ee006402285a5048105de7de81970b321b3a03ec0af017a16fc1d1812900ee06ec0da8231005602040888309096e09bc0bb86c106fe162c136807d03fb38e42c38e1882ef0c2403b81bb02ed01f603e85b300c107ce1b88412836b00ac1cb8ef3022101f62ad82050676065a031c8371e5d00ae183807703760444069802b045608bc2d88077037602041cb807d1ffa1b3c297859d1eba1b72015c0d3073e058c1cb86dd073e044403b81bb00fa0a7c183808100c600ac0dd8397078e15e45ab85b5063a0892015c111053e01dc0dd839700c60f1c183837100fa15e4360839f04fe020406985ad1b2616fc31381b50a0a285c5ab81f30d9e1834113835700563bea0f9c52f0a46098c39880d3092602c403b80810c8a1b1c12181fd03e628fc18e8449160907ce03b81bb078e02042e081f304c6043c3988449164907ce4e38a41148e0f7452c406380ee06ec088807d0d2e0c1c1cf829f0af2018c069832b010216d412a81f300ed06d67fe81b50bfe00f476c45b5814616d2279ce43038234d2195c6970d26148c1b883970b5a124c6c986271e1e090c30685a502fb05f401380d0836b0214230406380ee06ec04081b500c6170c0f9825584aa0cac52080b315ed07ce27981e303e5170e0518d9f1b6a076c279439f80ee06ec0698151073e0ada2e0cdc71b9e070c6e145b59b4e367c0e18db48b6700640cb430781a601dc0dd83070b630adc1cf816288bf117c6c9430782220dc41cb80770376020403e82610b160c1c1178223032e3ff436780150a0a19441668356860f0e5c36e811106e20e5c03b81bb00fa162c14f815104c20f1c04086730d06021476c83070b621302183c27b01020c1c26045b191c20c7447c458b8c1a1964367430790ee238446788f912720e3c1834587838234aa21fc1291db210fa2bcc39706ea154e1f1858f0b1a1b3a183c2bd060d061e0c381f089670af421ac38d060d10460918125138d0fa62c786ce82633e9c29a837f02610f7615e82de87970dd4258439387262d5a124c24906050e6e2e28f2e80f30df403c435983fe0d8c37a41a98bb206a40fc4333979a162c57642f586fe26a2178c31b049d09b676c837f129900ae4a8802b04d70dfc1ab40779dee285c2bc80d302c612cc088857900ee2e3c1bf83cb066609b4125837f06b22dc418d83a90f2e1ccc09b826b16e2093615e831b0aa609320c8c31b03210a9e2cd866c80ef285c2bc80d302c6161c2bc8111010201dc5ab835f05ea0a9c1f487350e661f1c3cb8b1d0a420f741af82f1086a14bc5998b25021e192416f8ecf057a) (ReplayFast.packedGroup 6 0x173e444810f1091173614888b683fb05bc0b681fc8b0f161c71c45c9870a0e1c45f45c79096023442b45a3802e009405285230b4504c62b78561096204c41bf86168b830c7419388ec8967049c1c08ed8884b0a3c45b43eb9102022442443e9863612ca1eec6950db1048618d83dc814f04ac096802d024240f200dc01b0022029a002c3eb0009081e5b286e70dca2dc42778b768277081c21240ed890e19f204dc09b01da2de407dc5350af903b60ac8b6502b61b9c5b8409b82b62dc40ac8b65013602763738b788137056c5b8808307d2292404d89a50a7202745678ef7160e17041e3409d82b22d940ad8b710dd22ddc09d88fb00fe01c204dc15916ca056c5b8809b013a1b9c5bc80ed01f604747d3859503c6185a1f4c15b16e205645b288fb0dce0fa45bc45c182b22d940ad8b710e7e1d9481585ff0dce3e9c5bc45bf809e1b722dac6950d220e422d3c539078d1676044821f044115d63458651046e1b62086c5351f4e0474038810c8adb0dec368451d8a521b7402786de8957147408784aa846f18b43138390845308a411b83568acf3ee40d6456585fa0be471f45639bde0bec6f0455f805620ea2a6c6d10a0a1b7476c80608a571aac7e943b995562a643738ab080e30dfc17a83e30da6181c1c8404f8b7e1b4c2f983b88063013c0188070801f13ec0078090884f124429b84c4828b14e40a2853e83c7109c313847080c7078c34d40198032018a128c01904a1072600c81c8814700640514111803204420bec01902f9130600c856c887b00642d342dd80320b72122c0190489077600c81dc885b0064260441d8032157a1fac0190859078600c81e0819b0064066429d80320a72196c0190659085600c821480c3006403041178032045a1e4c01920750efe00c8e90877b00647a343bb803210f21dcc0191b150e4600c8574805b006401643478d161b6204cc3590f2d02561a8834705c9008600c8095013100660108019128909e63e387ba804f080c15082788033006401341ef8a2e14fa0c1c3911e59059e54a818302ce06fc2a640198032364a0eac3970db5071e1fe84091a75060e0e981bd03aa349a0b4ce111c32071c68b41679c72070c72b412181e603b40034019803214ac4a28121030625743718956804f060c2ce4019804205a44a28183003215940a8859c803318c443289450306255c42186e312ba0064013846302ce120c20e80a7124a022c02d85630792359a0b3c48f02ce24620b4c021128a060c0ae859c804315140108541077d00861de83bb08de00842b280ed0a8220dc079800682cf0fd42b383bb077214c441b872d02ce07bc0b445a58a6218522b1c5631085167648886e912ad155e1b783ae87f310cc09b418387f2055c2ab83f9029e13c427584e30b3a24f4498891910fa2194492853708ee14fc3ee87df1d761ccc0d1813711fe060c473455789d60fe40ab814f09c6155c0ae895d0dce24422abc5310b0224f4498887d10ca239c0f3855687f313c427584e30a7a16d41fc8565091e16942e3893d0a6e170429f45c78a2e144442d45c18fba3aec43e81a30b8209844164565877600841de80270ac917063ee8ebb0b8207d4130886c8b8317043468ef7118117062ed826111810fe627885b500b61704057846307f116d6421847d12310fe648c83bb077216d481983f90b87100469e45c18d6a02f22dac3bb077239ec2448e928b6714fc2d8c7bd0fc116a61d1827a8b4b049c29988368b3b145c2898858895704dc39d84aa8b170e5c13d45838a66027409e457d870204f22bcc5310b0110d615e831f0cea10d2090c1270a6a20da050c0a10241159677b8f30877f0ef41df85648a57049c29588368acb04a4286456390fa02cc46a455784c223fa244c4070911151e1558181047d142e0458d968a0f15642b1861680e3035403844f38d521d5226dc47b176112de772853e87370eec1cd449f95e22cdc1418b94893b0dec2948f9e892f108c78b449386a60d3c187448d85ae3a22239c343068a046418744698a160ea222ac455136611dc4da445588fa11ec5cc41d783ae347469b81bf1a51075e22a81d70396385a22ace250382391221fc0ff01f21152219cee30a7d018e211812902fa02bc05e860b0c0a18b403144258c0a1092218c60b0cc21b52210c53d0fe50fa61c0855686570d7c19543e386fe162a132c38d04c906ae10381aa801700fc00542cb8596127a01ac0350019015e3b7805682270da408940938b1e024a1e8c36902710cae1b4832a878f02cc21043c580360044052439f8ab20fca1c9c37b0da902a6011801501510cee29a86d4866b160c7ac432b86da2b52183c517100508b676b822d08a908c608f8230860b0d7c09c42e38a2614445bf4109893a042216fc5910cfd0b4e6778d2b01ca34ca163c8810522222a0e4c37b20761b5208fc11f058e07240ef8d22858f047c69381c51a6907de0b6816f03ed09b60b6826c8133026401640d185820e74187401380260044068425186ee094215bc7c5094d0a8e28a85170a22284a137c3c51ce909b60b781f084c7165c1eb41458e7a051212fc2f905c5078e1608f50839f094c77641cd84be07340e781c303b6151a0e6c25f03c607342a341cf9a2e073c708425f84be13cc0df81d70a8d097e7118e150396346a12ac6390b36199a118c4310462)) (q (ReplayFast.packedGroup 6 0x4c415684e50465021606b802501f202b407685050a6202141d681c4815b035c03a8561002e0f7c05d852f015902ee06b80bb015b02b404240bb9ffa02ea06bc075004a158400b848b1eb603e433e816907b501d60748025035e10fc05d83ab075a01d47fe40bb804a03e406b827f042e02ea06bc17102da035a05dcfa7046602e4486823312423bdc468838704c222dc43088e3017623ea119c90d07d60c2a10bc15f004906be0748025087e02b40cdc21709de0212056c025075a0ab405681ae810b15bc2b485610ae60212074c02501fe00940af802506e60ab411a80e904660aac150890d0ac215bc309802504fe0c2c374895304c2227409885c911f624b419084830a6a21841af870b0335120e36885810c8a238c090815710c10c2e2b0856f0ad215cc18540e98ade15a42b085731e0603a4042c08506150dce01280f90ade15841b98616881f023c207811486e715bc2b085a51de905a627283de804b3bdc012837302d213bc10b4373804a05a42af808592b21b9c4864025804a05bc0b683ad05520714042889c842f159448640758a0a3b62012c8d1056a0eb40e285730ac215bc2b4856300ea005c0128373014a20fc0b488b70ade15840b68483108e02cc6108bff042e185401d448381122ffc059887888ff3aec2d34373824e0dcc0e241af807607120b4c009107d04160b7816d02d206bc2c340fd820a03f219dc3810675114e2c7858d0d99111630f8268835f09fc0d74431871a140a20bc403091106e61bd81b881d30dfc07443118d1a0c421eac53108610cb61a6832c872b026c4fd40538716014a163c1bb0a9d015e3ce805685730e2c20b419182560642116c22f045909f61ce84c0832b0db40ca40938b1a024a0f0c39d03c104b624380491efa04b409583f1004200b41ea8dec8277361c09d85b484d3108c2438470847716d436e421986ea0e5c109c5bf1b2507de142844283a719cc0cb41c582e205cc1cb8356837b1acc36c41b982e605b47f141af82de05b40b481bd03a6348a0cdc137038a238a0a4c38905e2068a074c17102da17ba06bc37f048502ee18d81128053022c221400980520dfc11d80d30ac6148c00483970742157c2f080bb0106243443c88d1019f0a2c22140bb80520dfc2b180d3047600241cb847e801300a4291837f0ac608ec0698017003e12cc76c81630b4600f406b8efd0abe084c449886710920a7c2f0808b08860022014c0d3002e009401480a5096602ec1d58006817700a405d80d3002e00940dc80a4817709b401480d3002e0094052811d0ad215840b7816d113a059c35b85e48053034c2b4856102de05b405d853101d207dc211802908a6120c06782b504f900a605d853101a608ec07481af084614342b08017005211140cd8f1c805302ec29880d3047603a40d781f70cfa05243688343084614342b4856102de007c014857302da08644a9827b094236541f9866b097e09a413ec26d0bce059c44e41498a62108c2868561002e05c4014857302e61b247958357094219fc0a48004843308ec01586e901d224320fbc23b01a603a423f41b989660e8415a40e99dee17c41d583751db202ec06985f105660e542d683750a621b440dc81f7090615a421740bb8ade158416380bb06ea0eac76c85050c2e3ff205dc0d30afa158c1c085c706f60e8c15c8219058e09fc0b781710176178407480b104fa0ad22bec23b01a611fe07d816285730b1c06982b8843308ec069855e8177171c11d871d0e66086405d88dd115208844284219923a215c457851707a102ee390879b0e3a1ccc11d8425109602ec10c885c8177034c0b7817302c6215405d847f10a508661ba83950432211c427816b8a7205aa212c36500d50c062e088d90642235a163c26d000e0b1c11d80d302da15f429a852f0b8e058c2128881112e158c1bd86cb0b9e0c022bec26d000e0b1c11d80d302de05c40b6857d0b8e058c6b48d6d084a226444588811126212423d83070162158c1a1837b04e6222444182d50b990b1e1638293051e22aa0e2c37b0389171e2ec85c6847708ec27783430bee15a42b986dd09ba1a6a2fbc23b068605bc0b9830e847714a427786d10ac215cc0b9816d09ce0b94336421382e205b413f85f104260dfc11d45f182e205b41ba823b000d0e5609483948bdf184412145e188f62482221c5a70166110a2ecc089011622ba2ebc6b305d5175624884aa862305bc0b9839d0621174e14183a88ac704a42b145038236140a2e8c283022517361c381128acb256437289528ac70e8c76c43eb8dd2254a180cdc11ad2085c6e54213921a173441f41d783ae084c2b18de684270c042b28e3883af397c2b28dee838b05cc0b682e4800f0e5c00340ad83ae22da003c01702e2007c0b98025038a0dd425983570002001c2ff8d8f0159075e4ac8601124107160eb83eb116e09b41b98017004a227410981c502ba0292109c16f02da085c10985d2838b05bc0b68425042205a40e28d6a884b05bc0b68d7119da07046b643eb82e205cc1ab815d0ba1075e1f5842502da05bc2b785610c2a075a2e9cd1502d2072c707442582de05b40f8815d10450fae0008ed907d609b4212889c87d715bc2b0861506e6005c01280d3014a05bc0b68d791c3e38f472c81bf04da0faa2e8c017003e009409380a5000d0e561ca83751db1) (q (ReplayFast.packedGroup 6 0x1b8c5e3420d8bfe103a102c73f0e821bd43be824883fb0dfc0b741dd87c603e636e868301f1066e03f8070832f125429786cd0da619841a18349033617e436f415586fe148c1eb82630b361b3a040c1dd040a0c5c0cb830b072e020400380bd0ce6189c0cd893b12460554420853708f60a52040c87b06160e5c10281970102076e313819a810324ec1858397010219cc36e408183ba14e40fe830b032e020428b8123076e0ecc14a81db041a0cf419b87cd0fa21ccc3a38139028e036406b815d105508166c9830a832f156c2ac830b032e0c5c1ba80a304fa24cc1028555005a085c47442058ab60c5c2ac830b06ea028c0cb827d12660814040860d0b32182c2ca88bd124e023c10c810f05d623a213ec55b062e156418583750146081404081dd0a2e0ec41db83b5062224bc1b985550bfe16342cb843704fa1eec3e384a70d52117c74243738ab60c5c2ac830b06ea028c497802d042e239218bc1dd062e1b8c4ad4317832e2552102c30b03ba0814188c30b032e07744aa89230dc6256c1ba85310c161b4a00fc52f003e1b32185c19706160772102c47b02ba21020b8c171040a05f2053c0b90cba362405382dd8b320baa14ac08103ba145c1db83b3096e08320cbc31105ba243c2c5893b032e19cc14a815110f50a560ee8537076e0ecc14a419785ba065c487431184c223f216ec4e303ba1b9c4ad84eb03ba02041db83b3127624bc29b821711ca160405c82610a6223f449181fd10f602f405786730be6083403087cd07c61ccc08a88b8842f07740408137021e1cd43e3821683d7108c0f542b789360c5a156c5f50da5011615e831f00890a5608d81a31b22132a10bc3b1076e1444254408183ba020410b895b0102218c29a81af061509e629a81ae842f0774371895484270e8c34c8f2c83bb084c4a1408190c602040ee82171276162c487421792b6084c373894283bb3e9c08e893b0b2a05c2040c8630426055c14a82170a6e02040a6887102b207f448288f50dd209844934081842e055c4208537010211ec28983b1076a0b7407d4081856e056404083910a6e09e435d86e7120a11ec1db83b5029a14fc43787dd024a1e42040c159056e084c41e82ad042605340408875024a14ec27581dc856f21144948213129e144c29b847b076e0ecc29f87dd0f9608342628673029a21fc7ba811b120109e610985150a3e247a0eec2131256077446f421782ae0c441b98537042e056413c895b056e0e463738830856f04941da83b70a2a1aec3c787df02b21b9c29f847d09d2240a13cc27902b20adc1b9421786e6085c13c8159056f0534373886e84f3053443f421786e614dc1d883b70766085c49a851103fa24047ba82790ce623ac10683791e4a0adc3e642798a220ec41db83b31eea19cc10687cd0f8a129c346864912bd085e09285370d76145410b81db023619cc13c86e702b2241c0ee88da84f304941da83b70d76145427f874702b21b9c41888ef0b4e09e21b9c2130529077635d83b1076e0ed428d864b03b90c46109829502b20c2c1c0807f022d0c2e48786e912a90ade32282b6860314bc0d742dd810616cc21c42ad8426242c3728948852b00ac41e421382c2084a10cc3b1076e0ed410c42799f76230a0edc3b70766076a10cc519087209e425442138426243a10bc3b70766086210ac37b03c1084e109815310f5084e10b8923042a0a54372895b09ce3bdc291892f11a622e426e893b03ea167c1094107820e38b40e0429589de25520edc1db2051085e276891702b6218c10a8479042d09f61d883b31d021aa473e426d86461742135c3d907ae00441cf424587ae098c2cd86cc84773e9c08e85950ca205f40de4237869e0d240b742338c9212aa10cc1db0f9a131210bc3b1076a1064290850a842b057c420421382b6218a0fec3b70766046c26287d10e8e068a0f0c39d02dd07766f187b883b70ed41db878e83930e6440741c580ca206a003c39706ea14c400341c1890a19aa0dcc485097d001e0038212835f001c10c419b800e08ea09dc007027504b6003812c82fb001c11b4173800e16d2027c007009d01c60038070821b001c0864171800e15d20b7c0070a39008600380208033001c00c416d800e0722051c00701450446003811082d3001c0be4167800e0e6a0a4c00704f904c6003843c822f001c16e4105800e091207ec00703b903e6003842c81d3001c20e40d7800e0782066c007019902ee0038214815b001c2304061800e0182053c007022d00b600383c8804b001c1df401f800e0eea00bc0070721002601680078012035c0dc80068013035c0568311074a02ec1808009004a07f2004c0ad000e002405d8025002e05c400f8173051a0a1c468883f116e0e84053826a81af02ec0dd80250ad215840b7816d0bca059a056c00701ae02b40ac815d0b45035e0038009105e057c11983110176009408281b90601001e003819a807f00fc07e40bb804a09b444e4007804a05c40b6800706e208f42ff8001038902b6012817102da1c6400340859c6a021472781c11ab102160ed81c31a5101d61ad8148804b00942b78561010a01d430a82ad033501d603a80ad004a03cc07f8561002e19ac14a802501e603fc056866b00ea15a400f83cd07e61354024834f04f6057411940ad810a01d4012856f0ac2005c30b83db07be) (ReplayFast.packedGroup 6 0x140c6818b0006148c271804906e20efc0bb85eb02a21efc0838383016600ba0c6c4e10319063e5bc86e316ed063627180490006148c0c583bf09ea07542f5852302a2041c29c84d9079e056415183970dbe076c0e6818d045a11d4185834d13de0bc457d418b8ae201220bbc34d166d004e1548371045e088c0098ffd0d9e0d5c0c7818b07cd000e02480031b25004e1178223002605da001c049000607ca0aac59505d9004e17086ce8007012427182a90486118c23584e10bd611540a88013066209fc1b8820b09ea076c0ac8f5907a618341808155028605dc16881bf151a2a7c541831f0005090e024824303e5076e1cb81da879b0e340a2434d8dc62ce2121c04902a20d3413f84e3072e1b74313817302b2090c2a483d309ea0e5c1b881af028614147af424380920aa41b88243031e06340bb83cc848701241b882430c1a0f36271827f009205441e9434d80920d3415483c504460f3436e43d3820e0f4c3718a1f167200a45d943d397622cdc0148a1c879b012415484e3079a13840dfc53d091e11540df43cf97761b8c5de43cd80920aa4271853d077e06bc270848f099e20621e2c4f5070506fe2f581be877f2abc3718ab0873714bc79041d98a2614445d440db9b66395406d8d32812b060404a8ed0834f36cc0d38d84838707e41cd81f0837f00340e181d9037e39220e1ce7303863902170c2e106ad08fe6b1823e870734640d88ea1204212f21bec47b163d0d3e1b3836514010bc628b83f884fb0e2414582f08093012413e833b93560b8e37489be84fb0124090817184f60d2c1a3868b02e104864d580738dce2702024c0730a460124086c121015b1ba43738bd0809301cc29180ad0b5209ec1a7807909be012415183c5021902b603985230dce13d42d4902f04f62de45338b3907060a2c2d383bf1d762d7c3ca835b0af501ce26c8072813718b41ee407381360c9417180ad09c6048477b8143079a01ca056c09b09c613d409080ad16862e545c389ff008a2d92056c27d024e0df429a811d0a1a40e405686d908ca134a090cb950dc62e5a086cef700e729441e4853900e5026e37486e70136043409084e3079d048637386e9077e2f4419d811d1f4e0f74303802c821b16a45e881430799026e37386e90242026c08683cf9762136c5328a1d01163bdc0678b36821b3bdc345827b068e0d2c086817187c605c40cd410d943e2ce45d98a67051600a204dc1210dd204345ae8a6506b60e2427a8ef701360e6459b831b05e3093c2d3410d82421b9c27a8ef700fe09ec1a3809b0706189c0868b3916be299c14585a706b60bc2090c6e70dd2053427a85a9079a2ddc5dd8b5d17a22874306812106fe12ba1e6c0af017a1a440be43c99622169c52843c588fa2df21dfc4c70d161b6436e834b07ca05f21ddc1730db10ede145829315010ed614589ec876711ec505416d8a6205b2156c105027502b615680ac8757145428b8a0084fb0dfc280849b0da209f4369439b8b26178a173c28b164d09be2328de8825704ac1734003801a35ec13780031cd10cee29a837d01fa18b419d83ad009e0ada1ccc28b166d0e463738bb2864b11ec5c142d1a066105c2e18e7a84fb18343364225976a2e8c1e18bbe842b0c9411241d59d4240840ea41c193821b8c4df410794ce1b8c53240a5851200a2038cef7004602941cb8efd067a148c4dd807107360eaa052c151004501c60ac802387320854038833d05a2108c29482371dee143429184ed09ce041c13e80a51eda0f14011822b0381085677b8b8b00e20cf44dd839117562cac1c3815b142a0d7c20c87330f2e0ea41d98bc706520c8c5aa821516dd0ece24e8b5507630c6c1308b6e8733056c03842f5803a0fca168c15300e10b361f18060853b10cc21241178a260f0c29f85b1087501c64dd8071005502a63b2835b070e07fc1e9835880e30cf44dd80711dee0e445c586e9142a2cac5e3835f01522bac11081ff0e66167413087970bfe2dbc16880b906362d52054c52307c60eac1d180f880e30cf44dd807104ba2e2c088839880e30cf429a89bb17161ba45e3811700e202a208bc14d14ba0e445958443010603ea054c3a10702049c0858117023a3e9c32886590a0e041414e8671059a02a407d41178702047422881170ca20ec2038c3e300e20bd41d8c1050d12361a1d6c60d0c0e005a1d5cb2b142a2eac0148a5c873f2e2c1ccc6e9178d0cf65e4839902c23bdc4dd839106790e664dd833d07323bdc595828515d50e6619e839906e20fb21cdcb2b05122aa21ccc26717810e46595828b17150cf610b8bc8866f0d9409c402988f600a2124c5a71d761f7429c851304910c2e29c80730b4d085e10b8161042e2e2c277830a842f085c01589ba842f1b9c77b89bb066e0cf410b802a867b05444dd81590056285419e8390857306740d682b90c3e19cc0ea439194ba14e45958aeb078e0dce79f8220867b364c30f8261137600ac2b88b2b16de2aa452e819d0166159c2d3433784ce2e2218bc317011a022c4ed431795be02245044081879e3d9a007c081001d0c4604086f086171b945e34295895a125a13ec07b1d663c0a083c0110026041a0bcc28b070e07fc0bc810284cf1b9c5c54201853e0802031c26700c5097623d8baa849311ec29f42198b4e02cc1c781ff0e861db4284825c842f))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca0b6c4330831031e0638991018e01cc4cf814d12ca0dec4c28193017208344da40c780e6031c57c814d13da0e9428b84e3004614dc55f82210e661f7c2c0853106fa14fa063c07302da031c039816d05160e1c1d284e300462b1c0ff822102960c2405780bd0e621ccc2ff8b3f0c3e18b431386730ed21f2c3cb801f04b20f7c5a882f902c905b605c80af017a17cc03081558b32175a0a5c1ff044501ce039813b8dce2ce2039c12b00e604d61d18079889a03e2039c07900e504ae3738b5e818f05344fa407985160e1c3738af300f2053450f4079815e187c11087310ed2102c7b8407780ee01e204fc4230a5a3c7c76d8ef481330af40ce81a30236161203ccb8f16ae0f140278231013e09fc03c8a63026a0e240278075178a09ec0cd83430b06286a03cc04f0462098403c82ab054a297c09286bb013101e61e280c7009e08c404f827f02562bbc5318079026b09845ba4079809e0e2403a8bc5033601e450d412b809e0ee4193823104fe098452f838906b60ea43cb8779009e08c410382bd00ea2f0426b8bb7032a10da063c20b05620e8409580c7029504ae027823104160ac48178a5f04c22f0413f807516e103b628283d31175013e027809f82ba0552027c531009e027c30880ec809f013c0ae8b8e8103094c2b5861680cf189c36782530c2d013e027841101922eb2027c411175a2bb45988311009e2dc403381ff070e0d740888bcb06460f7c3ca8ebb047e068c05881911781013e0278067829e297a027caed166207fc1888411175a14c4027837b00ce1d8c7c086d302ea04aa033c04f05820dec2088bad073a2bb459881ff0622019c0d9404f88222eb4598831115da04445e5838706ba2d5c02783290751013e2088bad15da2cc41888157142e2d5c27a839d03fe0e1c3ca879708921ccc05881370102013a033c0b100cd04ae2ff85a081531ccc1e8813509ee02a2078c0f10c0a182c15681730cae0ada078c531072606ac0b686630c5e04ea010c5310846121c0c8812b018a008433e80f10c0a0b341dd41918a62108c24381b70cd604ac0f183f1004203c40be817309361c4c286416784ca04c67dc8f708193032413440818846121c23781e308460d241a2839d0a620c3c1898119017602040b3404f8f2a1da424381b703c604c459281ff08460e742988191009e04c4157835305921342098c531009e04c205dc6050c1602ea0a4c6d10da6165406b413187aa05241cd4067890e108c1ce8531036e11bc0278191062a0c4c03382c90042121c078813084d318c41344411874a10a40aa43d3809e1b72188c28315d909b610680b882ab05545d6409996622bb45ab809916e1092e188842a847f3aec223419786fe0f4c32e8e6682ab05545c7417184c208c20aac15702e2065c50b814f02ae10447cb8a5f03aa2cc41258b7102aa2f04271823082ab2f3435d835f0346046c39f8ebb0e661e5411f828701062aac0aa8b5700ea0af418d820483370d7c18d83a90f2e1ccc0cd424b84c2092a0cdc13709ae2ee20cbcb8f0666285c77b8aed081e2cc20b8cb8f033613d421b826d02e2026c0cb8bb717962dc40228b5707c7050c16686d90d2205cc1d68d8c859b189c07e817d053305cc15b419786fe065c30380a284db10dc0cd84f5029e0a6477b84e304d9077636e80fd1ccd066e21c8157029e285c21d843d002f0f8c1bf807f03ba066c1a582cd1b1a005c36742cd8a02181c1d686c7059a190a21ecbc1029e2f2c52f8b71086210d45db8d9b16ad0256155809488772f045768a5f083a2dc2136caed17962dc41368b30887309845c784371782053c21c837f1796035c2ac855b0286028c5ab8233176d10e677b80d717962bb40ea8b310506103c08985ff065206345ab443782ae285a20ec1b5022908ce248823282df0dec0b74287870e0a1c20e442d8c9612aa20ec32107510fe61e18d7c87db023c2a8811481330e1c18d82bd01320f7a1a8c28300e908fe290830482ab0ddc15581811da2151c11f835102a90e461c88b8287d70df44c642af873a0abc37041498caa19840a443e7960e0f962078ace87bf0d741c385d287bb3bdc57c426784ce2e321edca1d0dc6287a1eccef702ed0f5e0a088f087a70ddc32e80b907c6181c2a643c581e6016a1cdcf5502910e0e5978b2307962cb20edc1db17050db64da903715c50d5e4ff86e91439030e56986e915e102fe05f80c300110d3e53286e914a10d365b286e916ed0cc623d8990863f3b8c0f74301822a11dc21942f195d2011456742a38bfe0a8a170c6e31761087e08a808f043d09061b6809101060ba42a18240858f2bcc3718af08553048c39c9036854719142aa40178ca2005a046c0c51dfd022e151808b011a2752151c48112c1090e26d89be82830504024c0d3009108c6086857e845f0d6c1a74071800601c2116c247058d015e1ae805684470da42ce41f38b56188200cc52f0031076e3748bb083ab0e1c1c48a3a839b0dec01686d0837f1ba459b41b19b362d0a0c6c37b0cc61b3a0c5c02d0d9d0506588828515a504e6263865f002d01260a08291157d00f61cd8e36805f0cac09c400380920dc40f2818b078a01241cb858b0316000c1b883af038225e401e80130aa60732001c049093213840018049031600bc0c6852309c60dc42f583bf0f7e06c4118402f8006) (ReplayFast.packedGroup 6 0x5f2017c53d02e2055c0a7802d045a145c10381a30e7e1ccc017808302360e3404f82430246051423a8097172e2ce40cd8056812f055c29e814f005a081c08d822d0a2e0e340a284750656068c39f8733048604541c8802f0106027c091810d0d761b9c58881ff0dea0aec15e8b4300fe025c1dc8209020203e406283431dfe0ba417f842f03f1025e01681a304861d0c3b680970162084a04fc53d02e2090c0ab814f040e03fc04581ff005a08b4195851703461cfc399802f01063aec3ee87950e821bf43a1876d02360e34128839104fe14dc29f847501e606dc335861f013e0f8412c84c9084e0bec1d48b86842700b40d187410dfa046c37381b70cd6027c1f08427170d03fe0ab802d045a145c0d1873f0e6600bc041824304a20e4413f81e700ea2e1c07f80f304250946016853d022a1cc475d81a302e2081a121cad30dce2bca103c20716f108b64ff86e7143d08a635d835881330e3c04c421d8a2e0c0210dc1751dae087410d42058346046c092835b00ea0c6c15e820481df1244216405783463aec3ca87430eda1d1408d8389050607fc1ef805704ae13f417d80ee821304240044227977a2ac4087809516bd088e160840c843f11dc5d8421786fe14bc0a4412986d20fb204bc38b0251008604b8020826712ec09940ed869203b2003c2cf000d08161c582048427027c0db420f857a0e5201ec4230079083608a8ad284170af41a081a283d3145c28989c4822f045c51d41d993c2083a0e9ce75042239520e6c2bd07160aa20b9c17313d9061631c8184837f1ae43d986d8836b042c0b141b386e607d20cac1950796058a0d5c43116c9067e2ee819e831712b40264183973e1b8c5d040fd81fa07ba09ac29114e90086150820306ee1e9a003c021000e057403840078116019c010813314ba001c575816b0269001e01081330306001c5d5418382ba0cf209ac15d137504ce01081350116062c0c1815d0265060e0ac839705b6057436e827f00061a540d58029130a07fc1b481830bfe087a0d5c96502d6277a0c5c0210116019c0c5858b020d062e0ac839705b6057436e896f04fe000c34a8a3303fe272411185ff030504d609a8021011605740c5800302b206ac3988ebb0b4e26d20d5ca0b0a2e0db20ccc2851ee1062e00381338b16000c1c7853903820b1c6c983c7016607fc1428132826b008403384e314aa001c083412983fe0a047d8409b88fa0c2a010c08b0042138c5c586e7179215e405c810b175617fc50a840f032e2baa016ca510dce299a010c08b00ce0e7c29e8231069e04a409a86e902ae287401081db0136060c2ff840f0186050c30383ad005a0a620c1c37b1b1a062a09ac53d0462366c5c3851102ae27fc01081db013604d408a83e3018504d629c87330fbe14fc23b84e116f9008629e8021046104a629e81630006030c1a7853d046214d47d3813502520b8a09ac53d04623e9c29a8003018626ac094c16b03b6181404d81cc822f29441418a328117022c57c40d186620faa045c13501a20e5c03c813501a205740ac8067011628ec2c583970aae09fc10b89ed157e26440cc87311d76068c1308b06811704d4068815d02b2162c34e8067036a060c28b808b0706045c0d590370e623aec0d181b3025106ae4ca83cb131d045e56083cb1571022e068813502b2057403381b5030614e408b81ab025209844c484a3072e155c0ae82b302b214f405c85810cba15e413082ef09e202ac580837d1b322bfc247808b07f106ae1c6811b03a613e208bc15d0b162cbc4dd8abb017215e404485ff09e22c6c08b8b148307162c4f8896113d2060c0d5857907660e3408d8511028906d62c58a3d145628dc4e189690af214dc28b903706fa0c7a0d9c3cb04c22c0a0d5c9f10796279a0c1c26113c504d60c18134833702c408041838dce2c4209ac0d10306065c09a418381a2019c0c18a3b026a02e42ff837b0cba1b44298819b157e27b458f826109c604541f381b51655066e1bd865d0da214c455a89e516160454398826109c63aec113411788ee045a0cac3790961060e068810b026b04ec58940d180ce01cc51d8177026a2cdc1cb815d06de03b416d8d9b164e2cac2188b070582060c06886970d260acc0a1825081a30dbc16d80d103d23e0209ac1590a72136409a89ed02ba001c0018b1f066214fc3ef8733022a2afa09ac5170a22279a094c261161101ce0df8b1080cf019c0398151162103f6771822080cf019c03981511685033623d8b4e81970a145634067829e0544033807301961a741bb83a3025214f411880af028603f40be86cf058a08a417640cb826a2e52033c1510a7a01cc0ca8067058208c41bd80bd881a035a033c53d019a0654086837b019602bc05e80fd00cd06561eb83a3029a06541bd865d01f20b74367419593fe048402d80b1032a11f40c94195860e2b4a066c00302a20f5c15a85a90426116402d80b1021203340c38b9516ca08b454c40cb819608c20c9c4f116f9052e142814a82e70a0c4ef40ad86ba0a0c22d4073829e02b403981be815b01cc056816d8dd22d72056c073015a0b8a065c37b032502b6056837b00e6032c03881931b36053437481d90a6e0e940ed824302da2872065c0ad00e61ba40a6828b06f60e940618a1d015e052c07e80ca815b01cc05640c78f2614fa039c0c7002e)) (q (ReplayFast.packedGroup 6 0x259401e83cb1372079c022403d803e26444b780190b1626ec4c281ff071e0d8c4e086bb007a011613089a4807b04941054019807a007c29e8045046201f400c802309ea028c1ab8071015e187c061834d00d63bdc03940199dee14dc022853d046200f403e83570a2e028c00c852303b611ec14e4019808a14f4118803d00fa0d5c057861f0146007c1eb80c304421cc43b48019166e2e540ff8387052d006629b8045014614f4118803d00fa0d5c374823301fa2e1c00c8324807b3bdc29e80450462029408e8fa70b2a14d4093812f069e028c00f806d004601c427a803d172a2cdc1ca835b022d00f61a780a30a7a08c416786e901862c440b5803d03b501b6022834f014614f4118806d0a46076c23d851301760c2c59b40bb8dd20c2c588406d80da011400f83d70a7a08c405283810a6a0d3c5ca807502920d32036c53d008a08c40528fa7069e028c374843501860f245888b6502d61d0c059838f03b61db405d81990c3e01b2052c04501e1028e00f833a80d70e2c11087310ed2102c0cc404582a205a413c8ef700d60e5c022801f1dfa01c429b81690a46028c4b789c9149228a40f48165057a034429b86751476031c10a40a380d60e5c022801f1dfa05a4291807102ce02945bb80a3166d02961678435160e2dac54980a5005d059e00f817302ce269c04c897a80d7011424c806a81a3063452b406b80d6272400f8169008a01c45328233042e296a035c06b072e011477e81690a46034459b8aaf143a02945d840d180d605a4022801f0a4601c41ba81af042e143c0bb80d104fe1efa0bbc3b3061627b2068c233164e00a45d3406b803e01140b48965003e01c44df821702ed011677b8045030605a413c81af139227b4287853107660c2a022cef7030605a403581af0a5e14c40688a4914ca011452d40d18a2e04bc00f853901a2136c0ec831f066d034600f82f104420644398847f01a1064629c80fc80d713d40c1816906ea1efc13f81af0a5e14c40358a3302ca03f429b8a5c82cb11ec52a406b825e01ac18b825d08862caa035c53900d605941be818d863e10920c1c169003e060c13c8964830705a400f81af0a5e060c4dd84f5137e007c4dc80451349060e00f89bf02ef007c11989b882e7007c21a89a482d3007c0e081070a723bdc0bb85a702d21cfc399801f0382145c09b8173066e10941e7847d0106060c0f582e1176505ce75d87dd03dd05b616383d9003e07042d380b3071e1d0c3b68509033105a60ac83da80d70f1c79f806a82cf262421a899282cb2c841198b1880d70d9403581b3026e2b720a2c1ff0399045e18d827c81e3007c79440c98a7a05c2063c0c70f01007e0ae8117003e14f411881450dd22f1c0b280c901e2043a064c145022e007c3748bc709ea0d3418d853d0462059429180c306ba0e140a7834f0192064459b849f01620f7c0ff823f0f29059608b801f02ca051408b815706ae007c3748bc7029e0d3c0ed851309b214e45dd81370e661f7c2708b9f043e14fa078c0f1000d05160a2801f022e0596095810e828b007c08b8b8b09ea055c0a28357069a011426c8b86828b2e5408bc4e3003e045c5aa812b9dee001a08bc01f022e04ac0a2814782222eaa0a2c1451dee2caa0a2c157142a051400b8aea828b0e1c14183b1022504ae00f8b8a822f007c27182670dce2f2200fcef7003d043e0b68b42820304ac5a1409d813a2d92079cb870dce2ef200fc15d003d03ae5ae86e316bd028e04c8435155d00be4f689f513a60e5404c89c8803f007c374802f02ae03cc59b8a1d029e0e1c53280a316ee0e7406b86dd01d619cc5ae8101177605a410b85ff0c162bc420781da8203145c29b8491026e043c39887350e663aec3e587c70fbe051c26184a90a7e02c41f083c107ee11d440c8b9f08a6107a051c01f0dd203cc0a78a6502ae287401781011776366c0b48b5d07d201d4339849f0db20dfc303862d014504060d187410dfa046c0f3816516ba19cc1bd81dd0db103ce00f802f02ae053c0888261002e13ac056c1d5022e043407980ad020202e432e85ff028a06fc33984f902360f945b5414595d2103c5d34101969e2cfc20e8ac6815b040439887370e663aec3b3879703462dac5678b6d011e0f7c2ea82d7015903ce0798a5504da28ca08bc1d5072a28444e48173023601d427c89f50ce602e432e81be822b296c2ea8a42821b28ec583808b03ce2c9a080c13716da0d4457440f386be07545248a5b022e290c18d8468803f03cc5b2815713fe00bc29b839d04c22e5406b86dd0ab2156c0758b4304662e1c00f80bb170613a410b8b7d043a2b4a075c2c106f6063433180ea81e7055c4ff802f029e29440d180ff0e7e1ccc0798b83002e083207fc1a30e821bf408d8537172a19d4765843503622e1a079c4eb0af22e1c09b8b42812f0e3c0b3402f8a7a05c40a7802d040e068c75d87950e7e1ccc0178157045a145c0868097172e0d7c75c83051672020c14384eb044d025e0a7802d040e046c0ab822d0a2e0e340d187410dfa1df43a1876d0e7e205c399802f021a14f43738b1101e6025c07f8b4303ce027a07fc44d06ee03e41fa834b0481026618e8098812f09fc1558097077103ce08686d90ce6059404fc4eb170d025e0ce861f04b20cfc18683030ce60c7436e8b4306960d0c22682e90ca6) (q (ReplayFast.packedGroup 6 0x584014406b82c22e0a034c9b3162e0a2c5be40678a4e3d9a000c355069200042ff823d07dd015e027815d0462015c1bb844d01f20d2c03381bd05d1015e0ae815700ad019e1bb844d089e05f2015c02b00d2290a015c02b00ce13745aa40678a7601dc4cf806b1686019c4fa802b013e1cfc3998419169e13bc2738b5d16a21b9407b8b5f0a462b1a04fc077133e0f1c1ee407782be00aa001c00300ed013e001804e813b000c199409b800624fa04cc0031799025e0018bc08117000c576407d80062aaa03cc003166101d60018bac80e7000c50b407180062dc2036c003179501ae001816116ad01a6001815316ad019e001815b16ad018e0e185ea80b7119c6f44057808a01460018b8e808b000c0af804f179a000c0af804f008a285c5ab805102e22dc2028c0030499012671c87a31ca50116022815f04610116001815f009d00f66958e5501c635d2017c0dd1b5900b606d80df01ce33ea015c00316ad00a600189bc803f000c52f401985160e1c12781f4802f056c009c00300a1001e0158003800e0064009801f000601f40858a428027006400b8003005215e405c865d032e06fc341801300ce02bc0aa81048053001c0384003800e000c00c806b0059007e00380030a7a08c403e834e802f001c001801900d60d3a009c00301e1001e77b8007002600a4017803d027e000c00c801f0a7a08ec0888261002e138c0668195015a008a01ec00300320c942bc8b42805f004c014847b08ea04fc0018019003e14f4080839102c60de425c8533048604f477b8423011601a430f802e8053001c09f8003003e14f409081b50089004e003813f0006007c29e8049036a00a400980030722144c77b803c8093000c00c8101000e04fc0364029800e000c00f8121008a1604130850f09c6025a009c0070006006400f80290af20484024801306f214cc09e8083019e016a024c01f0052000c00385790242006402b8379097214cc12180490279015e00f80290006001c2bc812100320eac0314029800e000c00c81110201001e0928003003214f40518231021e0dec014847b1dee076c04580070a4614c405980c302920d3402b80fe8053000c01481db0a26006405180638616016a014c0030146006429e82310a46030c014835701f6012604181f700b500a600180c30032043c0518029025500f600c830b011500be142802e8027007c2108003800601241b7839701da0b6c0098397014d004e01e81430026364c074845d02f900f677b80490006007c16d801902660acc1cb80ed06de06bc6c980e90a621b74313862d0aaa018c30b81890631000e0018151020e012401e8ef700e5000e0248075000600f61cb80788007007c03a8003067a0e5c024836f0032070410083af01163bf413f85a701660efc3a187410eda1df401e818f05820dbc05e40759dee01d204bc9a51e0e0f3203ac16d00e70e5c00f80490aae0acc1cb820901f1012602480718032290c035c0af0c62019a024cef7008a01ac00c808b0092148c1248b4e8093011400c808b0b4e1cfc399806b0092088413c89f480d701ac1b881e5003203ac03585711516011400f858b067a022c2d380b305121d0c3a0876d0efa00f41308019167d01ae00c805b0032012402280cb0431016e77b808a8093006456340458032007c4cf403d82360ae2014c53701f9006677b803d0052006400f804500e601c4057807d0222005c15a8049015601ac23d8f0d1aee118c02d406b815e187c00c8309007a01f45058b1f16d601ac5714073808a00f40148019003e26441c3807100fa0c244b289a50636044400b89b507ae044c4c24071807a00a40368018808b00a400c803d008a01b4057861f061201f458889ff16ca01ac00b8ad280db007c29e823b02c50116014801f135500f677b8045029a0064014801f007a01c4116806d0dce03bc04f406d805208b41178019008a0c2404e801f02422e5c59c828b070a0c6c1d487970e6604dc27580f2808b3bdc014802d003e048400c80450a2a1b9c588809b03250116014802d003e00f403881210a7a2e5c59c828b00ea05c404e403d9dee006401e830900520274057861f0486007c09080450dce2c44035814d045901165cb8b390636102c0bc403d805200b401e82071dee00a4121801f024200641eb806d067a0d1c30f802f008901b61c682bd024a00a40d180750e7e2e5c1148b10808b04ec588403d819200a60a88159005100be2d380b3071e04c2014c0190052005c014801f06e2104c14f80710ae20b3c022802f0032007c038803d14ce03bc2758a5a807b006414f827f003e01c42b8803d1b2613ac30f810d0b4e02cc39f87430e661db409b81ad16da0674552404584c20062014cef70032098400c804506ea104c13f83cb0d8200f42c583a50d3a1bac40e87f7005228544ef89c913da0e54508806d01660e3c08d86bf012e07cc27c40298796162c0398a5d165600a40a34073859e04340398a33022a0a8c0a54073836601ca022cef7003e00642c5833d007a011435d851506ce098404c8a49139228cc0a28a3a81331aec275807300da04344f64073959e2ba40f389de80db169c39f838f024a06cc1078358808b2bcc5338a1f03662ce201ec01f003200f42b8897906e225bc2c589bb08260a7c4c88099008900f677b8159003e25bc00c858b1376) (ReplayFast.packedGroup 6 0x56c06984dd004600bc02f80630bc6094c2ed4063807213bc273815b01a61374011802f0b6e3f3a02fc1a5207e018c2dc85b7039100be03a802b005e08cc1738b86809300e4012827f005900ce5288b8703562e52016c4dd09ce15140fc81fb02320122012c03300d600e40ad84e7004a09fc2a2854105d63b5c01683a7153100b6069802d004e0cd402f8f66806701ac01c802509ba139c2a282eb1dae00cc03b811e806713bc2c480330bd216dc36c406b8072056c27784dd09ce0094038806f00d615146aa8d3901ca077c0e88cf31ab6096c68f406f805601c4069802300de17544e9407180e200ac0378649155d01c6149806f172a19240154025804a00e606980730159009626e84ef004a00e42ed81851f9d009627784e71eea01c4012861d1dda0ddc11140778232008203ac399172900e606983b7007101ce0a9800280e301c4149828f15a501c609a8a9880df2e1c1498aa480db356c75280551d3900e654c80390051001e203800680d701bc003406988f2001a030c405000d0166201800680af1004003405587fe001a029c3fd000d01461fd8006809f0fdc003404b8812001a01ec41b0079005e0ab801680933b5c010404580560284569403d89ce1fba017c3b513fd00b601680db005e34aa013c03d004e0b4a01cc29305122c42013c0e701c235ea010c41f00ea001a00fc3c3000f001c5be8161015d001e001815b003e28140038013173e003c77b8003074a148c004802300420e1c03489b315b6009c39f879703ea040c5298329074605bc0154027800e148c56d8733011203dc0158d9b1735002626e8002800f000c004800f0052006477b8003000e054c529401f8026007a010cef7162d007e5cf86e51741004e2778002801f057c001400982b62812003cb1708321cc475d83a501a607d401184dd0025001602c8ebf0145000e0578051015201c400480070052000c03c82a500fa0c840a7801f070a01dc035808b06d6013c13f83a9004e08c2001c0070052053c00f80990246001c0148009015e01ac123808b03fe02a40388051070a01dc1b58003059e1aec027827f01360014191806d0072008439884e3012e046c0d1873f00a61bd405b82bf05ee13e400740398116006404e840e804301dc35d80a900e21e2c1798048800b07fc0548071070a01dc1b58113075200643ca8797090e3aec11f87330eca068c0588091012e06dc096800503c6020c316821b0dca0bac09c806c8013001c0548071015e01441c28029009e01dc1b08045005600840a7801f046200241d0802707520c8403e819f01f1009e05480710f2a3aec0d184e3012d00260578051005201dc0ab80730042009c02581f102ea01140158f3b011601e40ff81290032013c11880a900e2108c243800903f207c40c4818705fe00e423880c1018a04240e240398c4e01840eb4009805202bc028807702ae01cc0108027009607c40ba804500563cec045807903fe04a400c8487084606240c380a900e200e4237846d06460304062862702fa01b400480610ca60b2a025c029015e014403b815700e600840a78027003e011401580a900e2346401c832300da067c02587311d76068c04b8347098e05f2025c0a900e20c8c03680770122020c04a808b011e006468c8423090e01fc046846e809301e405480710ed208fc12c80b1088900e601480af00a201dc0ab80730042009c0dd807902460d8435d80a900e20e1404d83a91a56394c3cb80550e6613ec04880570072022c04381ff04960afc37a402780f20d84054807100fa0c8419c819d050e3a846ed841500921e5c72d8e571a561ccc2008feb012100860a780af009e08c405780450056014405983a1009601f4146808b00420b0c10180bf004e09cc3148d89089a0ef2025c0b3074202e4057801f008a00ac054807100a20e140d4819f1b1240bc082832d012e361c13a811b034219cc02540b3815e02cc02840b9815e0e9c02840b380f20a0c0594045815e026402882cf025e0112059c057011502be003815d00510226091835b011102a60038029009e05740b84089811202a2056c01702c502ae0fd8f8d03e102962938724814716bc3ed407580ea0b4420b81c6813f37a4115407585a201d420283f71a9101d669f83ff1cf901ae0af8056803302ac0358bab015a01d400c802b17062ec404f8b6b014a2e9c3728431176629541d1816e813f01d400c802b073a05bc051406b89ba01d200cc2cf003201ac03a4019805601d40af8019015a2ec200cc09f175601d40a98a5500520d6c19480191dee2c7a04fc075013e02bc0568bb1065201d40ad8a0b06b60e241d487970e6604dc26c8ba6815f02b45d8807500520a441458ae3163e0e840fe80a2815b13bc03a40ab82c201d2053c15f005102965b58bb1014a00ac03a815314aa10d426c8baa814b2e0c5d88d9b01471b945d9409f82a6295204cc15700e501de0278098805301dc4b78153005101de01481610052029401489ab00ee005c4b2809f137e08cc27389b8813f005c4b2807704c226941f481e70ce626e436e85db0686264425882050d76270203bc09f137e00a40b089ab014600a40158077013e26fc1bd866503c226e44d28431014b13744dd40a38dca270203bc0a300ee26aa051c0290056028c4e0809f0dca26fa051c5290ad9027e277802880ef)))) (q (q (ReplayFast.packedGroup 5 0x23e01d8089011b0a54045c07300f6011c33f855d0ab20bd4250408980e20024135406f809600ac743403580de340a016c0351a9e012c74c4027804e00b403080551d05021e02b80531a05020e2db800c80b3343c68580591a21017e6ad805f1a85019e06c80288007019c001407f9dd6000a01ec03d000501f6757800280f702940014079846e000a03bc1b9000501d67a6800280e701ec001407189ce000a034c525000501462768002809f121400140458a82000a021c527000501060c58eb2807f00fc0208d5700b23572020c00700c23a9a01fce8f1a8a012c745403580a6015c6ab402b8a8a000a012cf03000500362f5800d0bc5006600c8028804717ac00685ec803f013c028401980d20062006c0030a8a01c42c8858d0b1e177c0018f4d00ce003473a8e771cd21b0c00c801f09ce2ef2006c58f0b1a164c0388025000616442bb85df02c209fc00681bb00463aa402282d70e9e37d4295402384fe00340dd821100821d343ba83a700460a6a012c59300e200342c8858d0b1e00ac0128002805706ec73a8e871d52398c02186ab03da392c12f8e06804b16442c7859300e200340dd80251cee39a46f9803f1b9900962c6859100ce163c7a6859300e200342ef85dd0aee06ec03981ed006a00942fe802b02fd00962c685910b1e3d342c98071001a17740128e890d860b5c35582eb16c100963a7859300e200342c7802505ae00ae16a8dd8804b37d42c6859100ce163c7a680710bbe17740dd802500ea1b0c7268e0b05f20cba012c0710b22163c2ef85dd0d561a940128ead099e094c1ce8457005501d6273822480e7398473280410d561b0c16b874f044a2014251854a8083010403982111cc101ce020817b091a39a2022c1bb008239a47438e611d1208441d382d700890106021804103a617f473282111d5101460288e86807f129401f40519d2a01446a940718bbe16342c8800308ea019c00c8069014d013e038804f00aa3502038ce7f00c2352a037cd0500a63402035c06f00d6018402c8d3480df39a469980071ce501ae697804b1cd5018e70280611bf100960128e971aaa0144744405f80b2001c6aa405b9d4601846ac404980b2001c6a940399cea34dc0308e6c806b003401a80431a7900960128e8100aa350a012c061004900ce31c82a6805f016c0e2402d9a8a013c6a740279d163a640288d56804b35340278d54804700e4277802504fe00b4011805f0282060405a80930155008e012802d01a600e426e802302b613bc273807304fe01242a285890bc602ac2db85bd03020f5c13b8271004e0e9c019402d8072009413f802d04fe009401c84ef09ce) (ReplayFast.packedGroup 4 0x1263898036803f011c01580510026002c00f86a505fa3dd45bb404780a2004c023403d80ee00f200ec0f5003a18fa023c02301061b62006c5bb0019010e16c8b5c807701b401d805700a6355201dcd4d00963a5a01cc00b0d5e1aac03640378086022c0268eb3006e0054008809e803f007c01c8d0c803f007c6fe804b1bf5002e005803b1cde012c738403b80ae015473940399a22014c6874035806a00e46e980551ba900e601a808700963742016c02d1d4e357402a8e9e806f1104131403180b2018c003804b1bed00be02f84f31aa1007e02a80571c09002e6998d3100a634d2002c00b000a00ac00f80710fde0b7c0238072801700ac002800b1a96354c0298d588017002c02580551d35002e75180571d290016015800b000a012402d400b8056011401d8005005e00c467f8d530782002c004881b002e003c00d806719e100c60048005007600bc0308db91c0e00dc1e0800b0232206c7258017001e006c01c8dd71b02072c02e80308017010c0278f66800b00ec002804f0006108c02182951bd2022a002c089000a3a342dd8013001900160378d4100760014267804504de1b62002c5cb0076023408c8d29007631bc1358d1d010a341c03484b5095a404c6b0850d19fe002c2328749000a357a037c06f0076022404784cd00f5)) (q (ReplayFast.packedGroup 3 0x94c2b586130c2a009403d8239046a000200ac5c5002a007c03e834906fe11cc03d8080803f165431c80d70d3500562e286d300ea11cc785400b80a2004c00680230056011403880090042009c005801f002a091200fc07500fe00ca00ac041009a005431f400b80423b5c01a800b04aa0baa005c01f0015009e03880510056004c006802300423b5c01a800b06a60d241728079003f187401d8039008500360158051002601c4004801f005a020c006803d004d00b6015803f005a09ac01b8ce119b2012c5fe401f80120144038801f008e0124135404780120144009802b008e007c08c8315006201ac17e86a516ed) (q (ReplayFast.packedGroup 2 0x114007802b001a008c00581190b8a00741f9801100ca00540008005003e073c129867f0062000c00c801b005e069c01480d51afa001c6bf401f80120144022800d001601c400e8119003d0006009800900a20114006800b005601c400e80150b8a0fcc0088119001e3acc000801f89261434232844a8003) (ReplayFast.packedGroup 0 0xa2004c0388009002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32932 : (runProg 6 (evenMask 217) (s32932,get4 s32932 0) p32932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h56 h64 h76 h80 h103 h108 h120 h127
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1057 29),Z5146,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,(R Z6034 u74 74),Z1828,Z1828⟩,⟨Z2754,(R Z7366 u75 75),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),Z4254,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1202,(R (R Z5336 u56 56) u120 120),Z1202,Z1202⟩,⟨(R (R Z2055 u39 39) u56 56),Z6410,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z3025 u63 63),Z7738,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z402 u68 68),Z4507,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1380,Z5523,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R Z6755 u68 68) u74 74),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337⟩,⟨⟨Z920,Z4803,Z920,Z920⟩,⟨(R u93 Z1536 93),Z5720,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2527 49),Z7011,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,Z5193,Z1121,Z1121⟩,⟨(R Z1894 u39 39),Z6114,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z7514 u92 92),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z292,Z4313,Z292,Z292⟩,⟨Z1230,Z5383,Z1230,Z1230⟩,⟨Z2133,Z6478,Z2133,Z2133⟩,⟨Z3056,Z7789,Z3056,Z3056⟩⟩,⟨⟨Z618,(R (R Z4606 u56 56) u120 120),Z618,Z618⟩,⟨Z1418,Z5556,Z1418,Z1418⟩,⟨(R u45 Z2338 45),(R Z6806 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3395⟩,⟨⟨Z959,Z4839,Z959,Z959⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5784 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2575,Z7087,Z2575,Z2575⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4035 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1145,Z5242,Z1145,Z1145⟩,⟨Z1956,(R (R Z6190 u74 74) u92 92),Z1956,Z1956⟩,⟨(R u113 Z2934 113),(R Z7580 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4376,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1281 93),Z5429,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6558,Z2209,Z2209⟩,Z3158⟩,⟨⟨Z741,(R (R Z4694 u56 56) u120 120),Z741,Z741⟩,⟨(R u29 Z1483 29),Z5603,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6843 u68 68),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3463⟩,⟨⟨Z992,(R (R Z4899 u56 56) u120 120),Z992,Z992⟩,⟨Z1712,(R (R Z5853 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z7203 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4174 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1175,Z5304,Z1175,Z1175⟩,⟨(R u103 Z2010 103),(R Z6274 u75 75),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2989,Z7644,Z2989,Z2989⟩⟩,⟨⟨Z365,Z4452,Z365,Z365⟩,⟨Z1342,Z5476,Z1342,Z1342⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6666,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4754,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1504 29),Z5650,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),(R Z6875 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3510⟩,⟨⟨Z1008,Z5099,Z1008,Z1008⟩,⟨Z1765,(R Z5958 u68 68),Z1765,Z1765⟩,⟨Z2674,(R Z7320 u75 75),Z2674,Z2674⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3852,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1091,Z5159,Z1091,Z1091⟩,⟨Z1837,Z6054,Z1837,Z1837⟩,⟨Z2770,(R Z7373 u75 75),Z2770,Z2770⟩⟩,⟨⟨Z261,Z4262,Z261,Z261⟩,⟨Z1207,Z5347,Z1207,Z1207⟩,⟨(R u103 Z2063 103),Z6430,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u127 Z3030 127),Z7745,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4533,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1384,Z5530,Z1384,Z1384⟩,⟨(R u109 Z2324 109),(R (R Z6766 u68 68) u75 75),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3355⟩,⟨⟨Z924,Z4814,Z924,Z924⟩,⟨(R u29 Z1556 29),Z5738,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R Z7055 u75 75),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R (R Z5204 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨(R u127 Z2828 127),Z7531,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨Z1238,(R (R Z5404 u56 56) u120 120),Z1238,Z1238⟩,⟨(R Z2158 u44 44),(R Z6498 u92 92),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 Z3063 64),Z7809,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4615,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1426,Z5572,Z1426,Z1426⟩,⟨(R u109 Z2358 109),(R Z6813 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3418⟩,⟨⟨Z969,Z4849,Z969,Z969⟩,⟨(R Z1627 u16 16),Z5799,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2579 49),Z7099,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1149,(R (R Z5254 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1966,(R Z6210 u74 74),Z1966,Z1966⟩,⟨Z2962,Z7606,Z2962,Z2962⟩⟩,⟨⟨(R u103 Z336 103),Z4387,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),Z5441,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2214 u44 44),Z6582,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3202⟩,⟨⟨(R u80 Z758 80),Z4699,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1487 93),Z5611,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2491 49),(R Z6850 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3488⟩,⟨⟨Z996,(R (R Z5069 u56 56) u120 120),Z996,Z996⟩,⟨Z1736,(R (R Z5858 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2617 113),(R (R Z7227 u74 74) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4194,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1184,Z5313,Z1184,Z1184⟩,⟨(R u103 Z2019 103),(R Z6358 u92 92),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2994,(R Z7689 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z377 u16 16),Z4459,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z5490 u56 56) u120 120),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6690,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4770,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),Z5670,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),(R Z6905 u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3536⟩,⟨⟨Z1016,Z5109,Z1016,Z1016⟩,⟨(R Z1791 u39 39),(R Z5978 u68 68),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2678,(R Z7333 u75 75),Z2678,Z2678⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R (R Z5174 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u108 Z1849 108),Z6070,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2780,(R Z7490 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z268,Z4275,Z268,Z268⟩,⟨Z1215,Z5358,Z1215,Z1215⟩,⟨(R u45 Z2084 45),(R Z6449 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3037 127),Z7761,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4540 u56 56) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1408 u92 92),(R (R Z5538 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z6773 u68 68) u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩,⟨⟨Z930,(R (R Z4822 u56 56) u120 120),Z930,Z930⟩,⟨(R u93 Z1580 93),Z5744,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),(R Z7059 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4007,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,Z5217,Z1135,Z1135⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7543,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨(R Z1249 u120 120),(R (R Z5413 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2170,(R Z6518 u92 92),Z2170,Z2170⟩,⟨Z3080,Z7844,Z3080,Z3080⟩⟩,⟨⟨Z688,(R (R Z4660 u56 56) u120 120),Z688,Z688⟩,⟨(R Z1438 u12 12),(R (R Z5577 u56 56) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2363 109),(R (R Z6830 u68 68) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3451⟩,⟨⟨Z983,Z4862,Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5811 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),Z7116,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,(R (R Z5264 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1971,(R Z6226 u74 74),Z1971,Z1971⟩,⟨Z2973,Z7625,Z2973,Z2973⟩⟩,⟨⟨Z347,(R (R Z4406 u56 56) u120 120),Z347,Z347⟩,⟨Z1309,Z5459,Z1309,Z1309⟩,⟨Z2229,Z6606,Z2229,Z2229⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4704,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1493 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R Z6857 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3495⟩,⟨⟨Z1000,Z5083,Z1000,Z1000⟩,⟨Z1751,(R (R Z5869 u56 56) u120 120),Z1751,Z1751⟩,⟨(R Z2651 u56 56),(R Z7257 u74 74),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3724⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4219,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1193,Z5318,Z1193,Z1193⟩,⟨(R (R u103 Z2027 103) u111 111),Z6378,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2998,(R Z7699 u92 92),Z2998,Z2998⟩⟩,⟨⟨Z383,Z4472,Z383,Z383⟩,⟨Z1360,(R (R Z5503 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6726 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4784,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z6959,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3545⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z5113,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R u103 Z1809 103),(R Z5994 u68 68),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2687 49),(R (R Z7344 u75 75) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,Z5184,Z1116,Z1116⟩,⟨Z1856,Z6090,Z1856,Z1856⟩,⟨(R Z2784 u120 120),(R Z7501 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z286,Z4294,Z286,Z286⟩,⟨(R Z1226 u56 56),(R (R Z5369 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 Z2116 109),Z6458,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3044 127),Z7774,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z525,(R (R Z4576 u56 56) u120 120),Z525,Z525⟩,⟨(R Z1412 u75 75),Z5552,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2334 45),(R Z6798 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3385⟩,⟨⟨Z934,Z4827,Z934,Z934⟩,⟨(R u93 Z1590 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),(R Z7065 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4013,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z5230,Z1140,Z1140⟩,⟨Z1946,(R Z6178 u74 74),Z1946,Z1946⟩,⟨(R u113 Z2921 113),(R Z7567 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z321,(R (R Z4355 u56 56) u120 120),Z321,Z321⟩,⟨(R Z1253 u120 120),Z5424,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2187 u74 74),Z6538,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z695 u16 16),Z4676,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R (R Z6836 u68 68) u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3456⟩,⟨⟨Z988,(R (R Z4885 u56 56) u120 120),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5845,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z7147,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4156,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,Z5293,Z1170,Z1170⟩,⟨Z1975,(R Z6254 u75 75),Z1975,Z1975⟩,⟨Z2983,(R Z7638 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z357,Z4426,Z357,Z357⟩,⟨Z1323,Z5466,Z1323,Z1323⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6622,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4714 u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1500,Z5644,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z6869 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩,⟨⟨Z1004,Z5093,Z1004,Z1004⟩,⟨Z1760,Z5915,Z1760,Z1760⟩,⟨Z2663,(R Z7269 u74 74),Z2663,Z2663⟩,Z3741⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4238 u56 56) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1198,Z5328,Z1198,Z1198⟩,⟨Z2043,Z6394,Z2043,Z2043⟩,⟨(R Z3021 u63 63),(R Z7725 u92 92),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u80 Z393 80),Z4496,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1368,(R (R Z5517 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2302 45),(R Z6736 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3326⟩,⟨⟨Z904,(R (R Z4795 u56 56) u120 120),Z904,Z904⟩,⟨(R u93 Z1532 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),Z6977,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3564⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z5133,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1821,(R Z6014 u68 68),Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z7356 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),Z5148,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R Z6038 u75 75),Z1830,Z1830⟩,⟨(R Z2760 u56 56),(R Z7368 u75 75),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z247,Z4258,Z247,Z247⟩,⟨Z1203,Z5342,Z1203,Z1203⟩,⟨(R u103 Z2057 103),Z6414,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u127 Z3026 127),Z7739,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z406,Z4515,Z406,Z406⟩,⟨Z1381,Z5525,Z1381,Z1381⟩,⟨(R u109 Z2315 109),(R (R Z6756 u68 68) u74 74),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨Z921,Z4804,Z921,Z921⟩,⟨Z1553,(R (R Z5721 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z7029,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,Z5194,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6118,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7516 u92 92),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z293,Z4314,Z293,Z293⟩,⟨Z1232,(R (R Z5386 u56 56) u120 120),Z1232,Z1232⟩,⟨Z2136,Z6482,Z2136,Z2136⟩,⟨(R u64 Z3057 64),Z7803,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4607 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1420,Z5566,Z1420,Z1420⟩,⟨(R u45 Z2339 45),(R (R Z6807 u68 68) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3412⟩,⟨⟨Z960,Z4840,Z960,Z960⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5786,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2576 49),Z7089,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4036 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R (R Z5243 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1961,(R Z6194 u74 74),Z1961,Z1961⟩,⟨(R Z2942 u125 125),(R Z7582 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z332,Z4379,Z332,Z332⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),Z6562,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z745 u16 16),(R (R Z4695 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2476 80),(R Z6845 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3464⟩,⟨⟨Z993,Z5059,Z993,Z993⟩,⟨Z1723,Z5854,Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R (R Z7204 u74 74) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4175 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1179,Z5305,Z1179,Z1179⟩,⟨(R u103 Z2013 103),(R Z6278 u75 75),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2990,Z7662,Z2990,Z2990⟩⟩,⟨⟨Z366,(R (R Z4454 u56 56) u120 120),Z366,Z366⟩,⟨Z1351,(R (R Z5477 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6674,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u80 Z827 80),Z4758,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1505 29),Z5658,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R Z6876 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3527⟩,⟨⟨Z1009,Z5103,Z1009,Z1009⟩,⟨(R Z1787 u39 39),(R (R Z5962 u68 68) u74 74),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2675 u120 120),(R Z7323 u75 75),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1095,(R (R Z5161 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1845,(R Z6058 u92 92),Z1845,Z1845⟩,⟨Z2777,(R Z7374 u75 75),Z2777,Z2777⟩⟩,⟨⟨Z262,Z4270,Z262,Z262⟩,⟨Z1209,(R (R Z5348 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u103 Z2065 103),Z6434,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u127 Z3031 127),Z7746,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z465,Z4535,Z465,Z465⟩,⟨Z1385,Z5533,Z1385,Z1385⟩,⟨(R u109 Z2326 109),(R (R Z6769 u68 68) u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3357⟩,⟨⟨Z926,Z4816,Z926,Z926⟩,⟨(R u29 Z1564 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),(R Z7056 u75 75),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,Z5208,Z1132,Z1132⟩,⟨Z1925,Z6134,Z1925,Z1925⟩,⟨(R u103 Z2829 103),Z7540,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z297,Z4326,Z297,Z297⟩,⟨Z1239,(R (R Z5408 u56 56) u120 120),Z1239,Z1239⟩,⟨(R Z2159 u44 44),(R Z6502 u92 92),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 Z3065 64),Z7810,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4655,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1428,(R (R Z5573 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u109 Z2359 109),(R (R Z6818 u68 68) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3422⟩,⟨⟨Z970,(R (R Z4855 u56 56) u120 120),Z970,Z970⟩,⟨(R u80 Z1640 80),(R (R Z5803 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2586 49),Z7101,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4130,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1154,Z5255,Z1154,Z1154⟩,⟨Z1967,(R Z6214 u74 74),Z1967,Z1967⟩,⟨Z2965,Z7607,Z2965,Z2965⟩⟩,⟨⟨(R u103 Z341 103),Z4401,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),Z5445,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2215,Z6586,Z2215,Z2215⟩,Z3204⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z4700,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u93 Z1489 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R Z6851 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3489⟩,⟨⟨Z997,Z5073,Z997,Z997⟩,⟨Z1737,(R (R Z5863 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2628,(R Z7233 u74 74),Z2628,Z2628⟩,Z3716⟩⟩,⟨⟨⟨Z147,Z4197,Z147,Z147⟩,⟨Z1187,Z5314,Z1187,Z1187⟩,⟨(R u103 Z2022 103),Z6362,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2995,(R Z7691 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z378 u16 16),Z4463,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z5495 u56 56) u120 120),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6694,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4774,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z6946,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3538⟩,⟨⟨Z1019,Z5110,Z1019,Z1019⟩,⟨(R u103 Z1796 103),(R Z5982 u68 68),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2679 u120 120),(R Z7334 u75 75),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,Z5176,Z1111,Z1111⟩,⟨Z1850,Z6078,Z1850,Z1850⟩,⟨(R Z2781 u120 120),Z7493,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z270,Z4278,Z270,Z270⟩,⟨Z1218,(R (R Z5359 u56 56) u120 120),Z1218,Z1218⟩,⟨(R u45 Z2090 45),(R Z6450 u92 92),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u127 Z3038 127),Z7770,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4553,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5540,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2331 45),(R Z6793 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩,⟨⟨Z931,Z4823,Z931,Z931⟩,⟨(R u93 Z1581 93),Z5745,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),(R Z7060 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4009,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1136,(R (R Z5218 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1940,Z6154,Z1940,Z1940⟩,⟨Z2893,Z7544,Z2893,Z2893⟩⟩,⟨⟨Z308,Z4350,Z308,Z308⟩,⟨(R Z1250 u120 120),Z5418,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2173 108),(R Z6522 u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3081 108),Z7846,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z689,Z4663,Z689,Z689⟩,⟨(R Z1439 u12 12),Z5578,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2364 109),(R (R Z6831 u68 68) u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3452⟩,⟨⟨Z984,(R (R Z4864 u56 56) u120 120),Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5812 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7120 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R (R Z5273 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1972,(R Z6238 u75 75),Z1972,Z1972⟩,⟨Z2976,(R Z7634 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z353,(R (R Z4407 u56 56) u120 120),Z353,Z353⟩,⟨Z1315,(R (R Z5460 u56 56) u120 120),Z1315,Z1315⟩,⟨(R (R Z2241 u75 75) u111 111),Z6610,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4710 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1494 93),Z5638,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),(R Z6858 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3496⟩,⟨⟨Z1001,(R (R Z5084 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1753,(R Z5875 u68 68),Z1753,Z1753⟩,⟨Z2652,(R Z7259 u74 74),Z2652,Z2652⟩,Z3733⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4234,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1195,Z5322,Z1195,Z1195⟩,⟨(R (R u103 Z2029 103) u111 111),Z6382,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2999,(R Z7706 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z387 80),Z4476,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1362,(R (R Z5504 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u108 Z2289 108),(R Z6728 u68 68),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4785,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),Z5699,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),(R Z6960 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3546⟩,⟨⟨(R Z1037 u92 92),Z5122,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1815,(R Z5998 u68 68),Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R (R Z7345 u75 75) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1117,Z5185,Z1117,Z1117⟩,⟨(R u108 Z1858 108),Z6094,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2785,Z7504,Z2785,Z2785⟩⟩,⟨⟨Z287,Z4296,Z287,Z287⟩,⟨(R Z1227 u56 56),Z5373,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 Z2121 109),Z6462,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3049,Z7782,Z3049,Z3049⟩⟩,⟨⟨Z531,Z4577,Z531,Z531⟩,⟨Z1414,Z5553,Z1414,Z1414⟩,⟨(R u45 Z2335 45),(R Z6800 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3392⟩,⟨⟨Z936,Z4828,Z936,Z936⟩,⟨(R u93 Z1591 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2556 113),(R Z7066 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,(R (R Z5231 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1947,(R Z6182 u74 74),Z1947,Z1947⟩,⟨(R u113 Z2927 113),Z7572,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4356 u56 56) u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1254,Z5425,Z1254,Z1254⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z712 80),(R (R Z4679 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1474 29),Z5588,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R Z6839 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3458⟩,⟨⟨Z989,(R (R Z4890 u56 56) u120 120),Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5847 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z7149,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4164,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1171,(R (R Z5294 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1976,(R Z6258 u75 75),Z1976,Z1976⟩,⟨Z2984,(R Z7639 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z359,Z4427,Z359,Z359⟩,⟨Z1327,(R (R Z5469 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u108 Z2274 108),Z6654,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4715 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1501 29),Z5645,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R Z6871 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3503⟩,⟨⟨Z1005,Z5096,Z1005,Z1005⟩,⟨Z1761,Z5935,Z1761,Z1761⟩,⟨Z2668,(R Z7285 u74 74),Z2668,Z2668⟩,Z3756⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4239 u56 56) u120 120),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1199,Z5330,Z1199,Z1199⟩,⟨Z2045,Z6402,Z2045,Z2045⟩,⟨(R Z3022 u63 63),Z7733,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4498 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1369,Z5518,Z1369,Z1369⟩,⟨(R u45 Z2304 45),(R (R Z6737 u68 68) u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3328⟩,⟨⟨Z905,Z4796,Z905,Z905⟩,⟨(R u93 Z1533 93),Z5712,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),(R Z6984 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3566⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R (R Z5134 u56 56) u120 120),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1822,(R Z6018 u68 68),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R Z7362 u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨Z2768,(R Z7371 u75 75),Z2768,Z2768⟩⟩,⟨⟨Z249,Z4260,Z249,Z249⟩,⟨Z1204,Z5343,Z1204,Z1204⟩,⟨(R u103 Z2058 103),Z6418,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3028,Z7742,Z3028,Z3028⟩⟩,⟨⟨(R u1 Z408 1),Z4519,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z5527,Z1382,Z1382⟩,⟨(R u109 Z2317 109),(R (R Z6758 u68 68) u74 74),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩,⟨⟨Z922,(R (R Z4809 u56 56) u120 120),Z922,Z922⟩,⟨(R u29 Z1554 29),Z5733,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),(R Z7045 u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,Z5198,Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z6122,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7517 u92 92),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z294,Z4315,Z294,Z294⟩,⟨Z1233,(R (R Z5399 u56 56) u120 120),Z1233,Z1233⟩,⟨Z2156,Z6486,Z2156,Z2156⟩,⟨(R u64 Z3059 64),Z7805,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4608 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1422,Z5567,Z1422,Z1422⟩,⟨(R u109 Z2356 109),(R Z6809 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3413⟩,⟨⟨Z967,(R (R Z4845 u56 56) u120 120),Z967,Z967⟩,⟨Z1606,Z5797,Z1606,Z1606⟩,⟨(R u49 Z2577 49),Z7095,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1147,Z5244,Z1147,Z1147⟩,⟨Z1962,(R Z6198 u74 74),Z1962,Z1962⟩,⟨Z2946,(R Z7583 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z333 103),Z4382,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1287 93),Z5438,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),Z6570,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3183⟩,⟨⟨(R Z747 u16 16),(R (R Z4696 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),Z5608,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6846 u68 68),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3465⟩,⟨⟨Z994,Z5064,Z994,Z994⟩,⟨Z1734,Z5855,Z1734,Z1734⟩,⟨(R u113 Z2615 113),(R Z7207 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4176 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,(R (R Z5307 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u103 Z2015 103),Z6350,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2991,Z7664,Z2991,Z2991⟩⟩,⟨⟨Z369,(R (R Z4455 u56 56) u120 120),Z369,Z369⟩,⟨(R (R Z1354 u74 74) u92 92),Z5478,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2279 108),Z6678,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4764 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),(R Z6890 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3528⟩,⟨⟨Z1010,Z5104,Z1010,Z1010⟩,⟨(R Z1788 u39 39),(R (R Z5966 u68 68) u75 75),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2676 u120 120),(R Z7324 u75 75),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3856,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1101,Z5162,Z1101,Z1101⟩,⟨(R u108 Z1846 108),Z6062,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2778,(R Z7390 u75 75),Z2778,Z2778⟩⟩,⟨⟨Z263,Z4273,Z263,Z263⟩,⟨Z1212,Z5353,Z1212,Z1212⟩,⟨Z2069,Z6438,Z2069,Z2069⟩,⟨(R u127 Z3032 127),Z7754,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z466,(R (R Z4538 u56 56) u120 120),Z466,Z466⟩,⟨Z1386,Z5536,Z1386,Z1386⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6770 u68 68) u75 75),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3359⟩,⟨⟨Z927,Z4817,Z927,Z927⟩,⟨(R u29 Z1565 29),Z5741,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R (R Z7057 u75 75) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4004,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,Z5212,Z1133,Z1133⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7541,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z298,Z4333,Z298,Z298⟩,⟨Z1241,Z5410,Z1241,Z1241⟩,⟨(R u108 Z2164 108),(R Z6510 u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3067,Z7815,Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4658 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1434 u12 12),Z5574,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2360 109),(R Z6823 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3427⟩,⟨⟨Z972,Z4859,Z972,Z972⟩,⟨(R u80 Z1646 80),(R (R Z5807 u56 56) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2587 49),(R Z7107 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,⟨Z1155,Z5258,Z1155,Z1155⟩,⟨Z1968,(R Z6218 u74 74),Z1968,Z1968⟩,⟨Z2969,Z7609,Z2969,Z2969⟩⟩,⟨⟨(R u103 Z344 103),Z4402,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1304,Z5449,Z1304,Z1304⟩,⟨(R u108 Z2217 108),Z6590,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4702,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1490 93),Z5614,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),(R Z6853 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3491⟩,⟨⟨Z998,Z5078,Z998,Z998⟩,⟨Z1749,(R (R Z5864 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2644,(R (R Z7240 u74 74) u92 92),Z2644,Z2644⟩,Z3718⟩⟩,⟨⟨⟨Z148,Z4208,Z148,Z148⟩,⟨Z1191,Z5316,Z1191,Z1191⟩,⟨(R (R u103 Z2024 103) u111 111),Z6366,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2996,(R Z7692 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z381 80),Z4470,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1358 u74 74),(R (R Z5499 u56 56) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6719 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4775,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),Z6947,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3540⟩,⟨⟨Z1022,(R (R Z5111 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u103 Z1798 103),(R (R Z5986 u68 68) u92 92),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2680 u120 120),(R Z7335 u75 75),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1112,(R (R Z5179 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u108 Z1852 108),Z6082,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2782 u120 120),Z7495,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z277,Z4280,Z277,Z277⟩,⟨Z1222,Z5360,Z1222,Z1222⟩,⟨(R u109 Z2110 109),(R Z6451 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3042 127),Z7771,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4556,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5545,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2332 45),(R Z6794 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3382⟩,⟨⟨Z932,Z4824,Z932,Z932⟩,⟨(R u93 Z1582 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),(R Z7062 u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,Z5225,Z1137,Z1137⟩,⟨Z1943,Z6158,Z1943,Z1943⟩,⟨(R u49 Z2895 49),Z7552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z314,Z4352,Z314,Z314⟩,⟨(R Z1251 u120 120),Z5420,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2176 108),(R Z6526 u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u108 Z3086 108)⟩,⟨⟨(R Z692 u16 16),Z4667,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1470 29),Z5579,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),(R (R Z6833 u68 68) u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3454⟩,⟨⟨Z985,(R (R Z4872 u56 56) u120 120),Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5814,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7122 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5281 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1973,(R Z6242 u75 75),Z1973,Z1973⟩,⟨Z2978,(R Z7635 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z354,(R (R Z4408 u56 56) u120 120),Z354,Z354⟩,⟨Z1321,Z5462,Z1321,Z1321⟩,⟨(R u108 Z2269 108),Z6614,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u80 Z811 80),(R (R Z4711 u56 56) u120 120),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1496 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2499 49),(R Z6860 u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3498⟩,⟨⟨Z1002,Z5088,Z1002,Z1002⟩,⟨Z1756,Z5879,Z1756,Z1756⟩,⟨(R Z2653 u56 56),(R Z7266 u74 74),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨Z164,Z4235,Z164,Z164⟩,⟨Z1196,(R (R Z5323 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2030,Z6386,Z2030,Z2030⟩,⟨Z3009,(R Z7707 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z388 80),Z4479,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1363,Z5512,Z1363,Z1363⟩,⟨(R u45 Z2299 45),(R Z6734 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3323⟩,⟨⟨Z883,Z4789,Z883,Z883⟩,⟨(R u93 Z1530 93),Z5700,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2521 113),(R Z6971 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3547⟩,⟨⟨(R Z1038 u68 68),(R (R Z5123 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1818,(R Z6006 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z7353 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3887,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R (R Z5187 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u108 Z1861 108),(R Z6102 u74 74),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2786 u120 120),Z7506,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z288,(R (R Z4298 u56 56) u120 120),Z288,Z288⟩,⟨Z1228,(R (R Z5378 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u109 Z2122 109),Z6470,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3052,Z7784,Z3052,Z3052⟩⟩,⟨⟨(R Z533 u12 12),Z4602,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1415,Z5554,Z1415,Z1415⟩,⟨(R u45 Z2336 45),(R Z6801 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3393⟩,⟨⟨Z941,Z4831,Z941,Z941⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5779 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2557 113),Z7082,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4031,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1143,Z5233,Z1143,Z1143⟩,⟨Z1950,(R Z6186 u74 74),Z1950,Z1950⟩,⟨(R u113 Z2928 113),Z7573,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4359,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),Z5426,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z6550,Z2205,Z2205⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z722 u74 74),(R (R Z4680 u56 56) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u29 Z1476 29),Z5593,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2435,(R Z6840 u68 68),Z2435,Z2435⟩,Z3460⟩,⟨⟨Z990,(R (R Z4894 u56 56) u120 120),Z990,Z990⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5848 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z7165,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4170,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,(R (R Z5299 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u103 Z2004 103),(R Z6262 u75 75),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2985,(R Z7640 u92 92),Z2985,Z2985⟩⟩,⟨⟨Z360,Z4450,Z360,Z360⟩,⟨Z1329,Z5474,Z1329,Z1329⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6658,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4716 u56 56) u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5647 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R Z6872 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨Z1006,Z5097,Z1006,Z1006⟩,⟨Z1762,Z5939,Z1762,Z1762⟩,⟨Z2669,(R Z7311 u75 75),Z2669,Z2669⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4240 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z5334,Z1200,Z1200⟩,⟨Z2048,(R Z6405 u92 92),Z2048,Z2048⟩,⟨Z3023,Z7735,Z3023,Z3023⟩⟩,⟨⟨Z395,(R (R Z4499 u56 56) u120 120),Z395,Z395⟩,⟨Z1370,Z5521,Z1370,Z1370⟩,⟨(R u45 Z2307 45),(R Z6742 u68 68),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3333⟩,⟨⟨Z906,Z4799,Z906,Z906⟩,⟨(R u93 Z1534 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),Z6993,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3575⟩,⟨⟨Z1042,Z5143,Z1042,Z1042⟩,⟨Z1824,(R Z6022 u68 68),Z1824,Z1824⟩,⟨(R Z2731 u125 125),(R Z7364 u75 75),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),Z5158,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z6050,Z1834,Z1834⟩,⟨Z2769,(R Z7372 u75 75),Z2769,Z2769⟩⟩,⟨⟨Z255,Z4261,Z255,Z255⟩,⟨Z1206,Z5345,Z1206,Z1206⟩,⟨(R u103 Z2060 103),Z6426,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3029,Z7743,Z3029,Z3029⟩⟩,⟨⟨(R u1 Z421 1),Z4527,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1383,(R (R Z5528 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R (R Z6759 u68 68) u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3353⟩,⟨⟨Z923,Z4810,Z923,Z923⟩,⟨(R u29 Z1555 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R Z7054 u75 75),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3994,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,Z5203,Z1125,Z1125⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6126 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7523,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z295,Z4316,Z295,Z295⟩,⟨Z1235,Z5403,Z1235,Z1235⟩,⟨(R Z2157 u44 44),(R Z6494 u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3061,Z7806,Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4611,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1424,(R (R Z5568 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u109 Z2357 109),(R Z6812 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3417⟩,⟨⟨Z968,Z4846,Z968,Z968⟩,⟨(R u64 Z1624 64),(R (R Z5798 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2578 49),(R Z7096 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z5253,Z1148,Z1148⟩,⟨Z1963,(R Z6202 u74 74),Z1963,Z1963⟩,⟨Z2959,(R Z7585 u92 92),Z2959,Z2959⟩⟩,⟨⟨Z334,Z4385,Z334,Z334⟩,⟨(R u93 Z1292 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2212 u44 44),Z6578,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3201⟩,⟨⟨(R Z748 u16 16),Z4698,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),Z5610,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z6848 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩,⟨⟨Z995,Z5068,Z995,Z995⟩,⟨Z1735,(R (R Z5857 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2616 113),(R (R Z7216 u74 74) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4190,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,(R (R Z5308 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u103 Z2016 103),Z6354,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2993,Z7680,Z2993,Z2993⟩⟩,⟨⟨Z372,(R (R Z4456 u56 56) u120 120),Z372,Z372⟩,⟨(R Z1355 u92 92),Z5479,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6682,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4765,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5666,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6895,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3531⟩,⟨⟨Z1012,Z5108,Z1012,Z1012⟩,⟨Z1789,(R Z5974 u68 68),Z1789,Z1789⟩,⟨(R Z2677 u120 120),(R (R Z7332 u75 75) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3857,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z5173,Z1107,Z1107⟩,⟨Z1847,Z6066,Z1847,Z1847⟩,⟨Z2779,Z7489,Z2779,Z2779⟩⟩,⟨⟨Z267,Z4274,Z267,Z267⟩,⟨Z1213,Z5356,Z1213,Z1213⟩,⟨(R Z2082 u120 120),Z6442,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3035,Z7757,Z3035,Z3035⟩⟩,⟨⟨Z478,(R (R Z4539 u56 56) u120 120),Z478,Z478⟩,⟨(R (R Z1407 u75 75) u92 92),Z5537,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨Z2329,(R (R Z6771 u68 68) u75 75),Z2329,Z2329⟩,Z3372⟩,⟨⟨Z928,Z4819,Z928,Z928⟩,⟨(R u29 Z1567 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),(R Z7058 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3594⟩⟩,⟨⟨⟨Z35,Z4006,Z35,Z35⟩,⟨Z1134,Z5213,Z1134,Z1134⟩,⟨Z1936,Z6146,Z1936,Z1936⟩,⟨(R u127 Z2831 127),Z7542,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z299,Z4334,Z299,Z299⟩,⟨Z1248,(R (R Z5412 u56 56) u120 120),Z1248,Z1248⟩,⟨(R u108 Z2165 108),(R Z6514 u92 92),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u64 Z3070 64),Z7835,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z671,(R (R Z4659 u56 56) u120 120),Z671,Z671⟩,⟨(R Z1437 u12 12),Z5575,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2361 109),(R (R Z6829 u68 68) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3430⟩,⟨⟨Z979,Z4861,Z979,Z979⟩,⟨(R (R Z1654 u92 92) u128 128),Z5808,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2588 49),Z7112,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4134,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z5263,Z1158,Z1158⟩,⟨Z1969,(R Z6222 u74 74),Z1969,Z1969⟩,⟨Z2972,Z7618,Z2972,Z2972⟩⟩,⟨⟨(R u103 Z346 103),Z4404,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1307,(R (R Z5450 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u108 Z2223 108),Z6594,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4703,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1491 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2496 49),(R Z6854 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3493⟩,⟨⟨Z999,Z5079,Z999,Z999⟩,⟨Z1750,Z5866,Z1750,Z1750⟩,⟨(R Z2650 u56 56),(R (R Z7242 u74 74) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨Z160,Z4211,Z160,Z160⟩,⟨Z1192,Z5317,Z1192,Z1192⟩,⟨(R (R u103 Z2025 103) u111 111),Z6370,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2997,(R Z7697 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z382,Z4471,Z382,Z382⟩,⟨(R (R Z1359 u74 74) u92 92),Z5501,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6720 u68 68) u92 92),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4780 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),Z6951,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3542⟩,⟨⟨Z1028,Z5112,Z1028,Z1028⟩,⟨Z1800,(R Z5990 u68 68),Z1800,Z1800⟩,⟨(R u49 Z2682 49),(R Z7341 u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5183 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u108 Z1855 108),Z6086,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2783 u120 120),Z7496,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z285,Z4286,Z285,Z285⟩,⟨(R Z1224 u56 56),Z5368,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2115 109),Z6454,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z3043 127),Z7773,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z524,(R (R Z4575 u56 56) u120 120),Z524,Z524⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z5547 u56 56) u120 120),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2333 45),(R (R Z6795 u68 68) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3384⟩,⟨⟨Z933,Z4826,Z933,Z933⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5748 u56 56) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2554 113),(R Z7064 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,Z5229,Z1139,Z1139⟩,⟨Z1945,Z6162,Z1945,Z1945⟩,⟨Z2916,Z7559,Z2916,Z2916⟩⟩,⟨⟨Z317,(R (R Z4354 u56 56) u120 120),Z317,Z317⟩,⟨(R Z1252 u120 120),Z5421,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2179,Z6534,Z2179,Z2179⟩,(R u108 Z3092 108)⟩,⟨⟨(R Z694 u16 16),Z4674,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z5581 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),(R (R Z6834 u68 68) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3455⟩,⟨⟨Z986,Z4873,Z986,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5843 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),Z7146,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1169,Z5282,Z1169,Z1169⟩,⟨Z1974,(R Z6246 u75 75),Z1974,Z1974⟩,⟨Z2979,(R Z7637 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z356,Z4422,Z356,Z356⟩,⟨Z1322,Z5464,Z1322,Z1322⟩,⟨(R u108 Z2271 108),Z6618,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4712 u56 56) u120 120),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5643 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2505 49),(R Z6861 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩,⟨⟨Z1003,Z5092,Z1003,Z1003⟩,⟨Z1759,Z5907,Z1759,Z1759⟩,⟨(R Z2654 u56 56),(R Z7267 u74 74),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3737⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4236,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1197,Z5327,Z1197,Z1197⟩,⟨Z2041,Z6390,Z2041,Z2041⟩,⟨(R Z3020 u63 63),(R Z7709 u92 92),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z389,Z4494,Z389,Z389⟩,⟨Z1364,Z5516,Z1364,Z1364⟩,⟨(R u45 Z2300 45),(R Z6735 u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3324⟩,⟨⟨Z894,Z4790,Z894,Z894⟩,⟨(R u93 Z1531 93),(R (R Z5702 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z6974,Z2522,Z2522⟩,Z3550⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5128,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1819,(R Z6010 u68 68),Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R Z7354 u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R (R Z5188 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z1867 u68 68),(R Z6106 u75 75),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2787,Z7507,Z2787,Z2787⟩⟩,⟨⟨Z289,(R (R Z4300 u56 56) u120 120),Z289,Z289⟩,⟨Z1229,Z5379,Z1229,Z1229⟩,⟨(R u109 Z2128 109),Z6474,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z3053 64),Z7785,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4603,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1417,(R (R Z5555 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u45 Z2337 45),(R Z6803 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3394⟩,⟨⟨Z957,(R (R Z4834 u56 56) u120 120),Z957,Z957⟩,⟨(R u93 Z1593 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),(R Z7084 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4034 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1144,Z5235,Z1144,Z1144⟩,⟨Z1951,(R Z6187 u74 74),Z1951,Z1951⟩,⟨(R u113 Z2933 113),Z7576,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z329,Z4374,Z329,Z329⟩,⟨(R u29 Z1266 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2208,Z6554,Z2208,Z2208⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z724,(R (R Z4693 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1477 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6842 u68 68),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3462⟩,⟨⟨Z991,(R (R Z4898 u56 56) u120 120),Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5850,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7180 u74 74) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4172,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1173,(R (R Z5303 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u103 Z2009 103),(R Z6270 u75 75),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2987,(R Z7641 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z363,Z4451,Z363,Z363⟩,⟨Z1330,Z5475,Z1330,Z1330⟩,⟨(R u108 Z2276 108),Z6662,(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4723,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1503 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),(R Z6874 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩,⟨⟨Z1007,(R (R Z5098 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1763,(R Z5954 u68 68),Z1763,Z1763⟩,⟨Z2670,(R Z7312 u75 75),Z2670,Z2670⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4247,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,Z5335,Z1201,Z1201⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6406 u92 92),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z3024 u63 63),Z7736,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4500 u56 56) u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1374,Z5522,Z1374,Z1374⟩,⟨(R u45 Z2312 45),(R Z6743 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3335⟩,⟨⟨Z907,Z4801,Z907,Z907⟩,⟨(R u93 Z1535 93),Z5718,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),Z7010,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3577⟩,⟨⟨(R u29 Z1044 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨Z2734,(R Z7365 u75 75),Z2734,Z2734⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32932 ok32932)
