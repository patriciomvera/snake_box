import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s29082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1044926383417786406) (lf 57349)) (node (lf 65424633258007) (lf 1144026468625399884) (lf 972885277557784644) (lf 65424633258007)) (node (lf 48934106603593) (lf 1144000075715428380) (lf 48934106603593) (lf 48934106603593)) (node (lf 65428660084791) (lf 116553870327854) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 9961593105863866925062) (lf 107212853215260) (lf 1044925280483049480) (lf 9961593105863866925062)) (node (lf 8389140541) (lf 1134992878205894684) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1116979577060065310) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 100060793143350) (lf 2072827) (lf 2072827))) (node (node (lf 990895282651873428) (lf 139646432993320) (lf 1062968266563715084) (lf 990895282651873428)) (node (lf 48933166964805) (lf 1144013271600185396) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 138546787123240) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 1144050653250650176) (lf 3522845) (lf 3522845))) (node (node (lf 128654337392778) (lf 1144021519816441908) (lf 7969885242734605287460) (lf 128654337392778)) (node (lf 100949364644900102929465358) (lf 7895918118056491204636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726093) (lf 1008916274136809516) (lf 15906726093) (lf 15906726093)) (node (lf 3375437) (lf 9372062999808240975958) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 85772107800604) (lf 108862053679174) (lf 1597579)) (node (lf 9076653869361651925158) (lf 963886881576763476) (lf 1071986461069115472) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 810734797835272222) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204310421719) (lf 1144037459110920238) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136348821) (lf 1134996726765027356) (lf 1062950674377408520) (lf 117110136348821)) (node (lf 4228309039) (lf 1144001176972279838) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 1116979577060179998) (lf 8523604047) (lf 8523604047)) (node (lf 1148555360443678910) (lf 963870381587415094) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1843353) (lf 117660831105068) (lf 1062940778772611086) (lf 1843353)) (node (lf 48933703852041) (lf 123155503644736) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986815079) (lf 139646433083432) (lf 7986815079) (lf 7986815079)) (node (lf 3457321) (lf 9298167929425630068808) (lf 3457321) (lf 3457321))) (node (node (lf 11142328850567594852366) (lf 10939383872) (lf 9003056033251550101540) (lf 11142328850567594852366)) (node (lf 48933972369477) (lf 819740897712652316) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040960233) (lf 1008923970718318636) (lf 16040960233) (lf 16040960233)) (node (lf 3424597) (lf 130852286480392) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 109962102767688) (lf 1071984265065775208) (lf 13221798021)) (node (lf 11511308765289750364200) (lf 1144031966183538774) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9150562459341049888920) (lf 810734797835321374) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8121147481) (lf 1144013269854847028) (lf 8121147481) (lf 8121147481))) (node (node (lf 100615985504407) (lf 918821190502998046) (lf 1099005860212703240) (lf 100615985504407)) (node (lf 1663171) (lf 10201071660) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 98959536521256) (lf 876645) (lf 876645)) (node (lf 1729451534196670528) (lf 954873077803057216) (lf 1729451534196670528) (lf 1729451534196670528))) (node (node (lf 88255274414891845003001860) (lf 112163272884270) (lf 972858889278717972) (lf 88255274414891845003001860)) (node (lf 99740291179273090748661770) (lf 1135019266484961356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 100059182383148) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 9150548943038434689100) (lf 3359031) (lf 3359031))) (node (node (lf 64324987412517) (lf 139648916504640) (lf 1071947978161913894) (lf 64324987412517)) (node (lf 134704470204565) (lf 9371756723147742019612) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 1008905279020367918) (lf 68727597867093) (lf 68727597867093)) (node (lf 3318163) (lf 101165472088078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 138549405089916) (lf 91262015356936) (lf 9740205152082650513412)) (node (lf 1007667) (lf 1144052854756982908) (lf 1007667) (lf 1007667)) (node (lf 1728715) (lf 9297969747952281223198) (lf 1728715) (lf 1728715)) (node (lf 136905775456441) (lf 1135006070466002996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416393365) (lf 13086588968) (lf 882796790993436684) (lf 12416393365)) (node (lf 8412670172895966150788) (lf 116558433779758) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 1144013269854748712) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 136347495546944) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981061849222) (lf 107214463828020) (lf 8707610890496253411364) (lf 1035927981061849222)) (node (lf 130306960629957) (lf 1144031963297857622) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712016073) (lf 1144013269854748716) (lf 16712016073) (lf 16712016073)) (node (lf 3473729) (lf 1117015860944044110) (lf 3473729) (lf 3473729))) (node (node (lf 134702322458773) (lf 1144024269602144328) (lf 7969885253729721565240) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 1116978477548437532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641074869) (lf 116553870213166) (lf 136905641074869) (lf 136905641074869)) (node (lf 3342701) (lf 1062934734277804054) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 101165472284728) (lf 548883)) (node (lf 101717107957927) (lf 123156241842254) (lf 8707836088069808390212) (lf 101717107957927)) (node (lf 53332287332425) (lf 9298113862040845713436) (lf 53332287332425) (lf 53332287332425)) (node (lf 113039213253971786519461942) (lf 138546787237934) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10134659219) (lf 89620667285532) (lf 828753594659684360) (lf 10134659219)) (node (lf 4094009373) (lf 86871619518494) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 900806792127774750) (lf 14832803997) (lf 14832803997)) (node (lf 2072701) (lf 1116992771199598646) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 4295327779) (lf 828752495148040206) (lf 10551960982613777399830)) (node (lf 57729796874311) (lf 100065759313974) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 963880277192015912) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 9298077857433082495048) (lf 3473695) (lf 3473695))) (node (node (lf 11068316684945203691532) (lf 1008906383028650038) (lf 9076689887159191650340) (lf 11068316684945203691532)) (node (lf 53331750412361) (lf 9371657643955939688476) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484301) (lf 1008918473160097836) (lf 16980484301) (lf 16980484301)) (node (lf 3539277) (lf 9372081019704308629600) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1089541) (lf 86871619690526) (lf 1044943973456347206) (lf 1089541)) (node (lf 9076653868811560468630) (lf 1117009263874179139) (lf 9076861052532334362712) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 1008893184392364062) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310192311) (lf 819754092523339828) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7822230218758660702340) (lf 1144021518205829148) (lf 1044942872669356040) (lf 7822230218758660702340)) (node (lf 8523341871) (lf 100065759117352) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 9150539910550412492830) (lf 17114603743) (lf 17114603743)) (node (lf 8523849849) (lf 8265096208204882935862) (lf 8523849849) (lf 8523849849))) (node (node (lf 352291) (lf 136352529055788) (lf 972886377069330446) (lf 352291)) (node (lf 119310502125765) (lf 918844285347528776) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 1144030862041055272) (lf 7449927751) (lf 7449927751)) (node (lf 3506477) (lf 9372081006510169096264) (lf 3506477) (lf 3506477))) (node (node (lf 3691421747) (lf 116561319460928) (lf 7231952430489609371686) (lf 3691421747)) (node (lf 64327135043605) (lf 963856087935991836) (lf 64327135043605) (lf 64327135043605)) (node (lf 15973843176) (lf 1117015860944044076) (lf 15973843176) (lf 15973843176)) (node (lf 3359063) (lf 91269867290636) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 10939990094) (lf 1108015258624950299) (lf 2617319431)) (node (lf 136901614297241) (lf 1135030262339436640) (lf 136901614297241) (lf 136901614297241)) (node (lf 1007711) (lf 954849988058660894) (lf 1007711) (lf 1007711)) (node (lf 8121131097) (lf 9298059832039456702516) (lf 8121131097) (lf 8121131097))) (node (node (lf 118209782210711) (lf 1008893184392585246) (lf 91262015356940) (lf 118209782210711)) (node (lf 97926090784102505085681668) (lf 116558433779756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 139646432804904) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 1135017065582231616) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682161262724) (lf 123151745310766) (lf 738672807629848598) (lf 1026919682161262724)) (node (lf 44535388921925) (lf 123155503644750) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 117653515911212) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 9298167931624653324364) (lf 3522871) (lf 3522871))) (node (node (lf 64325255864341) (lf 109956397858883) (lf 8781695105466144456742) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 7822239228152575868956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 112434676557187077582389332) (lf 100059853537326) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3490145) (lf 10402529294) (lf 3490145) (lf 3490145)))) (node (node (node (lf 24740957888523) (lf 139648178307139) (lf 127550328258568) (lf 24740957888523)) (node (lf 1548459) (lf 85772107874332) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 7822239229252087496734) (lf 1810525) (lf 1810525)) (node (lf 136905641107641) (lf 8265105214304626065460) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878684850667668) (lf 13086752808) (lf 1062940778772611084) (lf 972878684850667668)) (node (lf 98530627489893313900199942) (lf 138548666662958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 954863182198259752) (lf 1925315) (lf 1925315)) (node (lf 3162383) (lf 1008922871206674496) (lf 3162383) (lf 3162383))) (node (node (lf 31338833174537) (lf 954862087988478004) (lf 7305739405685070168100) (lf 31338833174537)) (node (lf 129757137707210) (lf 1135043455740772472) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449960523) (lf 1008906378532012076) (lf 7449960523) (lf 7449960523)) (node (lf 3178821) (lf 1144050653250650190) (lf 3178821) (lf 3178821))) (node (node (lf 9002839869819446395028) (lf 954875276826345539) (lf 1062950674377605176) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 9298059818845317169180) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513108) (lf 138546787123246) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3285391) (lf 828752495148040219) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1071957876786708536) (lf 1204357)) (node (lf 135802505339063) (lf 136347495546947) (lf 972886377069412422) (lf 135802505339063)) (node (lf 12691900407449987481672) (lf 9298122869240100470812) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905775538391) (lf 1117009263874179118) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 46731190509587) (lf 954870333855924252) (lf 1062940778772611080) (lf 46731190509587)) (node (lf 16980091061) (lf 900806797093830686) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 7822338308443889827870) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 8265042165009354391606) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999903581552459926) (lf 109964249595948) (lf 972867685371379726) (lf 999903581552459926)) (node (lf 57729259986953) (lf 1116992773347541046) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 112155421147176) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 1144024264971239496) (lf 3227941) (lf 3227941))) (node (node (lf 25841409253391) (lf 1135007169977540662) (lf 1071946878650286116) (lf 25841409253391)) (node (lf 1513262256791076936) (lf 1008892084880736284) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 61030076637231) (lf 136347495546924) (lf 61030076637231) (lf 61030076637231)) (node (lf 3539279) (lf 90170355646472) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630585349) (lf 98966986489908) (lf 127553751547984) (lf 4630585349)) (node (lf 66524279136309) (lf 1144030862041055299) (lf 9076870070726705397868) (lf 66524279136309)) (node (lf 136903762026649) (lf 86865713922078) (lf 136903762026649) (lf 136903762026649)) (node (lf 9150697582724241866934) (lf 900818886352961588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 30238650327059) (lf 86865915265054) (lf 118753162035208) (lf 30238650327059)) (node (lf 17114325151) (lf 117657945423912) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 9298122870339612098590) (lf 1843297) (lf 1843297)) (node (lf 8523817025) (lf 9298122883533751631926) (lf 8523817025) (lf 8523817025))) (node (node (lf 1400995) (lf 139651063988268) (lf 1108015258624950286) (lf 1400995)) (node (lf 1044953874296258756) (lf 1117002668952191048) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 6912794663) (lf 1144031961552699432) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 1135019264605536332) (lf 3506479) (lf 3506479))) (node (node (lf 16308936883) (lf 123151745310784) (lf 8707691956389057855526) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 1144000075715166236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 1144050653250650156) (lf 16577896691) (lf 16577896691)) (node (lf 3539287) (lf 16844980236) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617434119) (lf 116558433779779) (lf 939622408) (lf 2617434119)) (node (lf 1116994424628740248) (lf 1144037459110920259) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827037) (lf 1134993975837835294) (lf 1827037) (lf 1827037)) (node (lf 8121032761) (lf 7896125296833490157620) (lf 8121032761) (lf 8121032761))) (node (node (lf 7896026202252887867526) (lf 1116999920575774750) (lf 747687700647411724) (lf 7896026202252887867526)) (node (lf 125907840344261) (lf 138548666662956) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 5234868264) (lf 942147) (lf 942147)) (node (lf 3482023) (lf 963882476215304256) (lf 3482023) (lf 3482023))) (node (node (lf 88858040197222780681601030) (lf 136352529055790) (lf 747680006884605974) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 963886878691082324) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 139646432821292) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391803) (lf 9372081008709192351820) (lf 3391803) (lf 3391803))) (node (node (lf 93091568025198314593337364) (lf 963880277192015939) (lf 7305793459875714990136) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 9297978754052024352796) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641320629) (lf 963870381587218478) (lf 136905641320629) (lf 136905641320629)) (node (lf 3228003) (lf 130852286480398) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9887797112474035109892) (lf 89620666974236) (lf 882786895388639240) (lf 9887797112474035109892)) (node (lf 1564843) (lf 85772108038172) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 9297978755151535980574) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521802424) (lf 9150593965840568942644) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302683) (lf 10939383848) (lf 891820483057057804) (lf 1302683)) (node (lf 118210990497927) (lf 900818891721736244) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 1144014369366392872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162391) (lf 1008923970718318656) (lf 3162391) (lf 3162391))) (node (node (lf 57728185999397) (lf 1008905279020490804) (lf 8707691955289546227748) (lf 57728185999397)) (node (lf 61028331806791) (lf 711654505984540700) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943787) (lf 5235015724) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 9371909876321398472788) (lf 3162439) (lf 3162439))) (node (node (lf 31339772796967) (lf 1008918477656555596) (lf 8707908139066776682552) (lf 31339772796967)) (node (lf 135804116066455) (lf 8265060165114212745244) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 1144024264971190318) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3309941) (lf 90170356006948) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204359) (lf 3178881) (lf 1044942876092203076) (lf 1204359)) (node (lf 135801968418983) (lf 138551552344142) (lf 9076861042636729712710) (lf 135801968418983)) (node (lf 119311441764505) (lf 9371954881531346681884) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204444672183) (lf 1117010363385823278) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99516339658901) (lf 1008892084880957468) (lf 891813885987192840) (lf 99516339658901)) (node (lf 4362592311) (lf 963857191877132318) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 9298077834343338311710) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 7822338321638029361206) (lf 2089087) (lf 2089087))) (node (node (lf 1843359) (lf 13086867500) (lf 1098968476816801806) (lf 1843359)) (node (lf 57730333745221) (lf 112160387203136) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 1135019264605519912) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 9371900862525073948744) (lf 3227943) (lf 3227943))) (node (node (lf 61027123585039) (lf 112161125400640) (lf 8781623046772594769956) (lf 61027123585039)) (node (lf 14430150867) (lf 1116978477548273692) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538450182190) (lf 1008922871206674476) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3293521) (lf 108862053597192) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483200005) (lf 10201071651) (lf 135250333057104) (lf 2483200005)) (node (lf 35737953542185) (lf 1117010363385823299) (lf 35737953542185) (lf 35737953542185)) (node (lf 136903761928345) (lf 1008893184392396830) (lf 136903761928345) (lf 136903761928345)) (node (lf 8121147509) (lf 963869282075672628) (lf 8121147509) (lf 8121147509))) (node (node (lf 47832447049751) (lf 86865915412510) (lf 1044953867785797640) (lf 47832447049751)) (node (lf 614467) (lf 139648178307112) (lf 614467) (lf 614467)) (node (lf 15101321433) (lf 9298275992726942973982) (lf 15101321433) (lf 15101321433)) (node (lf 8389402689) (lf 9298276005921082507318) (lf 8389402689) (lf 8389402689))) (node (node (lf 24741763391493) (lf 4496818222) (lf 7305793440084505690132) (lf 24741763391493)) (node (lf 127557845983430) (lf 954875281389813836) (lf 127557845983430) (lf 127557845983430)) (node (lf 15638257831) (lf 1135043453861691432) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 9150539935839179931724) (lf 3391797) (lf 3391797))) (node (node (lf 1482805) (lf 136352529055808) (lf 8707745999584586399782) (lf 1482805)) (node (lf 119311307415701) (lf 7822230220953321111580) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 918833285130780718) (lf 16577880243) (lf 16577880243)) (node (lf 3391835) (lf 135250333057036) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 123158389784672) (lf 5368807432) (lf 13356032135)) (node (lf 516147) (lf 1135043458626453624) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 7822230222052832739358) (lf 1810587) (lf 1810587)) (node (lf 136905775554793) (lf 954862082686828596) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715094462613) (lf 1135014319085289502) (lf 1044925280483049484) (lf 101715094462613)) (node (lf 8412670172896167502018) (lf 10201071662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 98960341893160) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1144026463994478656) (lf 3211529) (lf 3211529))) (node (node (lf 100066766635142) (lf 139648916504622) (lf 6789149506826970382372) (lf 100066766635142)) (node (lf 100344827939109294114947084) (lf 1144030863786229844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712016103) (lf 963869282075574316) (lf 16712016103) (lf 16712016103)) (node (lf 3350935) (lf 1144030862041055310) (lf 3350935) (lf 3350935))) (node (node (lf 134702859493557) (lf 1117002671837872200) (lf 8707746009480191049784) (lf 134702859493557)) (node (lf 65426781003799) (lf 85767141982236) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028053) (lf 1144014369366392878) (lf 139104933028053) (lf 139104933028053)) (node (lf 3260777) (lf 972858891627593748) (lf 3260777) (lf 3260777)))) (node (node (node (lf 43433863536651) (lf 85766403637276) (lf 747687700647411720) (lf 43433863536651)) (node (lf 1548349) (lf 954848893110747164) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 86866653610014) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 9372062981116543303732) (lf 1024123) (lf 1024123))) (node (node (lf 10478020865789331144716) (lf 138549404860456) (lf 118753162035212) (lf 10478020865789331144716)) (node (lf 8486466154191170060422) (lf 963869286505037876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 116553870213160) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 1117015860944044096) (lf 3391773) (lf 3391773))) (node (node (lf 3154485291) (lf 1135006073083625524) (lf 882795692287361060) (lf 3154485291)) (node (lf 61028197556239) (lf 711654507326717980) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788191944845590604) (lf 136347495432236) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293511) (lf 9372062998708729348180) (lf 3293511) (lf 3293511))) (node (node (lf 65424767508519) (lf 1117004870861127756) (lf 7969885260326791331908) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 963856087936253980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827109511255) (lf 1008918473160097838) (lf 69827109511255) (lf 69827109511255)) (node (lf 3309943) (lf 1071946881670430756) (lf 3309943) (lf 3309943)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1062940781927301158) (lf 155653)) (node (lf 65424633159703) (lf 116553870327875) (lf 1044942872669454404) (lf 65424633159703)) (node (lf 66526426882133) (lf 7896161312436369653788) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826975162423) (lf 117653516173358) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1204243) (lf 900827138327379996) (lf 1062939679260966920) (lf 1204243)) (node (lf 4094074925) (lf 1144000077460652060) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1134993975837982750) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 954863182198341686) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 139651063988264) (lf 1071975465952673804) (lf 1302559)) (node (lf 57729259987013) (lf 100065759199286) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 139646432968744) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 1144052852273938496) (lf 3359007) (lf 3359007))) (node (node (lf 24741897609229) (lf 100066497396790) (lf 8560181053094384680996) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 8264852999531353325596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 1135017065582231596) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391821) (lf 9372081014206750490710) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 89620667891740) (lf 108859906195526) (lf 1335443)) (node (lf 9076653869361651925142) (lf 1008922871206674499) (lf 1108015258624950352) (lf 9076653869361651925142)) (node (lf 119311441666201) (lf 86865713889310) (lf 119311441666201) (lf 119311441666201)) (node (lf 140204310421687) (lf 1135043453861691438) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6641530511650192507012) (lf 1134992876326379548) (lf 891820483057057800) (lf 6641530511650192507012)) (node (lf 4228309023) (lf 10200907816) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 1134993975838097438) (lf 6375989279) (lf 6375989279)) (node (lf 1148555360443547838) (lf 1008906378532208694) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123155906789528) (lf 123156241842220) (lf 1071947978161569806) (lf 123155906789528)) (node (lf 57729796874249) (lf 136349643374656) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 963886874261880872) (lf 7047274567) (lf 7047274567)) (node (lf 3375405) (lf 9371954905720602493000) (lf 3375405) (lf 3375405))) (node (node (lf 11142328850567594819598) (lf 5235040320) (lf 8781713118765142343716) (lf 11142328850567594819598)) (node (lf 64327403610181) (lf 85766202310684) (lf 64327403610181) (lf 64327403610181)) (node (lf 1958125) (lf 1117010363385823276) (lf 1958125) (lf 1958125)) (node (lf 3473749) (lf 135250333057032) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 109961363914819) (lf 1108013062084804712) (lf 1105927)) (node (lf 11511308769138242388008) (lf 1117015863829921888) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 761939) (lf 86865713938462) (lf 761939) (lf 761939)) (node (lf 66528440295513) (lf 7527172400960118521908) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 100615582834823) (lf 918841536971112478) (lf 1071986461069115400) (lf 100615582834823)) (node (lf 1728707) (lf 109961363914796) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 4295327784) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 963880277192015936) (lf 3195139) (lf 3195139))) (node (node (lf 98967120789636) (lf 10939383854) (lf 8781623037976501747732) (lf 98967120789636)) (node (lf 15772262603) (lf 1144026465739718732) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 4295344172) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 9298122895628379537484) (lf 3408183) (lf 3408183))) (node (node (lf 33538930286629) (lf 139646432993344) (lf 8560262118987189125158) (lf 33538930286629)) (node (lf 9003002018649834406084) (lf 819740898383806492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867061) (lf 1116991671687872558) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375457) (lf 107762541953038) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1188989886728839174) (lf 138548666662979) (lf 101158827966472) (lf 1188989886728839174)) (node (lf 94905178124558540946620442) (lf 1144052852273938499) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 9371756724247253647390) (lf 1728667) (lf 1728667)) (node (lf 136905775325369) (lf 1144013269854961716) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563877013) (lf 10939121704) (lf 891803990382395404) (lf 14563877013)) (node (lf 1630279) (lf 117657945423918) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 100059853537320) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 138546787237952) (lf 3195149) (lf 3195149))) (node (node (lf 31338833174565) (lf 918833285130903604) (lf 8781397866791225835556) (lf 31338833174565)) (node (lf 1062970472097464516) (lf 1117015863091724384) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1117020816129425608) (lf 100059853537324) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506497) (lf 1135030259721961550) (lf 3506497) (lf 3506497))) (node (node (lf 6936804533563976614036) (lf 112155421147171) (lf 8560181064089500958776) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1134992876326354972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 117653516058670) (lf 139104664461525) (lf 139104664461525)) (node (lf 3162479) (lf 747687700647411739) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 1044936279022436408) (lf 77978150488493595035746308)) (node (lf 135802102669491) (lf 123151745400899) (lf 8781623064364780814404) (lf 135802102669491)) (node (lf 66526963769429) (lf 9371900838335818137628) (lf 66526963769429) (lf 66526963769429)) (node (lf 113038991888536552793096246) (lf 139646433083438) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12013723795) (lf 85767142006812) (lf 91264834125832) (lf 12013723795)) (node (lf 8389107757) (lf 810734804546256926) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 8265042151815214858270) (lf 16980353229) (lf 16980353229)) (node (lf 8389566573) (lf 1135007169977516086) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960982613777399822) (lf 10939269164) (lf 882795691481792526) (lf 10551960982613777399822)) (node (lf 44535120453641) (lf 954863186761908278) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 1008916274136809512) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 9371864833728054919240) (lf 3490079) (lf 3490079))) (node (node (lf 11068532865973856059428) (lf 1008906378532118582) (lf 972867685371740196) (lf 11068532865973856059428)) (node (lf 53331750395977) (lf 85764994301980) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 116553870327852) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359055) (lf 9372081032898448162936) (lf 3359055) (lf 3359055)))) (node (node (node (lf 872488965) (lf 10939990056) (lf 1062958374113345606) (lf 872488965)) (node (lf 1515577) (lf 1135023665269669972) (lf 9003083083436616695896) (lf 1515577)) (node (lf 123709622493337) (lf 1134993975837786142) (lf 123709622493337) (lf 123709622493337)) (node (lf 9372063017957968363734) (lf 819754093462863924) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7822230220957683957892) (lf 89620801191966) (lf 108857020432392) (lf 7822230220957683957892)) (node (lf 8523341855) (lf 10201071656) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 9298113863140357341214) (lf 17114587351) (lf 17114587351)) (node (lf 8523849825) (lf 9150539923744552026166) (lf 8523849825) (lf 8523849825))) (node (node (lf 417827) (lf 138549404860460) (lf 129749620490254) (lf 417827)) (node (lf 128106595147973) (lf 109961363963976) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1008923970718318632) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 963882476215320652) (lf 3359023) (lf 3359023))) (node (node (lf 3691405331) (lf 117653516083264) (lf 828753596270444582) (lf 3691405331)) (node (lf 102762974726248130400632900) (lf 1008892084880785436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 1135030259721961516) (lf 1990771) (lf 1990771)) (node (lf 3408215) (lf 101165472088076) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764803079) (lf 10201186371) (lf 1108015261108060268) (lf 4764803079)) (node (lf 136901614280857) (lf 1135030259721961539) (lf 136901614280857) (lf 136901614280857)) (node (lf 680011) (lf 963857187447619614) (lf 680011) (lf 680011)) (node (lf 66528306077785) (lf 9371846808334429126708) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6715326495144419672198) (lf 1008913529518686238) (lf 5368823820) (lf 6715326495144419672198)) (node (lf 97926681079912863791333380) (lf 117657945423916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 98959536537640) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 1144024264971190336) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 123158389325870) (lf 7969732112650693017622) (lf 1026919682161262724)) (node (lf 59928820162629) (lf 136349643374670) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 123151745138732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178809) (lf 9371954907919625748556) (lf 3178809) (lf 3178809))) (node (node (lf 64324987297813) (lf 109964249645128) (lf 9003056034351061729318) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 7896026204447548293148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582389300) (lf 918834384642424878) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3514795) (lf 16844980238) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957888517) (lf 139651064201342) (lf 129749619949576) (lf 24740957888517)) (node (lf 1548443) (lf 85772107890716) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 7896026205547059920926) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 9150548929844295155764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 237595) (lf 109962102112296) (lf 1071947978161569804) (lf 237595)) (node (lf 98531217785703672605851654) (lf 139648178307118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 1008906378532012072) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 1117009263874179136) (lf 3211535) (lf 3211535))) (node (node (lf 57728185999399) (lf 954862082686738484) (lf 828752496758816804) (lf 57728185999399)) (node (lf 1062970472097464516) (lf 1144050654995529848) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 1116992771199516716) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 1144052852273938510) (lf 3195205) (lf 3195205))) (node (node (lf 9002857884217955877012) (lf 954875284275494988) (lf 1098979471933440056) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 9371846795140289593372) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298276040563618513076) (lf 139646432968750) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3309935) (lf 828752501791981604) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 891820483057057819) (lf 1335429)) (node (lf 101717107859607) (lf 136352529055822) (lf 1044943972181082182) (lf 101717107859607)) (node (lf 123709622509781) (lf 9371909845535072895004) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775538359) (lf 1135023662652096558) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29139004465157) (lf 963856087936163868) (lf 1071947978161569800) (lf 29139004465157)) (node (lf 16980091037) (lf 918821195603345438) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 7896125284738862252062) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054572732) (lf 9150485880549023481910) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10671595673) (lf 112161125400620) (lf 1044925280483049486) (lf 10671595673)) (node (lf 48933703852101) (lf 1135007171857055798) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 954875276826345512) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 8265096218100487585864) (lf 3309861) (lf 3309861))) (node (node (lf 61026049810447) (lf 1144014371850010678) (lf 1098968476817162276) (lf 61026049810447)) (node (lf 1513262256791060552) (lf 1144000075715117084) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 61029808201775) (lf 138546787237932) (lf 61029808201775) (lf 61029808201775)) (node (lf 3178833) (lf 91269867290632) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 98966247596084) (lf 129752774836304) (lf 1409392645)) (node (lf 35737953558569) (lf 1144030866671910996) (lf 9076897092324469669996) (lf 35737953558569)) (node (lf 136904298930377) (lf 86866653446174) (lf 136904298930377) (lf 136904298930377)) (node (lf 9372063017957162926262) (lf 918833285130879028) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 47830836371475) (lf 810737553727979550) (lf 127550328799240) (lf 47830836371475)) (node (lf 1441187619047702584) (lf 123155503644712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338137) (lf 9150593953745941037086) (lf 6510338137) (lf 6510338137)) (node (lf 8523620417) (lf 9150593966940080570422) (lf 8523620417) (lf 8523620417))) (node (node (lf 1466531) (lf 98960543219758) (lf 6789140490831622602772) (lf 1466531)) (node (lf 118760746303684) (lf 1135017067461705800) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040927463) (lf 1117015860944044072) (lf 16040927463) (lf 16040927463)) (node (lf 3522863) (lf 1144026463994495052) (lf 3522863) (lf 3522863))) (node (node (lf 12282388627) (lf 123158389325888) (lf 8781478932684030279718) (lf 12282388627)) (node (lf 134704470319301) (lf 810733699129049116) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 1144052852273938476) (lf 16443662547) (lf 16443662547)) (node (lf 3227993) (lf 127553751547916) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4765048839) (lf 117658684162134) (lf 90162369495048) (lf 4765048839)) (node (lf 1116994424628740248) (lf 1144037463741677664) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1810643) (lf 1144001175226794014) (lf 1810643) (lf 1810643)) (node (lf 8120901689) (lf 8265060178308352278580) (lf 8120901689) (lf 8120901689))) (node (node (lf 7896026205551489900678) (lf 1134993975837745182) (lf 828752495148040204) (lf 7896026205551489900678)) (node (lf 125908377215173) (lf 139648178307116) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 123151745138728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 1008918473160097856) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 138549404860462) (lf 7231952421693516349462) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 1008922874964869204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 98960341893164) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 1008922871206674510) (lf 3440955) (lf 3440955))) (node (node (lf 93091568025196665124454420) (lf 963880284506996808) (lf 882806687403638840) (lf 93091568025196665124454420)) (node (lf 65426915254343) (lf 9371765730346996776988) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 1008906378532012078) (lf 139104664576213) (lf 139104664576213)) (node (lf 3309923) (lf 138004682096654) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9887797121270128132100) (lf 89620667007004) (lf 891794094777597960) (lf 9887797121270128132100)) (node (lf 1564827) (lf 900805697582202908) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 9371765731446508404766) (lf 6241820749) (lf 6241820749)) (node (lf 9187586568371679461560) (lf 9298167918430513791028) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269907) (lf 123156241842216) (lf 972885277557686284) (lf 1269907)) (node (lf 1035945575462789314) (lf 918833290231250996) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 109955995140136) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 1117010363385823296) (lf 3277079) (lf 3277079))) (node (node (lf 57727112224777) (lf 1008913530995081268) (lf 8781478931584518651940) (lf 57727112224777)) (node (lf 44535523106831) (lf 711654506118758428) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023324234301610) (lf 116553870213164) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 9150593983432754987092) (lf 3211591) (lf 3211591))) (node (node (lf 31339772796951) (lf 1008918473160097859) (lf 9003056044246666379320) (lf 31339772796951)) (node (lf 9076798002144061571270) (lf 9150503880653881835548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040562678857908) (lf 112155421147182) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3211639) (lf 137999715794980) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1335431) (lf 3211649) (lf 1062957274601717828) (lf 1335431)) (node (lf 135801968418967) (lf 139648916504654) (lf 1044953867785797712) (lf 135801968418967)) (node (lf 123709622509769) (lf 9298275991627431346204) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775440087) (lf 1135024762163740718) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 99516071190661) (lf 1008913529384468508) (lf 101160438923272) (lf 99516071190661)) (node (lf 4362592303) (lf 1008893188150919198) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 954849988058923038) (lf 6376054863) (lf 6376054863)) (node (lf 8523800687) (lf 8265060179407863906358) (lf 8523800687) (lf 8523800687))) (node (node (lf 1286297) (lf 116553870237740) (lf 891803990382395406) (lf 1286297)) (node (lf 48933166948361) (lf 10201186368) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 1144026463994478632) (lf 15369543845) (lf 15369543845)) (node (lf 3260711) (lf 8265105225299742343240) (lf 3260711) (lf 3260711))) (node (node (lf 11142112669538808283150) (lf 112155286855744) (lf 9076770951952484466724) (lf 11142112669538808283150)) (node (lf 16309199059) (lf 1134992876326191132) (lf 16309199059) (lf 16309199059)) (node (lf 17114718443) (lf 1117009263874179116) (lf 17114718443) (lf 17114718443)) (node (lf 3342673) (lf 10402529288) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 10939990080) (lf 1062968269717995608) (lf 4630683653)) (node (lf 66524816023605) (lf 1135024762163740739) (lf 66524816023605) (lf 66524816023605)) (node (lf 9150593986187843240136) (lf 1116979577059901470) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 66528440393833) (lf 1008905279020466228) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10256632915856606773254) (lf 107212987432990) (lf 1071975465952673800) (lf 10256632915856606773254)) (node (lf 680003) (lf 10200924204) (lf 680003) (lf 680003)) (node (lf 15101305049) (lf 9372062969021915398174) (lf 15101305049) (lf 15101305049)) (node (lf 8120967233) (lf 9372080996614564446262) (lf 8120967233) (lf 8120967233))) (node (node (lf 29139809902597) (lf 13086752814) (lf 882786896194338836) (lf 29139809902597)) (node (lf 127557845983428) (lf 963882480644571212) (lf 127557845983428) (lf 127557845983428)) (node (lf 16577847527) (lf 1144050653250650152) (lf 16577847527) (lf 16577847527)) (node (lf 3424565) (lf 9298113888429124780108) (lf 3424565) (lf 3424565))) (node (node (lf 31339638579237) (lf 138549404860480) (lf 891803991053746214) (lf 31339638579237)) (node (lf 134704738771093) (lf 7896017197248293535772) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 98961281417262) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3440987) (lf 82471626653710) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1188972292462395396) (lf 136350381834360) (lf 129749619933192) (lf 1188972292462395396)) (node (lf 516139) (lf 1144050655733727352) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 7896017198347805163550) (lf 1827027) (lf 1827027)) (node (lf 136905775554777) (lf 963869282075787316) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12416393367) (lf 1144001175226966046) (lf 1062939679260966924) (lf 12416393367)) (node (lf 7822338331541218279556) (lf 109961363914798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 900818886352863272) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 116553870327872) (lf 3227913) (lf 3227913))) (node (node (lf 126456052375714) (lf 819754092724666420) (lf 747687703466000420) (lf 126456052375714)) (node (lf 100344827939107644646129676) (lf 1008923974476496982) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 1008905279020367916) (lf 15638257865) (lf 15638257865)) (node (lf 3375425) (lf 1008923970718318670) (lf 3375425) (lf 3375425))) (node (node (lf 101716973625493) (lf 1135017065582231619) (lf 9002893914660080746552) (lf 101716973625493)) (node (lf 65427317907479) (lf 954848888547180572) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104933028021) (lf 109955995140142) (lf 139104933028021) (lf 139104933028021)) (node (lf 3309929) (lf 1044920335634071572) (lf 3309929) (lf 3309929)))) (node (node (node (lf 25840603750407) (lf 819740898585133084) (lf 828752495148040200) (lf 25840603750407)) (node (lf 4362575925) (lf 963856092365504540) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 954849988058808350) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 9372080995515052818484) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038606868) (lf 138546787147816) (lf 127550328799244) (lf 10478164998020038606868)) (node (lf 1035945575395639430) (lf 1008905282778824756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 117653516058664) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 1135030259721961536) (lf 3440925) (lf 3440925))) (node (node (lf 3020251147) (lf 1135006070465912884) (lf 8560172045895129923620) (lf 3020251147)) (node (lf 61028197523471) (lf 7526983236581629083676) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429788191944845393964) (lf 138546787123244) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3342663) (lf 9372081013107238862932) (lf 3342663) (lf 3342663))) (node (node (lf 65424767508503) (lf 1135019267223158860) (lf 8560181070686570725444) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1008892084881047580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511223) (lf 1117004865827602478) (lf 69827109511223) (lf 69827109511223)) (node (lf 3342711) (lf 828753601303609382) (lf 3342711) (lf 3342711)))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 1071947981182058534) (lf 548871)) (node (lf 93696104730989123407855654) (lf 117653516173379) (lf 1062957271447371844) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 8265096193911231774748) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 123151745400878) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675923) (lf 918820090991370268) (lf 1071946878649925640) (lf 1543675923)) (node (lf 4094074909) (lf 86871619469342) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1144001175226941470) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 963870381587300406) (lf 2056435) (lf 2056435))) (node (node (lf 10551816850382935736334) (lf 10939121708) (lf 1108015258624950284) (lf 10551816850382935736334)) (node (lf 40136939708425) (lf 900819991233364022) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 918844280247222312) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 7822338331533634011208) (lf 3408159) (lf 3408159))) (node (node (lf 59926403964965) (lf 100060054945846) (lf 8707755005684329529380) (lf 59926403964965)) (node (lf 44535523156041) (lf 9150296715071022415900) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484325) (lf 1144024264971190316) (lf 16980484325) (lf 16980484325)) (node (lf 3457357) (lf 9298276029010826690656) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 85772108062748) (lf 138001997496390) (lf 1597587)) (node (lf 9076626847213796245654) (lf 1008922877850550356) (lf 8781695132953935151192) (lf 9076626847213796245654)) (node (lf 136903762043033) (lf 918821190502776862) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204310323415) (lf 1144050653250650158) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7822122132367603810436) (lf 1144003926019784732) (lf 107757508788232) (lf 7822122132367603810436)) (node (lf 8523341879) (lf 10200924200) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 7896161313535881281566) (lf 8523603999) (lf 8523603999)) (node (lf 1148555359906676926) (lf 1116992771199713334) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 303139) (lf 123151745310764) (lf 972878680487821326) (lf 303139)) (node (lf 57730333745161) (lf 138548666662976) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 1008922871206674472) (lf 7047274535) (lf 7047274535)) (node (lf 3391789) (lf 9298276015816687157320) (lf 3391789) (lf 3391789))) (node (node (lf 91277957943849737030778894) (lf 13086867520) (lf 9076861023945032040484) (lf 91277957943849737030778894)) (node (lf 48933972254741) (lf 85767141834780) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958121) (lf 1135024762163740716) (lf 1958121) (lf 1958121)) (node (lf 3490133) (lf 10401988620) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1006706695) (lf 109964250251336) (lf 1071986464089030764) (lf 1006706695)) (node (lf 101717107974297) (lf 1117015860944044099) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 900806791724908574) (lf 761931) (lf 761931)) (node (lf 66528440295481) (lf 900818886755680308) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 118207768879239) (lf 954849988058832926) (lf 1108015258624950280) (lf 118207768879239)) (node (lf 1613893) (lf 112160387203116) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 5234851880) (lf 827459) (lf 827459)) (node (lf 3219847) (lf 1008916274136809536) (lf 3219847) (lf 3219847))) (node (node (lf 125356406513826) (lf 116553870237742) (lf 9076861015148939018260) (lf 125356406513826)) (node (lf 13758980235) (lf 116558433779790) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 5234868268) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 9371909871923351961676) (lf 3424567) (lf 3424567))) (node (node (lf 31339638464533) (lf 139651063988288) (lf 8781623047872106397734) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 7527091322972686172188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528305913909) (lf 1135006070465789998) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408225) (lf 108862053597198) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188989886728839172) (lf 138551552573564) (lf 108856348885000) (lf 1188989886728839172)) (node (lf 1564861) (lf 1144052856904466556) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 819741997895434270) (lf 1663131) (lf 1663131)) (node (lf 136905641238745) (lf 8265096207105371308084) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119309428007061) (lf 100066497314856) (lf 91264834125836) (lf 119309428007061)) (node (lf 47834058006599) (lf 123155503644718) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 900819985864507432) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 139646433083456) (lf 3244301) (lf 3244301))) (node (node (lf 22542605918217) (lf 98966985883700) (lf 9002758795676143108132) (lf 22542605918217)) (node (lf 120960038027460) (lf 1135030261601239136) (lf 120960038027460) (lf 120960038027460)) (node (lf 1925227) (lf 100060793061420) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 1144037459110920270) (lf 3522881) (lf 3522881))) (node (node (lf 9002857885867424759972) (lf 112161125417036) (lf 8707755016679445807160) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1144000075715313692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461493) (lf 123151745286190) (lf 139104664461493) (lf 139104664461493)) (node (lf 3211631) (lf 747687708499165220) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1062950674377408539) (lf 1106053)) (node (lf 105015777091751) (lf 123158389325902) (lf 8707908145663846449220) (lf 105015777091751)) (node (lf 66526426865737) (lf 8265105201110486532124) (lf 66526426865737) (lf 66526426865737)) (node (lf 113039213253971785714155574) (lf 963886874261880878) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1220629) (lf 107212853329948) (lf 972868784883023880) (lf 1220629)) (node (lf 8389107741) (lf 819742003801014302) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 9298059819944828796958) (lf 14832738461) (lf 14832738461)) (node (lf 114852565098911132447113276) (lf 1144014369366474806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86441664369572064459407374) (lf 4496818220) (lf 891802890870751246) (lf 86441664369572064459407374)) (node (lf 57730333745223) (lf 963870386016665654) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 1135017065582231592) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 1008916274136858696) (lf 3522847) (lf 3522847))) (node (node (lf 11068532865973856059404) (lf 1008913531129298998) (lf 1044925280483409956) (lf 11068532865973856059404)) (node (lf 1513254010252525640) (lf 85766202261532) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1135037413930598604) (lf 117653516173356) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3408207) (lf 10401972232) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409359877) (lf 10201096236) (lf 1071965573368102982) (lf 1409359877)) (node (lf 35737953558581) (lf 1135023662652096579) (lf 9076870059731589120088) (lf 35737953558581)) (node (lf 136903762026697) (lf 1144001175226744862) (lf 136903762026697) (lf 136903762026697)) (node (lf 9372063017957968363702) (lf 8264961099116549947444) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7822230220957885309060) (lf 89620801224734) (lf 972886377069330440) (lf 7822230220957885309060)) (node (lf 12819292319) (lf 109961363914792) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 9371900839435329765406) (lf 14967038111) (lf 14967038111)) (node (lf 8523849793) (lf 9298113876334496874550) (lf 8523849793) (lf 8523849793))) (node (node (lf 1351843) (lf 139648916504620) (lf 1044953867785797646) (lf 1351843)) (node (lf 128107668906183) (lf 963880281621315656) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 1117010363385823272) (lf 7986798663) (lf 7986798663)) (node (lf 3408175) (lf 1008918473160114252) (lf 3408175) (lf 3408175))) (node (node (lf 92487031301390908245950482) (lf 117660831105088) (lf 7969822193439333613606) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 1116978477548290076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 1144037459110920236) (lf 7986913395) (lf 7986913395)) (node (lf 3424599) (lf 107762541953036) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617368583) (lf 13087473742) (lf 1108015258960576620) (lf 2617368583)) (node (lf 101717040857240) (lf 1135030264486920288) (lf 101717040857240) (lf 101717040857240)) (node (lf 1007699) (lf 1008893184392413214) (lf 1007699) (lf 1007699)) (node (lf 66528306077753) (lf 918833285265195060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7895918115861830975622) (lf 1116982328389730334) (lf 882786895388639244) (lf 7895918115861830975622)) (node (lf 97926681115941660810297348) (lf 123155503644716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843811) (lf 4295344168) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 112155421147200) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 136350381572142) (lf 9076536757075279380502) (lf 1368103)) (node (lf 44535388872717) (lf 138548666662990) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757368004680) (lf 136347495284780) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277113) (lf 9298276018015710412876) (lf 3277113) (lf 3277113))) (node (node (lf 93089501971846011145191444) (lf 954873077803057219) (lf 8781713119864653971494) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 8264961085922410414108) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104933028083) (lf 100060793061422) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539297) (lf 127553751547918) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42334217674757) (lf 734173611149213724) (lf 130849265795080) (lf 42334217674757)) (node (lf 2056381) (lf 810733705034629148) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 8264961087021922041886) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 9298122882434240004148) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 253979) (lf 112161125400616) (lf 101160438923276) (lf 253979)) (node (lf 98531217821732469624815622) (lf 819754098428919860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 1116992771199516712) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 1135023662652096576) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241161) (lf 963869282075697204) (lf 7969822192339821985828) (lf 57727112241161)) (node (lf 129757137707204) (lf 1144052854018785404) (lf 129757137707204) (lf 129757137707204)) (node (lf 15906726059) (lf 109955995140140) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 8265105231896812109908) (lf 3227973) (lf 3227973))) (node (node (lf 9002857885867424645268) (lf 963882476215304259) (lf 8560262128882793775160) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 918820091125661724) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618382004) (lf 1008916274136809518) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3482023) (lf 828752499644497956) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 891820486613844036) (lf 1597573)) (node (lf 135802102669479) (lf 138549404860494) (lf 8560262136579375169606) (lf 135802102669479)) (node (lf 119311441764553) (lf 9150593952646429409308) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204444672231) (lf 1144030862041055278) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 1098969576328445960) (lf 46732801187861)) (node (lf 138551150149788) (lf 86871619780638) (lf 138551150149788) (lf 138551150149788)) (node (lf 6510338127) (lf 8265060166213724373022) (lf 6510338127) (lf 6510338127)) (node (lf 1139548160517701820) (lf 9298059833138968330294) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1302685) (lf 112163272884268) (lf 1062939679260966926) (lf 1302685)) (node (lf 57729796874309) (lf 1144014371111813174) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1008918473160097832) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 9150539933640156676168) (lf 3162407) (lf 3162407))) (node (node (lf 34637770711055) (lf 1144014369366499382) (lf 1107975676206120996) (lf 34637770711055)) (node (lf 1728595) (lf 85766202294300) (lf 1728595) (lf 1728595)) (node (lf 69826438094895) (lf 139646433083436) (lf 69826438094895) (lf 69826438094895)) (node (lf 3211601) (lf 101165472088072) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 100066498117686) (lf 130852286480464) (lf 2483134469)) (node (lf 66524816023607) (lf 1008923970718318659) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622395033) (lf 954849988058644510) (lf 123709622395033) (lf 123709622395033)) (node (lf 9372058511608756486326) (lf 98961281515572) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650327047) (lf 810734798842003486) (lf 129749620490248) (lf 30238650327047)) (node (lf 565315) (lf 136349643374632) (lf 565315) (lf 565315)) (node (lf 6510288977) (lf 9298167906335885885470) (lf 6510288977) (lf 6510288977)) (node (lf 8389599329) (lf 9298167919530025418806) (lf 8389599329) (lf 8389599329))) (node (node (lf 1351717) (lf 100060054863918) (lf 738671708118220820) (lf 1351717)) (node (lf 127556839325892) (lf 1144024266716463176) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577798375) (lf 1135030259721961512) (lf 16577798375) (lf 16577798375)) (node (lf 3277107) (lf 7896161338824648720460) (lf 3277107) (lf 3277107))) (node (node (lf 16308953267) (lf 136350381572160) (lf 9002839861568947552294) (lf 16308953267)) (node (lf 117112149942421) (lf 7527082315773431414812) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 819754091852234798) (lf 16443662515) (lf 16443662515)) (node (lf 3342681) (lf 129752774836236) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11208417415) (lf 117657945423939) (lf 91262015340552) (lf 11208417415)) (node (lf 136351858475160) (lf 1135043456478969976) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810635) (lf 810734798640676894) (lf 1810635) (lf 1810635)) (node (lf 66527500640313) (lf 9150503893848021368884) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7896026205551422750854) (lf 1134996726899245086) (lf 882795691481792524) (lf 7896026205551422750854)) (node (lf 125908377247941) (lf 98966247473198) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 138546786975784) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1117004865827602496) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 138546787147822) (lf 7305739397988488773654) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 1117009266021957716) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282196222757367775272) (lf 98961281417260) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473723) (lf 1117009263874179150) (lf 3473723) (lf 3473723))) (node (node (lf 93091568025198314593222676) (lf 1008916280780783688) (lf 7969876246530466807864) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 900805692213428252) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 1116992771199516718) (lf 139104664576181) (lf 139104664576181)) (node (lf 3211625) (lf 135250333057038) (lf 3211625) (lf 3211625)))) (node (node (node (lf 25840603750411) (lf 85766403620892) (lf 81369229328392) (lf 25840603750411)) (node (lf 1466539) (lf 918820096091717660) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 900806791725056030) (lf 8389369941) (lf 8389369941)) (node (lf 1121531562716496056) (lf 9371954894725486215220) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269899) (lf 123158389325864) (lf 1044942872669356044) (lf 1269899)) (node (lf 963880284776317062) (lf 98966247686196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 112155286831144) (lf 7315726437) (lf 7315726437)) (node (lf 3326231) (lf 1135024762163740736) (lf 3326231) (lf 3326231))) (node (node (lf 57728185999369) (lf 1116991674574110772) (lf 9002839860469435924516) (lf 57728185999369)) (node (lf 61028331806735) (lf 6641539521041959993372) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 117653516058668) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 9298167936022699835476) (lf 3227975) (lf 3227975))) (node (node (lf 65424767508531) (lf 1008918479804039244) (lf 9076861034940148318264) (lf 65424767508531)) (node (lf 9076798002144061571222) (lf 9298077833243826683932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 954875276826345518) (lf 2023543) (lf 2023543)) (node (lf 3252619) (lf 1044925283906158628) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3244417) (lf 1071964473856475204) (lf 1597575)) (node (lf 135801968320663) (lf 139651063988302) (lf 1062968266563715152) (lf 135801968320663)) (node (lf 136904298930391) (lf 9372062967922403770396) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775440055) (lf 1117015860944044078) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117108257235077) (lf 1116978477548462108) (lf 972878680487821320) (lf 117108257235077)) (node (lf 4362592287) (lf 1116979579208007710) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 963857187447881758) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 9150503894947532996662) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15100780697) (lf 116561319460908) (lf 91264834125838) (lf 15100780697)) (node (lf 57729259970569) (lf 116558433779776) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 123151745400872) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 9298122893429356281928) (lf 3309863) (lf 3309863))) (node (node (lf 11142328850567594852390) (lf 112163272884288) (lf 8707908128071660404772) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 1144000075715149852) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 1135023662652096556) (lf 17114718439) (lf 17114718439)) (node (lf 3375445) (lf 127553751547912) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 10201096256) (lf 1071975468972752984) (lf 11074183301)) (node (lf 66524279119913) (lf 1135024766928781398) (lf 66524279119913) (lf 66524279119913)) (node (lf 8265118743802991411352) (lf 1134993975837818910) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 66528440393785) (lf 1116991671687970868) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10256777031044682629126) (lf 900806791725080606) (lf 1062977062656868360) (lf 10256777031044682629126)) (node (lf 1614019) (lf 98966247473196) (lf 1614019) (lf 1614019)) (node (lf 123709958095064) (lf 9372080983420424912926) (lf 123709958095064) (lf 123709958095064)) (node (lf 1729451534465302624) (lf 918844280247222336) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 55528894308389) (lf 109955995164718) (lf 891794095449096212) (lf 55528894308389)) (node (lf 1663051) (lf 1008918476918358092) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1144052852273938472) (lf 16040911047) (lf 16040911047)) (node (lf 3506485) (lf 9371900864724097204300) (lf 3506485) (lf 3506485))) (node (node (lf 31339638579221) (lf 138546787147840) (lf 1044926379995037734) (lf 31339638579221)) (node (lf 134705007206597) (lf 8264952078723155656732) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 954862082686615598) (lf 2007157) (lf 2007157)) (node (lf 3473755) (lf 90170355646478) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1188989884648439812) (lf 136349643374659) (lf 130849265778696) (lf 1188989884648439812)) (node (lf 1007679) (lf 1144050653250650179) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 8264952079822667284510) (lf 1827019) (lf 1827019)) (node (lf 136905775554745) (lf 1008905279020580916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14563877015) (lf 1144021518340046878) (lf 1071946878649925644) (lf 14563877015)) (node (lf 8412634141899923931268) (lf 112160387203118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 918833285130780712) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 117653516173376) (lf 3260681) (lf 3260681))) (node (node (lf 126455045701766) (lf 98966985769012) (lf 7969741127546529169444) (lf 126455045701766)) (node (lf 100344827939109294114897932) (lf 1117010365533585494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 1116991671687872556) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408193) (lf 1117010363385823310) (lf 3408193) (lf 3408193))) (node (node (lf 134702591025317) (lf 1135017070347386952) (lf 9076680890955053170744) (lf 134702591025317)) (node (lf 65426780905495) (lf 963856087936139292) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205973) (lf 112155286831150) (lf 136905641205973) (lf 136905641205973)) (node (lf 3342697) (lf 1044916485665652756) (lf 3342697) (lf 3342697)))) (node (node (node (lf 43433863667727) (lf 89620667170844) (lf 90165322481672) (lf 43433863667727)) (node (lf 4362575917) (lf 1008892088639291420) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 963857187447767070) (lf 8389369885) (lf 8389369885)) (node (lf 1007731) (lf 900819985864589366) (lf 1007731) (lf 1007731))) (node (node (lf 10478164998020038606860) (lf 138551552344104) (lf 130849266335756) (lf 10478164998020038606860)) (node (lf 1646665) (lf 1116991673835913268) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 123151745286184) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 1144037459110920256) (lf 3473693) (lf 3473693))) (node (node (lf 3154468875) (lf 1144013272338382900) (lf 8781532974780047196196) (lf 3154468875)) (node (lf 100949364644900102929465414) (lf 711654508266242076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944442740780) (lf 139646432968748) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3457353) (lf 9371954913417183887446) (lf 3457353) (lf 3457353))) (node (node (lf 30239992635415) (lf 1144026466477916236) (lf 8707755023276515573828) (lf 30239992635415)) (node (lf 1777753) (lf 1116978477548552220) (lf 1777753) (lf 1777753)) (node (lf 66528440148023) (lf 1135019264605519918) (lf 66528440148023) (lf 66528440148023)) (node (lf 3424633) (lf 891803993939427366) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286739) (lf 3391869) (lf 882806692436803640) (lf 286739)) (node (lf 93696104730989123407855638) (lf 117660831105102) (lf 8560262135479863541828) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 9150539909450900865052) (lf 66526963769431) (lf 66526963769431)) (node (lf 113039213253971786519593046) (lf 136347495546926) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 82814444134824463330082835) (lf 918841536836894748) (lf 1098968476816801800) (lf 82814444134824463330082835)) (node (lf 8389107765) (lf 86871619502110) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 7527172388865490616350) (lf 16980353237) (lf 16980353237)) (node (lf 2056427) (lf 1008906378532094006) (lf 2056427) (lf 2056427))) (node (node (lf 10551960965571011592206) (lf 98960543219756) (lf 747687700647411726) (lf 10551960965571011592206)) (node (lf 48933703852103) (lf 918834389742878774) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 954873077803057192) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 8265060189303468556360) (lf 3440927) (lf 3440927))) (node (node (lf 59926403915789) (lf 954863182198366262) (lf 8781541981979301953572) (lf 59926403915789)) (node (lf 53331750412365) (lf 9297870667660967264284) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 954875276826345516) (lf 15906676941) (lf 15906676941)) (node (lf 3490125) (lf 9372063005305799114848) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 89620802109470) (lf 1044943975603830854) (lf 7158066364012550996100)) (node (lf 9076653869361651826838) (lf 1117009266760155220) (lf 8781713147352444665944) (lf 9076653869361651826838)) (node (lf 123709622493385) (lf 954849988058611742) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310323383) (lf 1144052852273938478) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822230220957885309074) (lf 1144000075715338268) (lf 972885277557686280) (lf 7822230220957885309074)) (node (lf 4228243487) (lf 98966247473192) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 8265096195010743402526) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 1135007169977630774) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 319523) (lf 123158389325868) (lf 1044936275599491086) (lf 319523)) (node (lf 99135164195684672269221896) (lf 139648178307136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 1135023662652096552) (lf 7986864231) (lf 7986864231)) (node (lf 3457325) (lf 9372062992111659581512) (lf 3457325) (lf 3457325))) (node (node (lf 1466419) (lf 116553870237760) (lf 9003083054849314373668) (lf 1466419)) (node (lf 64327403610133) (lf 954848888547033116) (lf 64327403610133) (lf 64327403610133)) (node (lf 1941737) (lf 1144031961552699436) (lf 1941737) (lf 1941737)) (node (lf 3539285) (lf 81372115009548) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1543577607) (lf 112160387203139) (lf 1099008061853302892) (lf 1543577607)) (node (lf 136901614297269) (lf 1117015865977405536) (lf 136901614297269) (lf 136901614297269)) (node (lf 1007709) (lf 918821190502826014) (lf 1007709) (lf 1007709)) (node (lf 8121131113) (lf 8265042163909842763828) (lf 8121131113) (lf 8121131113))) (node (node (lf 118209782161559) (lf 1008895937332641822) (lf 90162369511436) (lf 118209782161559)) (node (lf 46734412161093) (lf 10201186348) (lf 46734412161093) (lf 46734412161093)) (node (lf 827427) (lf 123151745122344) (lf 827427) (lf 827427)) (node (lf 3260675) (lf 1117002666804314176) (lf 3260675) (lf 3260675))) (node (node (lf 125355399856260) (lf 123156241842222) (lf 7305649325995941199894) (lf 125355399856260)) (node (lf 1679437) (lf 117657945423950) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 116553870065708) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506487) (lf 9150593979034708475980) (lf 3506487) (lf 3506487))) (node (node (lf 64325255864357) (lf 918844288233209928) (lf 8707908129171172032550) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 819740899323330588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 1144013269854748718) (lf 68727329169461) (lf 68727329169461)) (node (lf 3473761) (lf 138001997414414) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1006739467) (lf 139648916717694) (lf 5368823816) (lf 1006739467)) (node (lf 1548467) (lf 711654513232298012) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 7527091324072197799966) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238713) (lf 9371900851529957670964) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14564139161) (lf 10939269160) (lf 1044926379994693644) (lf 14564139161)) (node (lf 47833655336967) (lf 136349643374638) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990891) (lf 918834384642424872) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 963886874261880896) (lf 3326221) (lf 3326221))) (node (node (lf 57727112241189) (lf 98961281540148) (lf 7231952429390097743908) (lf 57727112241189)) (node (lf 129756131049668) (lf 1144037460855996512) (lf 129756131049668) (lf 129756131049668)) (node (lf 7449976939) (lf 954863182198259756) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 1135043453861691470) (lf 3547567) (lf 3547567))) (node (node (lf 9002857885867424759956) (lf 112163272900684) (lf 972878680488017976) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 8265042150715703230492) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664330421) (lf 136347495432238) (lf 139104664330421) (lf 139104664330421)) (node (lf 3244399) (lf 747687706351681572) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1062950677531951160) (lf 1138821)) (node (lf 105015777091735) (lf 136350381572174) (lf 9076861041537218084932) (lf 105015777091735)) (node (lf 66526963769417) (lf 9150548916650155622428) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204444672243) (lf 1008922871206674478) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 29139004465171) (lf 954848888547205148) (lf 1044926379994693640) (lf 29139004465171)) (node (lf 12685058205) (lf 86871619665950) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 918821190637289502) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703836) (lf 7527172402059630149686) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12819095703) (lf 13086752812) (lf 90165322481678) (lf 12819095703)) (node (lf 48933166964745) (lf 1008906382290452534) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1144024264971190312) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 1135017065582280776) (lf 3195173) (lf 3195173))) (node (node (lf 90673421238057828838834188) (lf 1135007172595253302) (lf 1062939679261327396) (lf 90673421238057828838834188)) (node (lf 1513262256791076940) (lf 85767141785628) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1957999) (lf 123151745400876) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 10401988616) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483101701) (lf 10201096238) (lf 1130534361642156102) (lf 2483101701)) (node (lf 31339772813353) (lf 1135023667417153620) (lf 9076861061328427384936) (lf 31339772813353)) (node (lf 119311307448473) (lf 810734797835304990) (lf 119311307448473) (lf 119311307448473)) (node (lf 9372063017957968232630) (lf 9371765743541136310324) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1237015) (lf 89620801241118) (lf 1044943972181000200) (lf 1237015)) (node (lf 17114325175) (lf 10201186344) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 9150548917749667250206) (lf 17114587295) (lf 17114587295)) (node (lf 8523817057) (lf 9150548930943806783542) (lf 8523817057) (lf 8523817057))) (node (node (lf 1368227) (lf 139646432993324) (lf 1071975465952673806) (lf 1368227)) (node (lf 128107668906181) (lf 1008916277895102536) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 1135024762163740712) (lf 7986798631) (lf 7986798631)) (node (lf 3457327) (lf 1117004865827618892) (lf 3457327) (lf 3457327))) (node (node (lf 12282405043) (lf 123156241842240) (lf 8560118003799113007142) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 1134992876326207516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896947) (lf 1135043453861691436) (lf 7986896947) (lf 7986896947)) (node (lf 3490135) (lf 10402529292) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764852231) (lf 116559172534356) (lf 1130538762238869612) (lf 4764852231)) (node (lf 136351858475188) (lf 1144037461594194016) (lf 136351858475188) (lf 136351858475188)) (node (lf 104576584825608356753915930) (lf 1116979577059917854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121032793) (lf 7822338320538517733428) (lf 8121032793) (lf 8121032793))) (node (node (lf 7896026205551489900690) (lf 1116979577060089886) (lf 82468740972556) (lf 7896026205551489900690)) (node (lf 117111747322053) (lf 136349643374636) (lf 117111747322053) (lf 117111747322053)) (node (lf 876611) (lf 112155286683688) (lf 876611) (lf 876611)) (node (lf 3449251) (lf 954875276826345536) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 136347495456814) (lf 7305658333195195957270) (lf 30239724216359)) (node (lf 59928820162573) (lf 139648178307150) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196222757368004648) (lf 138546786975788) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359035) (lf 9372062994310682837068) (lf 3359035) (lf 3359035))) (node (node (lf 93091568025198314593337380) (lf 954873085252239432) (lf 9076861025044543668262) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 9150404801462079504412) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 954863182198259758) (lf 136905641320661) (lf 136905641320661)) (node (lf 3195235) (lf 129752774836238) (lf 3195235) (lf 3195235)))) (node (node (node (lf 42334217805837) (lf 711654507528044572) (lf 738671705165299720) (lf 42334217805837)) (node (lf 1564851) (lf 819740904289386524) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 9150404802561591132190) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 9371909858729212428340) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286299) (lf 112163272884264) (lf 1062950674377408524) (lf 1286299)) (node (lf 127008023060679) (lf 98966247571508) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 1135007169977434152) (lf 1990819) (lf 1990819)) (node (lf 3424531) (lf 1144030862041055296) (lf 3424531) (lf 3424531))) (node (node (lf 31338833158153) (lf 1008905283517022260) (lf 8560118002699601379364) (lf 31338833158153)) (node (lf 44535523139655) (lf 711654505716105244) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 112155286831148) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 9298122900026426048596) (lf 3293509) (lf 3293509))) (node (node (lf 1499191) (lf 963882483530252364) (lf 8781623057767711047736) (lf 1499191)) (node (lf 122609976533143) (lf 7822338307344378200092) (lf 122609976533143) (lf 122609976533143)) (node (lf 9150688575524852891828) (lf 1135017065582231598) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3195253) (lf 891802894427799588) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 107762542051396) (lf 1138823)) (node (lf 135802102669463) (lf 138546787237955) (lf 8781623065464292442182) (lf 135802102669463)) (node (lf 136903762043093) (lf 9298167905236374257692) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204444672215) (lf 1008923970718318638) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117108257235091) (lf 1008895937198424092) (lf 882806686598234120) (lf 117108257235091)) (node (lf 1564735) (lf 954849992622374942) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 9150503881753393463326) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 918834384776822838) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302681) (lf 10939383852) (lf 1071946878649925646) (lf 1302681)) (node (lf 44535120437257) (lf 109961363914816) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1117004865827602472) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 9298113886230101524552) (lf 3211559) (lf 3211559))) (node (node (lf 61026049777679) (lf 109964249595968) (lf 8560262117887677497380) (lf 61026049777679)) (node (lf 5839167571) (lf 1008892084880769052) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538450182222) (lf 963886874261880876) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3244369) (lf 107762541953032) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 100065759223862) (lf 138004682096720) (lf 4630618117)) (node (lf 66524279136297) (lf 1008923977362178134) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930329) (lf 963857187447603230) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 954862082686713908) (lf 2039929) (lf 2039929))) (node (node (lf 47830836371463) (lf 89620801388574) (lf 130849266335752) (lf 47830836371463)) (node (lf 581699) (lf 138548666662952) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 9371954882630858309662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389599297) (lf 9371954895824997842998) (lf 8389599297) (lf 8389599297))) (node (node (lf 29140078370853) (lf 10939269166) (lf 9002839851673342902292) (lf 29140078370853)) (node (lf 1044953874296258756) (lf 112160387219532) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257863) (lf 1144037459110920232) (lf 15638257863) (lf 15638257863)) (node (lf 3375413) (lf 8265096220299510841420) (lf 3375413) (lf 3375413))) (node (node (lf 8929043885775664726162) (lf 136347495456832) (lf 7305793449980110340134) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 810733700068573212) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 98960341893166) (lf 16577880275) (lf 16577880275)) (node (lf 3359067) (lf 130852286480396) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 123155503644739) (lf 101158827950088) (lf 13355901063)) (node (lf 136351858458776) (lf 1135043453861691459) (lf 136351858458776) (lf 136351858458776)) (node (lf 2056413) (lf 7527082316872943042590) (lf 2056413) (lf 2056413)) (node (lf 113643491687329514818043960) (lf 9371864822732938641460) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893333) (lf 1134993975838007326) (lf 90165322481676) (lf 10268893333)) (node (lf 117111747289221) (lf 100065759117358) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 139646432821288) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 1135019264605519936) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952352403462) (lf 138551552344110) (lf 9076861016248450646038) (lf 88859811120685952352403462)) (node (lf 100344827885064449117683724) (lf 1135023664531472468) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282196222757233557544) (lf 954862082686615596) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3506491) (lf 1135023662652096590) (lf 3506491) (lf 3506491))) (node (node (lf 103916265447589) (lf 1117002666804314179) (lf 8560172056890246201400) (lf 103916265447589)) (node (lf 65426915254295) (lf 918820090991345692) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028069) (lf 1135007169977434158) (lf 139104933028069) (lf 139104933028069)) (node (lf 3228009) (lf 891794098334777364) (lf 3228009) (lf 3228009)))) (node (node (node (lf 43432789794827) (lf 89620667023388) (lf 828744798566531080) (lf 43432789794827)) (node (lf 9224227824150015983770) (lf 85772108152860) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 918821190502973470) (lf 6241820701) (lf 6241820701)) (node (lf 1121530463204868280) (lf 9298276004821570879540) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1286173) (lf 136350381572136) (lf 1044943972181000204) (lf 1286173)) (node (lf 1035937878814244998) (lf 954862087250280500) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 5235015720) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 1144031961552699456) (lf 3375389) (lf 3375389))) (node (node (lf 10920940896786378424328) (lf 1116991671687995444) (lf 7305793448880598712356) (lf 10920940896786378424328)) (node (lf 61028197556295) (lf 6715326497336932417564) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 123151745286188) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260743) (lf 9371954912317672259668) (lf 3260743) (lf 3260743))) (node (node (lf 31339772698647) (lf 1117004865827602499) (lf 891820483728162884) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 9371864809538799108124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440377431) (lf 963882476215304238) (lf 66528440377431) (lf 66528440377431)) (node (lf 3277175) (lf 1062939682415673380) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204363) (lf 3309953) (lf 1107993270875504708) (lf 1204363)) (node (lf 7010591510958326464662) (lf 963886874261880899) (lf 1071975465952673872) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 9372080982320913285148) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775308983) (lf 1135030259721961518) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117110136316053) (lf 1116999920441557020) (lf 1044936275599491080) (lf 117110136316053)) (node (lf 8523358271) (lf 1134993977717522462) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 1008893184392675358) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443678942) (lf 954863182198456374) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1843357) (lf 117653516083244) (lf 1044926379994693646) (lf 1843357)) (node (lf 57730333810761) (lf 117657945423936) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 138546787237928) (lf 7449944167) (lf 7449944167)) (node (lf 3326247) (lf 9150593976835685220424) (lf 3326247) (lf 3326247))) (node (node (lf 11142328842320922066958) (lf 5235015715) (lf 8781695104366632828964) (lf 11142328842320922066958)) (node (lf 1744981) (lf 810733698323693596) (lf 1744981) (lf 1744981)) (node (lf 139654017663206) (lf 1144030862041055276) (lf 139654017663206) (lf 139654017663206)) (node (lf 3391829) (lf 129752774836232) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 13087473728) (lf 1062977065811017832) (lf 13221666949)) (node (lf 66524816023593) (lf 1144031961552699459) (lf 66524816023593) (lf 66524816023593)) (node (lf 9150593986187843240088) (lf 1144001175226777630) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8121147497) (lf 1135006070465888308) (lf 8121147497) (lf 8121147497))) (node (node (lf 10256777044238822162438) (lf 918823944785068062) (lf 1071984262045827080) (lf 10256777044238822162438)) (node (lf 1630403) (lf 100065759117356) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 3087368232) (lf 843877) (lf 843877)) (node (lf 1729451534465302592) (lf 109956397858880) (lf 1729451534465302592) (lf 1729451534465302592))) (node (node (lf 88255274378863047984037892) (lf 112161125400622) (lf 7969885233938512265236) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 1117004867975446604) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 98959536537644) (lf 16040911015) (lf 16040911015)) (node (lf 3522869) (lf 8265105227498765598796) (lf 3522869) (lf 3522869))) (node (node (lf 64325255864371) (lf 138551552344128) (lf 1062940778772955174) (lf 64325255864371)) (node (lf 121510330671253) (lf 9150395794262824747036) (lf 121510330671253) (lf 121510330671253)) (node (lf 64329148440629) (lf 963869282075574318) (lf 64329148440629) (lf 64329148440629)) (node (lf 3539291) (lf 91269867290638) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205152082650513412) (lf 136352529318008) (lf 90162369511432) (lf 9740205152082650513412)) (node (lf 417835) (lf 1144050657881211000) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 9150395795362336374814) (lf 1826971) (lf 1826971)) (node (lf 136905775456473) (lf 1116991671688085556) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119309428007063) (lf 10939105320) (lf 828753594659684364) (lf 119309428007063)) (node (lf 8412670170696942895236) (lf 10201186350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 1008905279020367912) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 123151745400896) (lf 3293449) (lf 3293449))) (node (node (lf 1035927981061849222) (lf 98960543318068) (lf 8560036937906308562980) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 1135024764043100246) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016101) (lf 1135006070465789996) (lf 16712016101) (lf 16712016101)) (node (lf 3440961) (lf 1135024762163740750) (lf 3440961) (lf 3440961))) (node (node (lf 134702591025301) (lf 1144024264971190339) (lf 891813886658396216) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 1008892084880932892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641205941) (lf 5235015726) (lf 136905641205941) (lf 136905641205941)) (node (lf 3195245) (lf 1062934734143586324) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9961593097067773902854) (lf 85766403784732) (lf 972867685371379720) (lf 9961593097067773902854)) (node (lf 4362575901) (lf 1116978479696379932) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 1008893184392560670) (lf 15101305045) (lf 15101305045)) (node (lf 1007723) (lf 918834384642506806) (lf 1007723) (lf 1007723))) (node (node (lf 85837127663780156267462668) (lf 139648916504616) (lf 135247849717772) (lf 85837127663780156267462668)) (node (lf 44535120453701) (lf 1135006072345428020) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 136347495432232) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 1135043453861691456) (lf 3490077) (lf 3490077))) (node (node (lf 7181033515) (lf 1144013269854871604) (lf 891802891542118436) (lf 7181033515)) (node (lf 100948774286038799349235726) (lf 7822131141761518780444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484331) (lf 109956397858860) (lf 16980484331) (lf 16980484331)) (node (lf 3342667) (lf 9298276023513268551766) (lf 3342667) (lf 3342667))) (node (node (lf 65424633258023) (lf 1144026463994478659) (lf 9076689904751377694788) (lf 65424633258023)) (node (lf 53332287348821) (lf 1134992876326469660) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260759) (lf 1144026463994478638) (lf 69826975260759) (lf 69826975260759)) (node (lf 3449251) (lf 91269867634726) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p29082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf4998534183de057a306c631043a45222b2d18d0c1a159296ec0d925b918ce15a8031059a4b5c1d286332326077c89a533f87e24522306c60d231d4cf637c87048c1b14dc15f860d264345e4964c32b05ed1836018932100ca1826964876a899318342648608a6430ad4990463380620b3496b839f2326142c31950d78b5616b48c986650a1617ba2b2d18f231a45fc86b804b231a4ccc02f86df0f821c742b281ef26724cee94d915aa66300fc9985339824e14c40aa53378a724a8a997c39f07720b348bc45658aca4cbc8ad53358176002c03b910ea65f14e4097815e8acb012c999805f0dbe1f0438e86e10eb21dec15b81270a624cbc8ca92ff02aa45240f781f90aca037c8b55333805200c401693328acb46542988127056e3fcc36c86e10dbe200c3ac87c10f9e1dec38e82ed02aa0f3c30080cf09a615942b391910a66167c15884af0d454cce89a917907720af42869331865e0b7a966c12703ee4b34031532f8cbe012c03185350a62049c15b86d90dc21b7c40187590f8216943e7877b0e3a464499685670b56134a996c2b7024e14c40aa82ed03de4cae1e78630a65345fc8c5804b232a4c8c993c77110021b5c98850d7a2fe4a6c8ad8531024e462c02582b700c61b6437086df10061d643e086c30ef61c741768155079e0f540f7914922fe012c15b90d72606443c033800b0106035408b80d0a64b159c8c84d2d9a5a09245585323856e14b41e982eca64300c4165c2cb06a2435a98fc64f0aa54c760fb864d0392090438c531b801a007428b9319876e0b7a323c53b0c8e4bcc8c95317801a00641dd81df01514c5622e8362a62718fc8ca5311a606017a27ac4f50aa54b5e15a850307460b321fcd2d705d90fde1fb845b07f149de02c9276a61f0e641fa530d8b62145c278530b808a443a920c2bd24814c2602380bf00060182983c2030e314c1617e83290aa613e48bc5303805e00ac86b530187aa2cb297fc52d07ba0bb297ec7db00c2089e3e086de844b08941378226a5f7142c3328562a5eb142c33385628073049401c4719824e4bd2376c7190fea1bb297cc3e905f14bde00680cca5eb14940288154a5e716c432e8630a5e30afc17941ed824e02140fb8155017e1c6c3f486f283d307b413381e8a4cf016493352ef87ce0bca976c4d30c0e1f3c40187f2a5d734f471f828b1aa534f6140827b04fa357a22bc4570d721acc69e44579a6a1ab469b40d388ae114415786a2819f034c00c80cea5d3186494f46a5847217ce57e823f15dd17b62f984d90bd909b613682650d491c9e3f68726a5cf148c2a952e582f206820a5c51b02954b8e2d885ea842316c428b85ea841708441058276a5c32a3c545822d151944b6328912ca5bf1d643ee413f824a00d40c3813ea5bb022405446338b6217ba317c62f09c218ca96dc2bd08fe120417047458ffe1d1296cc39b0b754b5e9618062a58b012c96252d583f20552969c01b09e14b4629882eb856e0baa967c12f0a7e13c2966c155259748fc36b52c990061b623ccc7c10f314b1e95f8792a58b0adc175805f25871dc440086d68f431ffc3d047fd856e049c38a877102aa17f417646cf8d9e1ff2960c2b505954afe4008770a57b116423283648e971a143a54711856a13e418a82ca8dcb1b94388474b8b66119a01cc1c509f600e40a0431989f20c642a9424184821c54400874aa577179c34952b9867e11b41aa52b7895e0ac435252b5890a0b3c1b252b38d0612ac31486a2a56303b4153807d02150d762f185d309e10d5e1ab844506b94abe1f192ada4c21c1a34ac48b0d2902b634086930d2a16c428884f0814f029c00880aca55700fc16d46c580161b1436152a780ae4a9a954c6830c1e1a8c22d85baa54f0afc1f8854105f54a9628682d8a54704bc109815ea543092433a529f855e496294ec3bb087d0ef634d859887670ecc1de8466a53704bc29c815ca533147c2aa52978c16130c2a95295836a09da949c48506d119ce2f08672a52300fc1e080a8a51f1a6c5b5528d811203423a6c7e90e994a2e15e812d0082009a944c32b24c50d86289836105c11fc6195927e8fc720043f146cb8d961fc27e8cfd31fa2119a943c51b00820b72387c8030e1d4a160dc8250a50708b455352638a6e49fa381d2630e054a0615f82f4a4ff0afc17b5277857e49da938d2710e0549f61bf927b8da21c2293cc4ab0d4f1a0c35241618d06058429f85430d4d49de2a282f6a4eb150c0af52738112032a938c8110f85027604b809d004d49be24283c4a4db0afc17d478b857e151417d46e58fea1b9239fc8110f151b5636a873e903b1fd440e526b8d021a52934c8030ed5499e2a2815ea4cb1f0c3d4c8110f511e3e37c87c48da31b443c7472590121c92931c81110091ebe3e587aea4c31b3c3d6525f8f5e1f2c3a3525d89160daa92dc73b0ffe1bea92cc6830d41495e3b588030fa94956098813304ed494e14c9242a4a31d7437cc8090df1493e3ae873990121ce2926c2c10586119a925c403072e0eba924c2bf0a7a491e02b82f6a48b03ac23e80faa48706a410352418a2e0b7a91fc8010e291d9636a87648e671b54399472f8fda1cba395c8110e5548f61cc83c6900f2024403523b8eb648e640887028e171f2c385480f9022203a369c6d30dfd48de075847104fe03ea91ac34306c5) (ReplayFast.packedGroup 6 0x1dbe8bf864922b646348b581692666014c3a78535232a1c5c031474fa2fe4634032830522f2143417e85628e2f1c5440086d700b51b0e187907c8c934a6c8c6464187724cc2319c8110e9e098a0abc6f30fd21b72032d18d00ca010c361805900ae456c8a4907d25a2055c31b866b0cc2199c8c591952326080c29783d70b5a182c3fb87fb0fd21d6436e86f52675055e968910f20fa015c8a4805922b614dc021801d1d26462c30091790c920bc40ab919504060f5c2d291910c821a6c757929f1f01055e15a85a7231e13fc319876f0ed6200c3e087170fca1f4c0ab46499fe6158c97a85092326463c324868b07463c9478a84870d1d3a4e29b832d25f616948c9919125de465410186390d363a4c94f8f26a5a3015c02c907d0086456c8b5914925aa14ac96852d582d24b32361d18d00ca443c02186c30ee2200436b932b20f91b0e361917e8de316c43154077805a021403b805c8d874b4405ec52906f60baa03bc6d710021bc437087590ef61b6440186c3056e0bb405e82e9099a01dc00552d18b4a4642032c06520f94a3e09792668fd7018c2d6860b0fd61c7a1e6c61f04490f261e484530799435e15e82de8ffb200437844c7898e12fc3fcc1f702a91a861dc83bb21ae45e2316c3eb042e033a2ccc0db042e09522b2c0d724e514b67f992b70c5d018e0938062859707e40fb933f2329055e09385a5232214ac0cb85670d42055c2cc81ef0d3218b2107c537057e0cb497c415f80c200b489a4065a31a083c3fe80650aca13f48c9866725a10196032860125b901960af856500ca456c0b4916b22fe169c8ca804909e6130c25f8ff3231e13f427f919322f20b2c270832f23164c8c1e987790ee21f0440087f90dae14b48ca804903de080c8a4805d005a44d40ef80d904a514b68c586410c150cbe15e832f076e17bc95285e905221a52165c5630b4a0cbc8c8918b0d36190499183d30ef20b2c303415f8aca01948ad816922d6012427984c5097e14d42d38563231e13f427f919322f20cbc195918b22fe4a3c97983cf05da093c3b881df100244d436b802d00b901962b284f3025e14e40af856303de4b548ca806522d64a8c8a4852d25bb45e427f87fc8a5b0cbc195918b0a5a45fa96ac539025e15940af821525a301948b552c98e2a200436b8000a1af140c8c9435f86be119a2b2c5650ffb169c8c7460d8c1e13c22b2c5650c6e131c26184bf09fa13fc8c991790cca196433382bd231646548b580010dc21b7c3ac87c10ef61fec38e860d22fe0cac3fe915b00924b523fec12f0a720be41e793410c15183602593228acb169c8c784ff22f20af42b28537259115968c784ff22f2131425f917f0096159429c853522b646549949333065e017c37086d70eb220043bd87fd25fe452406e8b308acb012c8c784ff22f213f48c984f3098a12fc2b2918b26221b843ac877b264646542d884c5097e1b8436f87590f821dec38e82ed265a0f3c1ea860d22b5159602582bd26660cbc1db805f05be4a9437080130eb21dec17683cf088210ec240836906864c348ca92ff01ba4522107d18d041e1592296c52d25a11fae3ac87fa841f169c10746cb8ee2200436b932a8b93200c3e784d285971f043fc420fa31e083c15f8537059618dc86b91950fd6456c0b4916b0cd6199c8c591930b5a1a2c990803107464b5c2e486cb0edd435e29b82bf0cc245ac0b4915b025e057c30f82fa8597083c30091790fd6456c0248031056a0b2c8c747eb841e14dc26446018a6e0cac28685628597017436c88030ed60b2a1d3c60900b9083e8c7917f056e083c31b83a70a3a14e4299853522b646448ca812702d2159c8b5866b0cce462c8c983d30d3616b497643a78c6e012c3f5918b0c0245ac3308667268e46548c9915b0a5a4c8c1e985ad0d161dcc3bc88030f821fbc3fc85c90b96182c1cf83a3074e06e41019179226a452401f92dc8fd719ac8b5860182d2456c264c12f02b9083e8bf918f00ca45ac9a3915b041e138426a85330a6a46442b384c88bff065c88741d98b5a464c7f9832f076e435c2f492a503b21a52264d1950a62049c02582b70992462c99187730ee2200c40087cf0dae134c02e85ad006200b48c99179226a17de1e081df0bdd13268ca8531024e012c15b933300ba1b6437088030eb21f3c3bd84d305da4bfc30085ff0bee452406f8b11253e2daa107d18f041e462c9a3915b0a62012c992919526460f4c3bc87c10fd61fe42d291910c82159c34d84c9029e1662992d34722b614c4947812700964c94995d30300b94c9615b86d90dc2200c3ac87cf0ef61a8499582eca51f07bc02592d12292085c8ca93230ee2200436b805d005a44d406c85a523224a7c320928ea5a3012c15b83d5268a0bb2107d18f26664d1c8ad8531024e012c15b805d0db21b8436b88030eb220043e7876b0d861dec37892d105da0f3c10786a10c62465497f914901be0952350c5ab09a61694992420f824e07bc997914901be085c10791951fe6169435091910d36159c5b585f709a54cbe1e79335010a44d4072932f08820cbc1659178a68f012c15b812f0a724a8c0af914903de08548ca92ff07ba4d163b8877710021fa436b86f32677017400180be80cb05a499d40638a5e4b52000c063000201929a1c21502bd4a3606c928c8acb46342d38564a663)) (q (ReplayFast.packedGroup 6 0x456c29280490c5e1fe48ca85410fe51fe683e80492592018a3f9c00323161dac8bc86c30b96035c415476b80624bf418c462fa0fa191c8ad80490006149409382f70d42015c15f815f231645ac32a913503b21b8436f87590f821f7438e831902aa018c8bc81ef232a150431780231056045c06a46a1a0fa45ac0019149008e191c3f9462d87ae18b2323c06505ed18be37087590fba172e001855309ea13dc8c79193261a15ac1fcd29923210bde0af918b20fa45ac00186550a9245fc19c804b05ee452455685ab03b2035c89a42f7a2fe057c8c583d507f1057e83e800305ee057c1e783e707d246548a480470c5e080c8c685ca840707bc101928f22b518be001815f05ee0f9c989462d8c8a07ec75785cb8a423c520afc2f720fa172c3a785cb05ee41f40018e9322921dac316862f232a14840af805701be000c94681ef0426456c09381550e3e1d643ee8553260a13dc35091930cd21102317c62d05ee3a4c8a480570b9641f40018541042e4bcc951928d2326456c89a84f70a4a00b42a9925724cd18b600193130c6e3a4c8a485cb1fe618b410b862f0c8e4ada3b5c2f71d26452402b85cb01be0afc83e80030db21b8436f87f910061d643e0915b0ed61f7438e81270a4a05540f7928d01a244d4008802d24ce465431f8553260a13cc27b84f923264c648bc526780ae4a3489a80030a821ba49798329232645e427b83a9059b0ad416647e58cd21f92749d2d50b960bdc00186e10dbe1d643e087dd0e3a1fe48ad81270a4a4c1c0a98719232a07bc2a092f3232613dc2a9864725a11fe617b87ef825e194602c815d8a8a05722e5d07d261645ac2e5931120f9172e83e930b05ee0afc00186e10dbe1d643e087dd0e3a172c02b8651232a14843228063260a456c2a282f88ca3000c2a086e90ca24c14292821d22b51f5609381548b971b7c3e0871d0dc21d643ee82f7057e000c8a486510f16456c02c85450b960be48ca852126091e2e09385250ff1172e3c582f7a0fa000c8bf82b70a46012c93382f687f3000c29182b720fa012c1fc45ab8006148c296c6e10eb249d217bc2f722fe41f4025929085ef0bdc31f919485ef45fc74980030cc60bdc06f82170a5a14ec323863125e616ac8c984f725ce1f5440187ef0b46463c34592850b9514b6749862d0cc6085c29642f7a2fe3a4c8a492cd22b60bdc96ac00120f90bde0938e9320fa012c00185230dc21b7c3ac87c10fba1c7438c815303de4b4429d864725e60bdc97352d18bfe4642323c64700054b360979297842a150c0ad5291a31a000c29192758fba1552749d16b20fa3a4c00185230fba19442aa5267879e491e99382eca31b1d643709310843b0154097821d24e93c563ee87fb252d18e60018325025e499c38a81ef0c724524757c7590dc21bd49844e938eb21b8400046438c9e000a31cc7fb0fba000c0f78215232a1484321929682af011c0ec81570c7134b618c855322f213dc8c981df25211c56097871499db000c0979267042a465432183d71a591e2e2a082bf0f151fce8ad852525991fae1ea82ec8fcf015c17c47df857e000c556831d22f20ee401f82df09aa0bca3e8c05705e91f3e8b582bf000645243d682f90a8215148ca82250c8a07ec67647ad8006016498d915b263a464a3a7c0490e9e04bc8ad478b80b20bea3b7c44f0f5a1ffc3dd463f8c7e000a3a7c049008e456c8a487158426499a328c65100051b0e3ed87c10dbe00022fbc5b10a2e17da2b3c54326850bde27b919283b300b402f406580b21e2a004c6e125be1542003d2df0dc1000e0ec806505fa463429b82bf0e2a000c8c685670cc2465417b82030a5e014433391930b5a18dc335918b07ae182c3fd87590dea02fc00485a50b4e46448c784fd000d18e604280be8acf41f417b8127000646340ec8537057e019417e92f50c02158c8c9917909e614242d282b50636463c8c8918b0a56159c97791950b5a1a6c31c86c325d9083e02b820e8e2b491c8a446e9857e015c1f882f88d870f3c17942f7a31a076429b82bf00ca0bf417b915a8b2f12141e34003a2d641f40ec86c300ae45242cb915b03ee05a40248127231a14dc15f806505fa16948c8852b02aa1c5438d88010fd21b5c37982f3079e02fc001805a8c7b05a4024852f0c7a1faa361c1d900ca0bf4931918c8b2f46340ec8537057e019417e82f780b20bda003c5270ace182c3f987fb10061d643e786f509a6001c05f41d9a0fa07642cb8043001a00748bf806505fa46341878305231645e4335865f0cca143432082df22d646548c9913503d210c420b81c904822be48ad83dd00aa45220ecd07d0b2e010c8bf806505fa46341878305231645e498d8641232644d43a785390a6a456c8ca824103b245aa120c1c90c7a0902324c8030fbd165e8bf8065231a165c324866b0d8519268bf80650d86165c31b917f231a197c332907d232646548b58065231a012c18291790c8244d40e482410c92456a120c16903f209040314597a2fe01943b786c300ca07648bc830520f90cbe40086e883b3463403282fd0b4a46442d3918f0ace14a415b8ff3057a14342b184e10a7214d4197915b232a464c093869b03b213f431c92ed09a60b943e885970fea1f9a316c0df0c591dbe8bf80650ede1b0e361918a8edf1dbc83e47e5876e1102320c50d0c81) (ReplayFast.packedGroup 6 0x1bbc043400b8d8e002a280c6c9001513d6366800a80a714c4029837305d5130e29e92f0817b013c05e43f980a64ce20a5c12d02950fbe34292d8827f140409f426d895209b21f6c6810d290f9e25192b0807305c401c43db857a4aaa1b0c2bd25490d7e02a92a286331a142dd41818262060217dc6830d3d0be634186a282b704bc0ad410181de04020a4c12d029105160968144828f04b40a34159825e056216dc2bd05b50b8615e82e085ef1a1c2b942f58d021a4a179c6810d210b7e340868e85bb0afc17c41b7826606da0a1c12d02850446078811085b31a0434b42cb857a0b72120c2bd05b1080e2a086e883f7015499b41ed855e4aca0ecc683256d057615e9286817f14f493f40778dfe098c3e5875680071d6438f4001800641f4000817522d601dc025874f22fd020e097815c80ef000c83e800102da456c0978651000645fc29182b720fa0c4403b83cf0d960bb203bc00320fa00040b6915b025e05d48b58077042601540ac4077800641f48bf8311000205d48b58549229201dc89a80bf0006452403b913520fa00040ba916b0106039498b919309ee45fc1888523056e05b48ad92cd232a4bfc31d87790f821f6c2a64083a29201dc89a800320fa45fc188800102ea45ac2a48083017f462c19c80e12601020e83e8003000205d48b58077226a03948bf82b7062205b48ad8061232a4bfc3bb87e90de60f740978549165a0cd41dc803f02b207bc05f80830152091c31f8b5c80ef000c83e917f000205b48ad812f02ea45ac03b9297232901de001907d221e0c441ee807682af1dc440086d700b901860978566800341f4001800105fa0c74188832522f245fc8c582bd00c2010c024804722b645242a292f880c341f40018001063a45e415e832523160c448bf82fd00c20ee401f82df09e6135428b919305e60f3c1f383e9232a452429082030c7616b430587f70fd21f642a7406180c241f40018001063a45e415e832523160c448bf82fd02ae037c1f480570e2a0be48ad851d0a8246540ec871f0eb21f743f2919309ee18ec2a741d9857a015c17c853d2322049c28e85ff02a5055e83e9135005a000c000832523160c448bf82fd229202140ab83cf07ce465410180bf0de61fa438d871924ee456a0abc00320fa0004192918b062245fc18e917905fa055c8ca81d900b2456c38b930683b3000c83e8001062245fc17e831d22f20af417a4157857a15049774061a0fa000c000831d22f20af4192918b062245fc17e8061077200fc16f84d502ae45241f487e682af41f40018001063a45e415e8325231601841dc82fd007e0b7c28b919309aa0c448bf916b02ae0f3c1f3919503f618f48ad815f80b249fa0abd07d00060004192918b00c20bf4188917f01c61f7a030c00105fa41f4001831d22f20c448bf832523160af403083e90fa101868b5907d226a000417e8003063a45e4188917f064a462c0309149010a055c1e783e7232a14840fd80bf0de61bd43f487590fb21fec30584c30a9d055e00082fd000641f4188917f22d644d418e9179064a462c8a487ad057a0be428e85410a8a4654112915b03f609040f687cf15520f641ed8437086233ac674846b096e0eac0aac7c501b320243cf4061857a000c32686452326465498d83e70a820be2000d07d02ae456c024800302ae456c29280d9057e00040af918b20fa190c0ec913500c245241f683ef05ee000c17d831880c3076489a907d02be462c0aa815722b6190c00185250ed645e4165855309ee464c98180610dbe1f0438e9307232a19742fb41d9a0fa057c8c5815722b6190c00185250a5a07620abc0d902aa00041e7815f231618e483e4155a0fa4c2c8b580d9057e057c8c5907d00061954000815502ae0fb41f883ef232a14843b582f7a2f20bdc17dc7db0f821b7c98842f7807e000c7f98ff10aa613d427984f7231e464c1e082e106c20d7a0abc0010006057c8c5916b0caa036483e91490c5a46540ab8541057e0b2c17b84bf0aad0bde001876b0b9645e2165c6c320f9055e8b5812f22b60b2c47b861f11c905568b580d902be462c83e80030caa000489a81d90dc21d643ee815507e24654290855482ab00041e7907d22d6000c89a81d90dbe1f0438e80d922921e2c0ab915b03de4a3a06cd07d000600041e7917f056e148c02592468003057c8c5907d00060bdc32380010b56465429082fb01b202241fc80570e2a4a348ad81ef024e01240aa871f0eb21f7469643f9800616ac8ca815f231615248bf833907a6342217dc5ab232a000417b815f231641f489a862f22fe1c548ad8049000241f40af918b0b56465489a862f22fe015c15f80030c8e076437087590fba0bec29e83f88c5f012c99192c303b116ae000864705ee41f410b85ab226a4a340218057252245fa2d5c2f70002085c323907d000616ac8bf854100ae4bcc951919322b613dc29280490aa6001c0ec45ab809616ac0ec4001a2920bdc350915b0c8e41f40af918b008e18bc000477ba4a20aca317c0030a4a1b8436f87590f821f7438e8553260e13dc8ca862f23251a860af918b05ee000c2a48ced22fe0ce41ea8d088c8f057c321918a8c5f000c317915b0a4a1b8436f87590f821dec38e871903de4bcc2a0917f056e1faa317c543042a4bca17bc15f231641f4001916b0caa0bdc15f86a10c8e))) (q (q (ReplayFast.packedGroup 6 0x43140b48045005a016c36b923f0faa488c11387db064608d42ab40bba4461b9c8fa90c5228a00b40a991cf02d244c4022805b0db249a436f910480a31b5c3fe923f0db2049c02881f7010a132c0a886a1017519363268655246648a41db832921ad1b9e8a28571245e054c8e78525218a05b40169131008a1f3c02f82270fb61b9c90785510f6f13cc27d84f7234a48cc02087d88f2f497c1f14743a4321c8602992228ae3169401d44cd807a1b6a1ddd0c500620e7c1dd879705990ba601e851903c20522106c7ab07bd082628d804105c1002627d800882a700ec29f90c5209e412c0a984c902b6005c00685a5245e05d40b991f5234a083410487b702bf09dc2b8818080ff0bac174807f099a1c820a9c03b02a616949174153807614fc89890c502a61d0c17e831102be48623a1d0c50aaa44120a9c03b0a7e431489880450dae4afc264805924320c4429182eb06e6488a041c4e709ae17ba01dc0830fa2441401d90c50fb6089c2aa9130810748c401d87d102a648bc04191a509f6147c2a845558056011402f40838aaa48a43de82270fb61f44882923102a648bc28f803b218a1b9c2a8920f09e613dc91180412466020c1db92190e86435a2aac7bd044e1f6c3e8923102a648bc28f803b0dce15442aa920f09e613dc32a804124661f648fa47bda18a1ef43e890c5220a00ac01d805e8fb307740a447d38056147c004c00900bd1f460a9922f0f9f43143e5c32324451efe01f87008f5b0d6431c85728f174a2490746db8a1e076c0a44601838e1f3a0a9d0c5220a00ac3df92230076054c914832100be1b6c2e59231096a0e441ba913082a700ec3e5878b220a43149118153234a00ac3df8641228a1eb4300830b23ea48640e2853700b64bec36c92330e1e1f3e28281248f5b00ec3e5878b0c824514911850d220a43140a991a500561eb490c85370ac64bec8fa81e9038a336a3c5d223220a43149078367062e1e2a3e5c153234a488c17e90c5220a00ac3df803b2462017c36c92690f9e1f2c90747cf8a0e1bca3e5c32b243214a629480838056020a3e4c34305ed054e2878147001a054c94d91ce8f8306bc1114153a46214ac88287bf00761f0436b923f02a6065c89847bb8f7643123e0d0c50056016a3dfd0c50f7b011489847b98a6e0cac97a47ad807648c4862852901070dc4962403ba4621eb4041922f0f7200ec88247b9801a004400790c50f7a43149458601234a05bc8fa4797863648a201dc083245e00a400690c52536473c0b291a5008200f4907914500761e5c90c479f81b6093201dd0c5009200ec02e45638a6e19ac196856280771b64934926324460cb41a6803b2451020e00690c502e64694020920f220a0c74041879f2431020e862816d0106473a3d6d231218a44143d687b9245e05b418891cf0fde48623dcd0c50c0247d40b491cf253601643dc4601a18a1efc914866b0c021ee63dc92188f7f431419092228c03431430087bda41e1eee18b92228f730c2c91147ada18a1e7c90c87ad245e05b43f791ce8f6f075c0a147ada18a1eb48d28165239e016494d47ad8a1e051a3d2c34d24450b2e19582ca8f3f43143cbd2230a52012c015837102ae0baa3c9c04502ae02f23c5c34d1a09014602881f70fa91e1e3d085aa8f0b11441fa4783813e48f21d2c3a505991dfe28d81468e9f04948d2474385fa0ca4373920e8e3b14940b6815286db1d0c103436786ce11541b6403b80761d3a1eec71d07aa0f72376c6ed0dbd02ee04280ba8efb173427847798ca203f2377c037069a1bba3bbc7270a411dc62a487c48ddf0e343ca879324d24afc377476d8a8613223b5c1b507dd1d9e96382ea8eb30f0417047178e2e451a3abc5cb07191d5608187538962048a388c34b0e211d46388870d07191d3e1d282c88e93120425e4741855e09da39dc48305bd1cd625a80008e4302cc36246df806e1b7a38fc26504510f761ee919a8e3b452c1e9914c8e37116c25e46f18a6a1964378471787aa0f5c8c4470d8b961db22abc557097e1552380c3c124811bfe25781108deb12a425e46f3869a4b02377d2c1097e0baa376d2570dcd1b363669183062a45da374c52305d51b9e27c85508dc714f416e46e1a58e0e4236fc34d0e211b3618482ff22f51b2e28982ca8d930dcc1b891168d8f020437681528d471a8c8c08309232d1b0e29f84c88d470c7c18391828d4301d43624161825e0582263c051098d1a7e15e930c8d3b0adc97f46978d024aea346c387257103ee07580fa820b03b4082410b81da042a0a0c6790d190496092814081fb03ac07e40ff81d603fa07cc0eb01f10b2615a82c88d2b08b4929410d81da0432084c0ed0211041e076810682a3049c0a842ed856e0bb20a9c12702a51a4e33d869c85d30adc17446918ece1d22347c7670e1919463b387008c8f1f2c3e446458f961e92321c7cb0f0d13d63ac84f48c7f1d64373463d8eb21b82280c7c10a0118e63f687848c5f1fb43be462d8fda1c82043c7ff010d182e3ff873a8a9320242a4451d901214722ffc8090f05159e40885668bef20443a041ad8fd206b22e5c7f50f2d16ee40186e289a71f4c269444f8f7e113a2d5c7bb089d15ce3de844e8acf1edc22745498f72113a1a0c77f0681098e3ab82628a5b1d4c13145218eaa098a28ec75104c506b639a81ac810f) (ReplayFast.packedGroup 6 0x3a4e39387609a5b117c23180590a8a1c54936927f065201841fa4d0988ca117c22c84631f923f441b88fc49a0b19a417a4ced8f8612da596c61707e50b2612480c70c3e088a048d2690d8a02441644aad8b9a0c62372c6e500e52396472831d0646405a472cf9b062a3e5a408c56b259d20262ec82f49007137c2c648019f2e01047c847ff8ffe0d3c1a58fac8fff3ebc1a890168d2f121c148869683bb07740a247fd80de03f23fcc5810b0e13c20c8c38708da01bc07e819106b11fde289851107851fd6149848f0f7649ac2e687e88fe71d143af46878d0e1fb62b784668fd70af4160836286b311b41ac47e98b0a15fc27845d58baa179427847e78926125c77b47e589c213542f747df86760ccc29b926c8ab7156c17783308fbb1efc08047d188c211741fa47cfa40642cc18292128f970bfc18b90988f7b12242ec87bb85260bd2300c48f0c011ede13e864a8f4b420c8ce816d22c1112e27385f08693112c1a483ac8f23185c25582f88f1716241b1474f872e159a3a6c07d0b2a06823a1c54302b51cce22983f48e4305e40a7819c8e1f182c0e74701850604dc11e81d48dcf14540a346dd851207842e38651101a19021f4c07d07d11b6e319872303151b562ed81e48d9719540d046a18a2a0512335c61905f1195638587308c9b053c0cd464b82f20632320c57708f20502300c29324d50d6619f83588ae30e5c20183e28aa7176c17a4521835e079a286c45d06d1141e28990d689ef074436a87a6898f0cfc1a943f9813e0f1a1f4c2a3093e02e42fe810d040e0f663a28706878314fc0ad43bf8ca21e9a1ddc4a300fa04321dac14f04090e0619f8380874b027c0f343a1a4f60e02176c1a9029e148416dc72f03390b362a092f0859701f4251867b0b2a0e043c687910da215243478815021a0f643494243894602e4172927d021908963d083aa831f07040c741e1850611cc03781c3812a03fa0cac53902b5064631c86fc82a314640a2410f878e0f0c01f86ca81cb02bc2fa822281af143c0a240bb828a050c26a800d099102260d0872f0a41021e15884af05f1017e25482f880731ccc227402d8da215ca003d0c502a6473c016800702ca00e401e91a4800f00b404380e1010e03948629131008a001c907803100be089c3ed86d7247e054c8e780890faa07bc05d922f09f2154c31b8251010e03948629131008a001c907803100be1b64387802d0372076c3a740bb82a6473c8629131008a0394003920f0062017c36b923f01121f540f780870db21c3c934802d099a02ec8d282530a0e06e409240bba18a00c4335866724524b5c919408982a6473c29280ba810f03948629131008a001c907803100be1b5c91f86d90e1e49a415a802d011a054c8e78127209241348fa810f011207bc112822103661f541fc815101ae02bc0d381af097e149490c8191032a0b34917839f041e02a4914803d074244148d28067024a070c043408985b60ed4165802d011203948629131008a001c907803100be1b6493482ed2432015c06883e924524b5c919824303c20eec08a80a685db03948629131008a001c907803100be1b5c0a991cf257e1c8216dd1f501ca43148988045000e483c018805f0dae48fc36c926902a60e948e7410f876a47d407290c522620114003920f0062017c36b923f0db249a40a991cf021e07bc3ea84bf05b5043e1769157021e0b2a176c0e5218a44c40228007241e00c402f86d7247e1b64934815305da473a1dad1f501ca43148988045000e483c018805f0dae48fc36c926902a6473c06b83a5a2ae0bb626382dba5821e9488240d781ae00b2165c02d011203948629131008a001c907803100be1b5c95f8153239e032c0678057079e486429882ec83c3090c07290c522620114003920f0062017c36c870f005a06e40f04243800e483c016850705d24692043c52d010e1b120f0c12503c24692072c0070f76483a003c0072209016e3198723031900e60168153239e43140b2816902da46948fa86db245d001e016803f02a6473c89890c5007248bc0b6852500b61c0491984f701ca48a4192864b0aaa001c2a940e5807248bc016803f00b61c0491984f702a6473c862816d2262019c01580450772435c16d851b068e469407286d90f96017a072d0c5005616ec38780710c02049407b91f503720394053405b82a6473c8628039245e05b489882fd0aaa1b5c95f805b24520ca43a1405b82a6473c8628039245e1494898816d05fa155436b923f008a1f5411387db0486016c8fa424382a6473c29290c502da00b401f81f70caa455c2a9808909f613dc8d2923303c20f0406b80a880b7054c8e790c5226200e4917852502da155411387db0f6e4c7a01cc02d0c8248a4862803924320c3c898802b02a6473c022922302ae014a01dc63d00b900e6286802d0c8200ec299803f0656435c1da803908ba498c978805180ae0fd201cc02d0a1a00fc19590d7077e0da4165402d82a6473c8629131008a451401686e723ea05a402d86d900a249a48ab8039097e14c42929219245e015c10792290f1600b418d83a4807300e405dc571245d00e60a991cf0dce47d48629131008a4514016816900b61b5c36e874d257e1b643878039234a02ec90780410a36488c191805324321a84326824303720522350d131228a1b9c8fa8153239e)) (q (ReplayFast.packedGroup 6 0xa6c321469d8d6e34ca321c2991ba5190605c81048c7b48ec159461d803e03422dbc5b709e10d8e16783628c1b188c27845578d6e39c22a6c49f0215151635b8f868a7302e424f81088a5f11841b1452981420402281c09f079112fe309861d09e11196321872888c71cac3ad42438546090a22fc2ff0ddd0d26222834883230a240c842e98a2e0ba21acc38706b10fe6245878a835b04ac0d6434185720d021afc28906bd07c614881f083b70a340ed41dd8a3207721f8c28b0c8101c628b8070808301043bf43a7891e1eea0a5c04102950d7e23d87fc865f11ec3bd87fc865b184c30e87f8865312a415782f885d3090424687dc841f4abc0844203867e11cc22741fb8bc20fe20f8c5db05e5076e23e80fc82af185c33841539d921ad4763414989460be417d82970b1e0e8408541278c2a1832083c2b1095e076417c859d0c19035615886fe817b0a640bc82b304c607c40cd40918a222042040c4a324fa041a038c03f0eb1018e1bd902080c30074969405d86e64b12014c0070b4e00a2022c0410dcd00a6003803b005201c47ce8f9302d63e52014c0610dce0104014800d007a04d401d86c30b4e018c02e8045201205d4818405da02205d4820404580ba0dd4022405d9f9a05d47e0404588ca11641b280ef008a02047d990191fb6019c1a682b5062e278c5f6805d01221b62040c1751f56401c1a684f9074d018e0148f9b10023e3c7c68fa1069a0dd47ce88e50ea1018601d80611f2a018c2d38f9c80c300ec03085a701a901862d3806080ff02f403f8f9c80e301c404040d5a01605cc7f5406182ea018205ec0bd200205947fa40bd82da05cc7f24081a01605b47fd407f9f26059c7c8407182ea05a4800406382e205d47c840619f3a05bc7fa4059814a07aa029cfff02ce40c2003c007206500261db85ee800f3ed47e78f9f000e00ac022806708ca11641b48061201e014c8228375001249a42dd806300b205d481f807f20360ad41a6831713c64b0403885030122411c1748fde80ff057417e832b0f2640aa02cc46508b20da407980f51a220d3480d815d25160bf402c85292055018e0778ff702de34445c7806f1989014e003802b00ce014c02286c30fde01548158fe1056e0dcc02e86d90dae4afc197807e80c3001c01580631fee02f4003802b008a41146a2903f01aa07ec29c845f08c60164030927f24da0cb41fa4063800e0204934802b08ca11641b4845f08c602f482280d50e2a018c02c85452036018493f926d0dbe0fd4196903e81ab40ac1858792817b0114029853f06be1fbc9668fe12056054c0ab869c810301143b98009208a014c29f835f0fde4b347f0902b0d3a054a004c7730fde40ac18580bc800f00ac022806708ca11641b49003024e001c7f0800902d215340b2900f1fee13347ef8557010a035436286eb0b4a02041ba904481ab0adc15a902b00c6406a004d003008a019c363904500a61554965800880a70c8c06a400980ce011480186c7208a001c7f085550db21b5c93492bf00a640ac004871901ab169481f40098056119422c836903ee403c2d2903f0dbe406c03180091fed018e22c846302ba010428d820906521f640a481db078d001e801802b008a18f403185550db21b5c93492bf00a640ac06a923f0faa07bc00340d5897e1494297903f2096080c19586f32035018e1858323064240ac81f820f2075001e36b92bf008a03cc07880532056015c06a80cb07e2001c03180db201d1b1e0cb852b06ea1b1a31ed00302d21534807863d0aae036c56f4557832e155a31ec3750aaf169482243a7862e0e9c960400982ca0c8c29280088a9b400c0b6903e8a3f1c3496043918a9a495c36f42eb88be066613986a6832734241ba8373205900ee2d1827308be1a9c2d384650aea03bc22c846319a200ec7c78fc91fa23f34191851f03263efc96687ef1faa34247e2869b1afe012c1758c010eea01bc3ab41938a3e0c8c024816d1a8a1f4c3768fbd09e634b47e1403b8b4609cc22f86a70b4e03c401d819306ea0dcc7d09041205a011419187ef200a05b42aa86d7044e48fc3ed871d0aae01f461686b11845064e139845f0d4e03bc7cd903520620dec81087ef1ffe05b40cb8b8b199a335c65f806f0d5a333c2c48cd48077168c139845f0d4e169c2ba822b174a00ec7cd90352062065c0cc81931ffe4b3481c869b1a423654772817304fa37ca01dc5a30b4e03bc078803b1f424104191863d072212c425a812301ce40f231ec3230f2a1e6c934863d0dbe155480e81730a263fe4696c041028d00ee2d185a704e6117c3538ba501de065c01d8f9d20024b34821869b1b2a3b94600806f1e66162495e8f6b1a5a1ae4813838f06163a4a01dc22b0b4609cc22f86a7174a064c0cc819701de00ec7c992cd1f461a6c6ca8ee5180201bc7998589257a3dac69686b91f320e3c1848e93a58e02f201dc57501de011401583231a8a35fc749838d00761e6a749c06f1d2609f45ec4d7f88be11646b88d951afe1ac43598d911b1e10cc25e4e9380de062c7578bd89c171d741594df385663a4c0c54d45864613ec0b987d2974b03bc6a28ba51bbe382c0378df30b121ab47044cd184e6117c353822b01de3e347d28faf1f6e3ecc1ba8f150d363ee49668fa902da065c6684f159b2a382c7728c010512192c0cc8eaf8566) (ReplayFast.packedGroup 6 0x427a840d16f22be05a48405157a2ae456c0b381732119456e83f816d22b9455e8cb90b902ca470a8a6cb5d07fe2d528a2d1451de6102c773514b81ce0f128a4c27d050224aa8a3c46f08da3b5a1dac2a10769451620383ff1dd514660f385b1019b1464066513589260f7a30ec0170c3944c627684e30c6144b680585dda67a14e200cc019001a02aa2e7c5cf0bb9449e27684db0bdd12b624384aca24b0a7c14e8cb6a21f14e4734500782f20672800c0410d420d9a7bac48706ba0bd2732c095200e402a38cc5c5208d194e0d4904c8c9f1c6458741b383663dd473941b38b8639920afc15f224e193c892415f8ca644b200fc01f0366057a405d00119d6337c1168cfc84370ac407786830526202a068c2b1199e1e44068408b8436022a3f9c2990fe516de92685b708cd404611c823d1df13abe757817520214416884912702e63aba0dbc5d705e5022e04585b9036d43160d483d985460f620e1c28508ee070a847c0eb01da2e0a1e1c487078506261cb8548812703ac049818901fd39962e08e64a113054435082f2a0fb06a482350798c220e741f9504f8b7a19b2826c17905061472825c28702810706392851d0382062a7e0c7050e12147439781a71f82066a824c22d0c791fce11687f2a08f0a1478a900a9f93097c0d38fc9033540e630b9038842308441e34f758b8a3dd2818c1a90e1d40b68168e3b206238b2816d047206240b2823cef904623a1a822c1b50441073e0d481cea0871ab465a5005835208b480250418df2402a81fd251201540f6212861f0ce93f967f28a48a007400c739503b9fc22932404c48710113c5604a8f14a073105c98750338b120b7a818c22d046a39c2816c23b1d651c3e387852ca0571ac473a50278d623aca2c5c48b0b15408611d8f60a03b127c7be50098bb240222c5c58b0efb175c16f458389160fb417a85830b161df23bbc6b1182906ee2ec81ba895b176416f41bd855a12b20c4c1c5037a1ddc0c440938506024a80dc5391819406621883c2a02f0f9c6c745578aae38ea0ddc4310ced024e37b86fd0c661c9c12f81bb0311023e047809309e93e3e14e82b2834706d42e783ee833f068c12d819e879b187c06383cd0fde3e3a808c16f22253fae7f5846125691fce3f98694a01f0ed43f9c7f30565402e1428477012a03ea29cc2a30a7140262188670a00f1bec30581cc87b302e424f820707b20422802c2b3249e073a801ce750d5a38ea800d0011c5a08e47435001845e08cc71d4f15a4b607422eec5dd09e1076e23e828d1e2a076a7ffd33d06bd3fee13e818a9ff309f40c645718bfa15c27fbc5db1f6d3fd625282ab02113fce21c833a881b2d8c5a9840d165d1dce3b98b2089cf139c26f86309fe310541cc8feb859e49ba7f2c9af0d5a293a7f0c9b30d5a294a5c7c439171d3f7e1cc8415090a0b3c1e14fdb890a3ef25d2c2910aa515162a28ba4901749544054fd58d622d9a405c48f01de1804405856b03b137ce05780d48d8f1b1c6bb4ba59f122e9477d45459be615127e8c6ad16cd3f3e0a78fa49f9b0f9c76f4fc9829a087a3fec2ad0ff912264f889f5004d02862f08489014104d62de81348cd70abc335451983c614640f345458a8a3bf26f9c6ad1be53f166bb8fc39b561ab46d640a181423ef228ac1e50a2a1bfa40bc8170d251e4e3c9818c9f8305341104fbf82f206227dec41724793ee630c82229f6f10e42b086769f6b1ac46d44fb39c423eb63588e1c895b12b406481109f571e4c0c44f158ca23c527d4c2a7055232da7d2c65503353e8e288850b0b513e86844907902e2423a7cfc0eb00ed3e762ce9258998b166c6624f9b8e4e06227ccc4af24993e5e2fe820f872e127c1074f9582ca4392405c681010e0764257853b101515f62be8b209f270a349224f91873a18442e8870c9f1f10941fb4f8d860642aa78ac80d02813abe82f906302e241a2749c42500a935166a286929be71aa477c4d7f8b4a07626a2c5951dbd34b60d78619044134462c786a699a30f043a19258999f186404347fd8c3e03241114529891214a202ac743251e056402a83f682c312bc15881608ea31ff475a457d8ea22d8a2bdc291100113062be84c10af533162c087c8997f163c2d44c2d8bc2027c0f44bed8a7618d25d2c6b11f092e3e2b0833893c7186406982f49313163c97448e58bb60e9a408c5750319041e0ec859b020d11262b68180820b0414224810a901749340564135826a0792400c58907d91ff669a814f1c3d1f7605783e48fb3202c1f847d3846626223ddc4510a19041607692390e56041431947b7a47604221f5c3eb087d1e6e3db87938e4e1bf23acc7930eb234ca3c9c23f04663aca2f4c055099103362f481e680c30abc0d785610dde4ba430c86cb0cea07b42cd859d010e0884111843900c24b3c01280cc8eff17a40f447738ee62d8a3bac04103c51dce11a8b0e8eb308d46754363890a0d8a3abc2cf06cd1d4611f8ab28e3b1adc7a3416182c20154088471996b602e454d471584ea09a40f2470d83620c6237fc1e503ce00f40a346f39246249c27846ef8362174495446ed88f211f45f846e78dce0b82375c98d046623d2365c5df0cdd14be24282cf0a5e0f0a0fec3e7054e1b2a082c19b03fa0412306c6270c191b9e006926d06711b1e35b8da88d8b0a7414c8c6c8c87)))) (q (q (q (ReplayFast.packedGroup 6 0x289489380ab0b8a039c89b409fa55e10bc4d983c3148e00844b9823b063900861e18a470dd626340108a25013e4ada010c4e909c6136c27686f3113600540128021003a1224957806f087626cc13f847b01f61be43ae86fb0f421bf439383c3148e1bac15e8927058e27542118a3711ea492c11f85bd05660bcc12d8810924f038c86643c38dd6009400e801500420f0c4b988e505221a5c44d8801124e289423b848912960d7a1e1c3c302560cdc4ea43c382361bac1e185d9144a109451b839707fa16f40dc843b1136406483b89f5a0160efc1d743c38dd627d45128431078527d637583a711360a1421d81b9203241dc07d894b8df61e84375843b05820af419b89d502560ff42128a37072e0eb416383f913e9232e2b083348dd7232c52386eb1136046c42c46eb9366252c47a8a4d050210ec271801d1f261be47f0875d056608e43758973099234b284fc791056249ba181c30323c6427a937c2bf004a007416181ed0956185c06583fa92970a6c4a551df82f207f603e81fca2ab02a40805077857a0b0c23d847713ea2894218926ea033009400a82bd058602ac05185d9090e406281dc109267a402a21dc43b10b13ee61498100931b0a44465ca4d0d6e26ca3e5c48b174910ee957808d057e0af406e80e70236045c44d88cb0876109421c8431146e2754512809512e61f2c7dc898d0172454c83b830522a93ee60d78a0d2076294e2ed829103cd1f2e4d987cb149a3f843758a0d835e0abc7dc47cb8bb60a440f381af0dd510ee4d992af011a291c35b8a4d25661ac452987cb047608d44b9898d256e07b421d47cb9366291c95989d50236226c35b8a4d255e039c15f82bd063a289404a8973052220044fa82c7212e474418591d2863b0afc07382bd13aa106451b8a0d05ca47443e591de86070c0c188831d23a14ade15e82c30bce121c1e552b39366046c44d86b7149a045c957842f144a02544b982912566232c14e880113ea0cbc49352b3847e23d2958c1a9046217f41ec52af82564a5c4ea49418d0203bc247924c9223220c4e3806f1221230e46183e712814aae2bb81909a5b0abc6964a598d761ae452c52a5870e2692951c12b252e265a422c2bf057a0ccc42248a991521ac444f42038ca2080a94dc29d065d4a6694c8a5f0d6e299294cc6ad0d6229623c5c2c1057a1e2a94bc2bf057a0cca422c12b02422112948c4830de94a362538b2d13594a2e35589bea35f120c858c4a7097926a64ce82c713510c6e8d7830f064a0c6c8fd430186020c3485450a78bb20f0a596c2e513490f0e15e82c30785255e2558b2c825704ac15f82bd12ae429c85682ff2161255e15f82bd12ae0c2c18b91f892af0afc15e9201060a484219bc2bf057a158421c833691b3158419847eb91b20f9c4ab455189021faa095c12b057e0af42a84f8d863a3e322a8c31321460c1c852431386260c04855412b86361542094c12902561472596c2bf05862cb2944c6fb250f1e841d65285897649d634184a92499154615f82bd06420c3c8fb44ff89521d2227dc4fb0aa10e962f383a4806f13fc01b4fd39412231c03e89468ce7091c3394fc786e63f4a374c427097913e61ba8fc68723148c27c8390871b0d3c1c6404f809e0dcc3744037806e49d2388c4570e21499693284b68e23340c67e86ab1a0100c60188710a4ef2c1411a8b169fa70dc47e9527586a24b0228fc34b09fe147c1c952678cb24b8a40bc4a505520f9c2ca870b102d154e14884830aa51f4e47987d3135d497e1a183688edf1dbc1f2503fa07e0aca92bc1632115494e3459086a4a3494484190a102c64242928d25102de05a48b05251a2e205948d845278f1e12da1dec527077948f623f841324790e960d782450749491e2c484aca48b04dc000523f80fa0e82882c28501f53abe75791049a5b091c6964061848e01828fac27f23e9190615186408ddb11bc37640bd8e6202f2176c2a105d90b2e15582caa4670a946e45231853e0a6c14c8dd8a45f07943df81e2a3eb0a248fa4a2194423c741ff8f16944310142048f6e939f28844e983ff139d30b61258c2c944310142048a20a4530d7c6b1522380e2078a90dce1307fe386a90cceed07fe3bd284cccb107fe32aa181d097060642628f1d1d7060a478a8e1d1af214e470c85c520f851203ea16cc48f05b1481e21c8338a4070cd415e82d109e12fa6237847117d147d61468d7a8a530a3c29451cf84fe03f28d7d1af240e0c1490a51c3860642b28d7c311063a47e28d2c46d08d63b3a8cdcec70d5e3b2a6fac46d08d637d21edc15d04820f6c28b81e88a1f142c28781e4a32f2c741ff8b1ea32b2d5c1ff8b5e97df11c4236846b17dd32968ca8407081632928cacca907fe32ba197c289065d464e8c9840708163dc28c9cf8107fe3de2207cec3081e3bca8c8cc77231f30c41af8b78900713544014bf588de11c42368bf4a31b09bc1f7518b81b20eaa8c4c46f08e211ac60451839daa35e41af8be0a2ff3a2c29c8ef4a2f71be41af5179a422486c18890b08fff1ffc00351778a2609028b5c2af0c4641128adc27f04fa0a045cd514da4e204225a8d14d080e102c5a847418d0606bc3a0508195522ad411a8aaa9f4342048af915b02ce05cc7d0515fa10205d40b58fa0a2b741ec0b69158a10342048ad816302de3e828add1af02ca) (ReplayFast.packedGroup 6 0x1db41118158825741343ae411d84ea09a40f141118d9a000204fcaab156a08ec5534063a32e2c82008c01125ed014e0298ed90d763d3a029c6af0d663b52012c6b11e8d008678d8f1308063c7a00ec5b12089005600a801d21f20d2c879401d869e0d449004015a43a44041a69208800f001c0108025000e008408886b3000e008403183cb003a04ac2188014803b001c01083cb00c60cdc4f04015800e0084519846b033228041e582bf0586018c09584090716109425b8a410f860af450e40078272001c1bd801c800f0dec21581110622001c08e88a9013e24c4500806f00a6220a003c0070d620442003c37b0856044408e8007113e4a6404f892913f201bc00a8882857f045c03142bd872e0afc15e82c705ca404c493441f85ca404a1bdc063086e2112003c84500c6107c003837a8857136c031411180c6001c25d8997025604440108437083e0dec25d89970256018c0888021083e26b421b89b90856138c15f84ed057a271400e862b097217e434084830a06407c8ff928d2499044625d899709f222040958063057e0af401283cb03321094218899d0a06243c037811121e112ee94b8063087210d425d44f98236018a08ec11d00c5136e21a884486f712a41bd44bb8796008225cc69900c606640108845086e027c00e4199813e1faa09cc845097612e40cc406380c60084012883f0d6621aa031c845097612e40cc8063249a1a0426d80070271136e4d284db1439018e031884c89b71ab450c4199800e066493a4311800e0bac188448989520bea1e5c0250ee10dee35382fb055e44c2160c2af0d4d064e2b08674828f0c2419190a2827304e47e3903706f63f2a09cc007057e40bc27c902480c7001c15f81931a12018c81a40078582008408f8006803b4a644df89c50d5226e2003c007058200842d18550800f001c16080211276269408c88bb07ce1c1437c83ca800f001c00e813910d61ab443241398582008442284b909761a04926826b0b4649aa029ca0113c20e1450e401d858204840104007800e014a00aca13070a2762003c2c10042136c00e8015057a168c2d286c30912051c00387ff02720d3c1a590f521c2059c86a4139802a136c0a3801d0d86169415f82bd122a04e43668335138d04e616082bf057a04e40c3889502ce438444890e2912b0b0415f82bd21ea43dc448c2ff0a3d001e1608021108a001c942488da1ca059c87d47ff91de23f42bb88e080a70b04010884509b6007400a85a30b4a1b0c3ff88ef028e000402992848fff211415e87ff2509220e4228faf1f6212ec25c924c8a0726a44cb42c191061acc28180250b461fac3b8899d11d2243c49d860103e20b040bc888112c21bf40378289026e3e6a441c503004a28042d18883004a136c00a87eb0ee2240c0a3893103e2000409b8980910f123c2ec915491070e1c50e47718ee2271435789b88ee31acc35d8a5e8a07027c0128771013e140a3f5c5030ee3299435c89c48a071acc945448989060c44135926a85830b0415e925d07972204487835f13390c4624192748587125c24c88dc84b7149c8054111935a2cb44cb410186224292012c10102220afc15e83cb0912427c01282c30256096c04f88d9110609fc48842c3804a0404244909f09620afc15e88cb0879096e15f82bd0256236447a402582020f2c2448503004a005415e82c3090e176412d448982021fac2448431214d1226080833711a2273c1e587eb013e122415f82bd1186223444188951122221c24a838905ca0e5c19f82c7096e405480987709187040419b88d1139e0f2c3f5809f0912044413f89111186279c503838b092612dc3e286f906be2462461c10107960cdc46887eb013e044413f8911139e122424a8389096e1f0c3e286f9118627bc1af8920918703ac04f88c313d60d7c48e48c385ca1ea491c839707be17d404388c3124f0afc15e833f058e40542b34911939e12244e989cb138e124c1c384b70f8a1be448880fc8fd7040446883370222249c4e787ea924f10c409588f58d7227723f5c10111a20cdc1e5918911ea28f450c8a2f13ba124c1728397071212dc3e192390f520f7c2fa80870fd523d635c81108797046c1e548d1884a255a44dc6390f8d0f2e1e582930a050f2e1e589410a050f2e08083cb0221217e172837c8a07044435c88648797114401280150d722194472880922a9040608883cb0a0625042558293074e123c08d810109624a7435d812b252e2762281ca5902210fe68bd87c48797140c08886bb113e0fe408b83ca87f3044452c86bb05820af438286f907f227e41af89288a07044435d885e87d70ac43c843cb942623441f389508223140c45d82b1095e04441e589b9004a007408b80d087970f2c31b92a309620fac04346eb8da21f1c25b43eb81aa045c1f543cb81e21bac1e548598f8648e429c45038a0611bc23689bf013e2672281d2a307fa269424a85031276204637983e68f17059400046eb890e1baa379d271096d140e281883f134a0e244cb8337013e26e4375c6b5137d140e952899c89d30f9c19f807d070e0e82244c47108da221a21dc5e10862140a1e5c6831f310f0e2c48600863b11dc2e2924a8043008442c425b8d2e028c1e540ab85360aca010c11b0dd6008404fc48b0f15008695789b30786291c21d8025002a00844b9823b013e)) (q (ReplayFast.packedGroup 6 0x966285926683830a0c0e040938512024a05ec763017903ce12c8fc8803f03cc00f482385324012165c0ed05951fce13d87f283f710c40fd480f8456457a3c5c24920791dfe25584e305f11cce0da8318887730b4020843a8dab09f413f8872826704cc09686d48c570a7482485388bd716f418d45e7845a0cba2e1c0e12295104e2d286a6879b04bc09690591f2a0002182c6b311fd00260f2848309ba13bc2c486d706ce002416f41eb853e0a6c4ac41e58aa60c12065c12f025a41b48918165222d02968e0878b216d028e12483cc80b3016409080cb083a02940f581e504a2028a052c0590196107420981210bce0292065c12100b2032c0f185c30c56029626e8013004613bc09680a50efd170e0f180cb0242016405181e503d707b43ff40a389ba004c01184ef0bd6028c91e85c303d518ae3fc87fe83c70c14065812103c6099402c88610d5a1e4443340cb8c56048402c88230bce0c1412386ad10ce129c00d802307d6032c39984bc8c5708ac02c87f50bce0c1412386170c56263c14c8059094e1fd43a4880e8c5708ac25386ad13261d2414c89fd065e24b22f3c0590ffe07b4090825480b3048402c419986e6066202cc82300b21adc42d41eb8c5644da02cc5e709520c140098023025a048402c826505f207ac21480a5106107ae00d84e524da048425484dd0026008c09684bd08fe4b6c05281eb03d2198419d883e83d7006c272926d025e04b432e865906760c047d088ea80b3048418284a909ca1374009801b004604cc09681e300b212f423f92db014a07ac333833b24da20fe180884080b3078c0098023026604b4214866900b120c6331865b03d1209e1cb84589047048443045e78242179a407c92b065e27ea3ffc7ff14c21adc52d47ff8d621ab452a47f988fe104c37a47f59046228435c8121112d1fa63f48a428e971aec3a547178e2e26d227dc0b909f51fae37b835e8fd31ac452747db891640ca3d6c29b065d1e564a983e714291e0e35589ba8ee31ae449547698d721acc530474b8d66296a2ddc5bb14861adc524462b8c56213a38dc2b30d76190a38bc9af0d5e2702372c48f1f7107960f288348dc3004c01188868dbf01dc0f046d9835205e47cf45c38b8629544bc85c51455170e2e189690b8225d22e1c5c30b8e289a315c831012a208a1eac60507b10c16090811f07aa0484182884f08fe10a437a85e71075183623f842909790f56182883110c2208c41d85c706361ab441a83b310cd0c1627284dd0026006c01183d5086e10a420e84330152435c16e860d108220c408f8823012a18ac182913d062e44e2182c305061644ea315d07320e20bfc83a460d87aa10a421b884e87ab047c31580130046048405186d90dbe0f54306884e87ab1b84241801b012a1394805883b0dee0a7491c880f097a4a4424884a710ce0424085885324da21241ea83d7227a0dd434946e1812a120c272801b201620ec37b829d247212f48a08491094e042c424926d06e644fa36fc12110451836241860c8db3048436c460d8bb2183236cc119104d1b5e24187490b1214321eec3dd0e2e4602366c33f0f5918ee2ec8fbc8c570484418460d8e360f1a304c51d1c15179e43386ad10c11756255903883cb20c4116883a83c7004c0118133025a07940f185e10149173e2dd89bb0d6a26d22ddc6b90d7629522c1c6150c1e075c2564555845a431222ac57f08aa1a9c228845d24d609a417b445584ca09c4935845505ed154615f929e8a4b1894266431b845a41f2189c5e70f050c0618d91c306260c04851433180620ea429983308a0702e411885fd0546490a27dc4031f2d057621d815d1859079e0d7824503cd13e633c84750a9112ee25d86f689e318f41f344ed88e60b1c1ad44e38c4a1884018415587fe0e5c25b8155075d136e44d8352899b12ac17d44bf85220bd225dd23907cd12e6254848305f20f2c353445fa47e0f9a22cc477012a27d2215c2f508a2116417c9255024d0f2e29d926b0ad600da1d9c61906510ea62b5853d00610e463a583b30be10dee1b3814b00010d7640484ad04ce099495492590b3a075a1a8c61925410d361cb849307c10cde24c914d096d0cb694f824e800f001c7ba4311800e173a161c0070b05041e0038106857f001c3064127800e049a15ec00706590246003809084eb001c25f409d800e0272113c0070fe9075e00387e882b3001c3fc40ad800e1752027c007259d012e003835c806f001c0564031800e13c2013c007004d00be90f802f244e169c912803102b24664020920b2176440c18a816d02ea47148f787ef259a077490b922d245618ec1c84031a176489490f912f22060c8c2aa86d90dae089c93492bf0fb61b7c027920b242e01043f79199238a149427d402fa43e44bc01890bb006e46640179103069e019c025413f8956185c17d40378082482c8818317006e18242aa404b830e1b9409f40318aea487c01892252176012c3f791c502ca05a48cc91ef0082035c0ee84cd03ae482c00a83672456450c1e482f30d160ea479d4031a43e05648cc8041241642ec18a816d006247143b487ef257e013c90b415982e642ea025d21700960c2c2d3922702b244bc881838d0056117c1a780670f2a482c2dd804100e6061c8cc419986121b84027415982b244bc1b9921682b30dc41ba91288273) (ReplayFast.packedGroup 6 0x42d2068c5a7025a04bc40785a30012006c0098049134224dc4dd8179054e0f9c03e828b0e0a1c24392872f0316066c065c16701a1012641a827d05661d6c91c87950d721d2c3ff4009809200240338589014b019c2d18013025e032c098817302ce41548309093014a422a098c0cb00ce168c009812f01a2447c8e490e7014a46f2068c165217e42cc43590688197019c2d18013025a00040658073233e21ac88940cb825e04b4883916321a202961ba8783128622243cd89e480e704b40b6905f10d64212033c01300b304bc09680298f4a00a48e38165217900a60b98167212100262d3801300921a0400d802909ba04bc09884ef025a4944115800900ce495493582f3052e120c24386670e2e17bc3a087e904fa0acc370875b09321aec91c805880cf002411585a50b4e099413c829110ca20d4159875b2472019c068866124b207aa033c22b04ae048437084990d7601660858a0f00fa2532004c5a50b4e122c40087bb05be099414886a70cce002438b40498092169c3004049825e04b40ef8fa08037012400d404d826e0752024c8b7002604bc096811f118e1ae446a81df24a2169c7d0401b916e006c115823f0472233445980d1026621ca00dc86d115e05e445b827d106a004c3cd82b3117e1d6c3ae92390e4a062c09b88b30af6235402c86b903c9004e27584e5025e04b42ba80130c02006c2d4880f1f42163c2cf802b0092019c02688b710da22bc36a8835065e05e415988bf0eb60fb43dd87db0e56099414881a105f200247e9865d0d762332033c0130aea1804096812f0036203c7d084eb09ca16a42cf802b0092163c4d0894311121b5441a8179065e0acc4f2875b07da1eec3ed872b04ca0a440d082f900123f4c32e86bb141d013600985750c0204b4097801b101e3e8427584e50b52167c01580490b1e128c8ef893710ee1b5441a832f056624fc3ad83ed0f761f6c91c82650522042c17c80091fa6197435d894c8093242c48b8905115a1b5441a84f08057046408b808701aa008c2cc401b825e04b42d28049014a169402480cb00261a24097801b005643ac0b2905c8057019c1a78187006a1304039863f0fc1006e2d280490196139426e812f003604b486e9163210a05a40159173009a461c93f856305fa0cac017851f22f901360268373061614c41c640498b4a04bc09683cd0b76078c82f9107218e0124015852b02d244242e7910d0d920c2c1c6c7670719173e27284dd003604b493f856305fa0cac888910b0a3f12d428f41e38b4a0f342dd857509ca04bc00d85cf2192078c1a7818706e2244c88d87f106cd173e2d283cd0b76004c2ba816302ca418c828834f030e244c48b848b06ce0dc416f87b920c916ee097812d0002419c0b2911c879b04b42dd8001079a061c48b890500fa165445681d9125916ee0098575025e04b41ba886b1342078c868834f13ca0fb43dd826505221a9c0048a1b0d6628220f1c9a112860a6c00985750c02222448b812f026e061c4b29055052205bc400832f13c9004e00985bb0b9e046408f80590952268449b890b116e1fa40bc82af1a2207f2009c5750ed21fd48fa801303c6040c3a486e90ee21eec33587e9053a220411987d30d72263a3f4c9a1126e242c4c1817900fa0a9c7e783e68e931fa4286c749090214320f1c83b03c6046445b483b90fa1ba2009c57500261ba441d887d8046045c43e401389ba004c3f484330852435c1b3483b820615d426e80130ee2048c1b384390862435a3b4c575023e046c08a86e910fa1dc4246836908ba19ac41d887d22920a743b4888185661d6c91c87950d721ffe0f289468ee315d444087710ffe1ae450a895313f605e40fe83870b1e214a3ffc9bb0aee26622e7c5cf0ffe26ea440ca491102248a3b8c771121522062bb89f090fb22dc439c8d50d72231a435c375032e250a429c12f025a00044298187219643f40cb90e490a748848df819722551d2e08f805883cb28241f388c681a3079402c40238036008c06881228c5709ec31547178e961c5a3f4c4b1025e04b408f805910a626ec485878311ce15dc86d90e902ca416a0f5c6010e9607c40f5474b8e961fa2182c30511e521964cc887d12161e0c49b88e712ba0d7c0bc81371f5507ae0f588650d6623fc4fe88a5125a25f4433c239065d2196479896f04721b82430c8df11da238c438879b11cd1b8644b8923065e27c20efc3a702360a4c37281df0dc2095a42dc8e311be23b4473879b10e20e9c08f811b052623cc35d88f7174a1b823cdc06f0f360d7a3fac7f510f9214e4cc805913e120d614d829d115d1e0e485887d00de2662253c4a7083a1d22068c0d101a91da611988348dd31da47f245cf8ffe26d435489c088ff11fc3744315a3b647cc18a91ea8b77173c2dd89ae8ed31da43c189c0807b010401e83c8909f1be440381411b56305c1af8f48909b0f043a182fa80bb0c2c02e48498c2606d411143ef890e176425685850afe0bd433682670ab20fbc018450b88f20cfc22742d985260b62284c50b0a120b7a422c6b30d562c9207fc08d01fd05762f08fb702b9210621892e9049218642cd859d062219c22c1c58306bb17641ae482384f6208a1a6c3ff06990c4e20c831289f70a8c27d431d812a0c7241fc3151f1904ce14881328c77121c31d4831848e28321d2c2910749))) (q (q (ReplayFast.packedGroup 6 0x1ef41d380670aea0b842d585bd0b760eac3d1863906a6156c51a85b714a116ee50f85b71461156e1c58387140a16dc4ef84210ab516de2ce813e8b630f3416b88991126222c43f86b90d661aec45188a7113a185c3c88879010e09944378801110a14c61c3838c879b14c443f82d70a62226424983cd07da21ec35988a70d762274974858f111621e48ef8874879b14c44378117079916ae16b85ab144611cc4f945ab88d611b44f4453182360f32271c2b505760ae423584e28a0716f48c543cd904a0b5c42b83cd08da211c23783c310c50f3616b8857079a147c43143cd852614c443482d710ae0adc15d83cd0bea44d43d886910f56036415a821b0c020e9c41485bd0b620eac42888090d2e21744198503106e189c02c453185ae166442b43cd8a62218c16b8857079a21a42ccc6b310790f3616b885709260aec15b821b1052166415783cd106d166614982d710ae49642c7884b0aa20b5c42b83871002211a2a8c2b705721bac1be453185ae215c28fc6b91079130635c86b314c510d60e68901026e24ba170c6e5007e01c4170851305b1109e3d485f522690fbe04a83ac85af0b5c213420d85760adc106438d854e12fa1b9c343004d0b5e08c82d706e6147c15d88c10d621adc46d88d709fe20043ed83fd04d20a4c148826d0b7a331443788b50b3a00c422c88c485af10d41f782d7071a0ff427f812109820dca1c6c2d7071a04842518373056e0ae429888690aa221543fc894507ce01f438486d10d6e0e0c516858f04da20022a8c4a305760adc15c882f07ce01f438487070da249841c1854587be163c2fa84888a631ac41b9438d824211dc1b984a301da0e3438283e7105d1306358886885af147c260402380e6008c16b83c48983048442343738a62048428f83731086211c24084c107fa1bd443483050aa2491c2a244c18a3e211c24082bb056e046441484c110d20ecc37a8837083a21542c1c49f0799158e95683e08983147c423811f104a0aec35688630b12491c2a9873b10a21304419455190a2100442a44eba5e20b3427544dd89ba22f22a2c6ad10c514c6090885c8a3f04841f78373105a147c421452b85360a74458451f88f60ad415c806f06be1bf431c8355070a212a277c5f507bd0836161820c89d7167424444e5846a0cba271c7870759137649e89c9097f01f425f437382320dcc0908828898316f422c44698b8a11621d4c63906b50dce1b983a9252211a225fc2b70572128c93e810a88d311a40908868897348d40184469875204841b984690dae211a234c4a50cf603b409082bb05720fbc23d85670fd620b221ac12110950fbe08f812110490dce090837307dd109e090883c87df04844314373875220bc1b9884a87db0aec15b83cd81720f843d8868f0a710ea607683fd0866106c213843510aa2174428849f09f620dc1e6886308ea0ea21e6c49f01da0aec15b83cd07be1eac1c6847308ee211c1e18824879b17d42fc832910d10f2e157813087530ad415d82b90cf21704112c2250b550e3615c82bb09f2218c24180d9056a0eac2de85c5097e20ca1b9c2b901da0dcc25182bb0cf2152423c846909f201f415b84bd08ba12a41f387090da20e0c2ca89ff256a28c21b9c70507cd0d7614885db13c50cc62a283310d721aec3598f8a866315141988eff0d5e3c0a198c6ab0d6a3c02195c29f0cf605e413e860886231a9404f4305883a42c2165c33f05950b0e15c82bb0a910afe2b0833a857b08d41188aee84eb2bf41168b2284a735443598d42836706cc7388f730b8e3e120b1c163213a05948b6416382c605a483f4227a2ba05bc8d640df81be085c129400980120fba0f5c0090b050796004877e83c7002442041df801215420ebc00906b9075600483a883430024271415980120cc2099c009079504c600484b8825f0024901412d801216da003c009000d049e0048310820f002416140d18012041a065c009057d02b60048126814b002415e409d801209d2039c0090139019e004822680b300240eb404b80120562024c009015900de004869e80630024025402b801200da013c0090061008e004802680370abc0ad40138b2a477a004c0130aea002447188df11ce006c479811f0e9621c42c4879b11d9006e2ba800911ce1ae447c858910c2123c42d40138036008c08a801280470024473801b11e6004c08b86bb11ee008c1824013801223c447988e711c6237c009858f10a60e2447585a90d76158447b401b8012048441540138012238c47888df23be22aa004c009122e004c097801b0266016409891210b4a0dd48e6401b8012241448b812f0b4e168c015804900ce1654496801b03b201f4456401b8012245c2d1802b0092169c097801b02e6447a033d09302e64722024c12f025a0004883837522c500ae2d185a700122414096802b0196065c0008073233d00ae00d812d026605b40b285a72225006e009812f025a41ac82f90610b4e168c06540098012006c2d181d90b4e046408a80a50b121ba200dc009002604bc096813322c204dc8df8119022a019c92891210b4a00ac8e687170dd20dd40f8896480130344004801b002604bc0969251045601642d2813102664734890837500922682099c01300b21694098813302ca41ac43590c2826704bc0969161222a21ac8d14131825e04b48df800102ca) (ReplayFast.packedGroup 6 0x4cc3c883eb04ca134440488c5128a2004501853113d104ce5188a6301cb12b420b80090b0a15fc060c61b0c22009a016c02d05ae04cc52289b10182294433d800301d60ad415d82b90d5a292c07289f308f6159c37b878103ce25c40f88575124a0896037835a83cf0b5c492800308f60b5c15a82b900de07841ad8a230aea12b2072c2d7018229444d886ad149600b40998a450cf6000c07582bb0572491c245858914462e9416f847712e216f42b380e482670b5c4d880c10d622942016c2d7018200b452840e58f3a0752060c2d71362000c16b80c1144611dc0998a35044a292c15a82bb04fe09cc464829d05b2291420184fb10ae262c157835d12e20a440d7824501ca1bdc3ce80fb075602342de81e681cb127c15d82b724721ea408480e507bd0d7600182bb08d10b6616b82731192030451182251496000c1f2898b06ba25c4505900b0dee48e416c43e587ca0b5c1128a4b026628d413988c9093e03045118003225a0fb44b883fd0bb619c4125885687cb0b5c0998a3504e6232424f82bb056e17d430c8113131509ce16b827281830b5c1128a4b018207ac52243a584560cba174c2990bcd030616b89b105ae18dc1128a4b090e04cc51a82e90182262c2fe869712e206a41ec88c9010e0764273853b0062168c16f40c185ae089452582e91416215c16b83a524720f9446480c101a90f9616b82d8874b1d6c001827f05ae045c7c788c885d30b5c11d823512e2262c1d2885684e7045c42b4133826612ac16b82f9099a09944d8894905d2166c13942e985ae089452582f5091627cc179800305ae15d43cd892484e70b5c1398a23000604cc4d881ed131613341128a4b0b7a0c6c4b8859d009109ce16b813309560be41398265099a08945258399090e1a1c2ce800682670b5c314898b0c2e291431282251496000c15a82b905d2288c23b83e50b3613dc4b88291009204cc49282f309160a242ba89f300de0d6c3bc878889ef000c23b828503521714118809509ee075228fc1a904621c62232c4650c950f9616b82e914460b5c2558225149626c4314898b0c42189400186a704ca016422a82f3034216f42f2831b12e10ba6310862505ae0894525848700b20b7c01882e18b361152112c2d714160b8415884af13621adc17c8a450bea185c1128a3485c30b5c4648a0b05ae000c23e867901d60aec15c84a30a921c1416cc3e71291089624d8df3000611f433c80eb05760adc15c876e83ab000c15a82bb012a0ec20acc08d0dc9000e00182d71132046c42b4005a4f60e0a001c0050006227435d887e8007000c00281d511260ffc447815911461ae443f41d5800a222c00184b510fe1acc45386170f22021c14b8879097e21ba0acc00510fe1acc0f588a6822702e429c92ad07c9041e0208fa080a30b3c15f402b8b562142002c00502361662002c005023621a2002c0030a3e156c2dd80050056014408d885080a30ffc112402b8526123c1fe84ab0c02014417782f100ce16c4089857f00b207b4015839d07ea159437240518c020ff4255857f0b0a0e9c0d084cd0a7a075493f85b300a1001614983fd000a0b641d3856b05c2041c174400582b215ac00286e48ad70ad415b84b523ed056625583fd07860b842e79079074e180409f85d70ad605622e7c11b0b61041e083855d067117064db840b134d16ee5318a2d08160ffc2e08a568ab7147c2ad87bd0b75170651d84d1137916ee08d88628ab7000c28f855b0b76000c28f86af0ab516ee35989b68ab7046c431886910ba101c2ad88548b632144205885c8b570ffc42a451f8236147a250c2b10f2228121e6c3e712710b6616c8a390816287a16cc40707fe28a2112c11b10a907e64d583ff134d00fe15a82bb08d60eb2002c03f0f7e141c16c400383f2000c2cc800483f3046c2d84005800616c416b89b1000a089416b89b1052607e2112c2d71362045446484a501da19ec15a82bb0572288c3568a4b074e16f41e185ab044907e616b86b110122912016c4a1141500163568a4a800716c41e682d7000600140168a4b146a294416b8a4505ae26c414982b5057620042ad85ab124a0e9c0f68a2304fa16f44c583ab046a1e9c3b2871a805b16c40018005005a16ec52b8a5d052612ac2e08a2908d6086c4678499100227dc300857f0b0a068417d8a110b1e07e22e0c55b0b6116ee01685b10006001435d85bb1386156c4de45bb8d76270c35d8003000a26f435d85b1056a0aec1d3821b0b7a269c45c846b075624e43ce923907ce268a2adc601074e15fc01883538b3a1492016c3cd000628e435d89aa800b001435c86b5136d001616b8a450d6e26c2001c5b1079a0b5c001800506a626f44d889ab08de19e415d82b70572185c09f8087134624e42c788b9092a01f4076802d07050d4e1a98a3b09a3185c16b8a4b056e0ae409f8087142e2554295858f11ae125403e838324f6042a1a9c2d70d7228d416b8115119204fc50589490b1e477c49241f9870e1542048c2b7057212541be4005879a0b5c52885b10006298c35c89c280070d4c30080030b1227fa001c35300060f0c4f64003852620241d38601091e000c40082e080071734288863709a20ad400284cb056e185c09f81d5012216848ff91f9236e47ec3038d050ff6474400181f902d61f521a9c34705ae0ad415d82b90c02)) (q (ReplayFast.packedGroup 6 0x24624b8387067e0f9c03e8595074100fe82087c4807b050c0a8803c805b12ac1cc84870d020b7c93585e304ca09ac0f287ed0d4d00ae2f08fde800b156402c4003800a00b401581d5136e1abc35a89c3137a268c24a80030d4e076492c8455095622e42fa89ab080e02440898387130a266c0658fa30fb5000e0ea8005005a26dc35789c313461ad44de80030b3a166c01f8031041a1f6c2ba890d0322266a01fc005005a07544db858f13461ad44de89a70b8200b424a800308e200fc2a8895f070e0a44400899a83ab0014016800308e203ac15d82b705721aec3598a5d142212540ea84b503de163c1be894f0f1a0e342a481f9119d0836243803105bd07e6043802d096a0adc0f3902283df00b40ea84b5000a1aec3598a5d14220764467838d129d075601680050d7600ac3598a5d14221254001847103aa15442c786a724b212ac2fa809114710756002802d0d7600ac3598a5d14221ae452b800305760e1c1c489f713ae20043ed858904d20a442de8cc512ee11645148363006211742ce86a680570014016826500561aec35c86b314ae297440082b113ee233c4a781d5070e28420eac005005a1aec1c68a1080570994002802d136e1abc35a89c3137a0ac445c8939005a20044cd802b070e268a015c38d13450016002802b000600b423880eb05760ae44e1867b092e1aac2b389bd0dee07544d58261134e07e40f7820d0c0a2612130c003248e266c1af890c83df000c016847105720aec07585670f3a1bdc15a84e320160eac046895f0b7a20f4148824b0a410756001802d08e20ae415d80eb0ace1bdc0ea8003005a11c434b863b12be023488241d5934e20f480582d912bd0246001802d08e20aec15b926522690016015802d000a124c24c8495094222e2002c00503de00ac13082730122097433c802b137a07ac0ea89a6812318dc0158699000a07bc13082730cf21afc40c87e3134626ac45c802d099e0fb429c8113096a1c241c686d1077a0242139c003005a11c407582bb0572113c347827285870e2425b427391720f344d142618d3218dc1f5808701a205842af81e704c226ac00180eb005a11c4161878d03b2163c04385f5041a12d404889a284c30ad426584c5056e19e435f881d0fae4054814851b0a9e3ff40b38fee83cf4a9c06a4113805a124c15d82b702250016015800503ce09cc335849108ba116c30c80d325d20abc2ce859b04c109ce124883c84c3000c0168471051a0ae415d867901d6159c37b80fd100a1f0c3ce81a3044a16f40a0827304c2009a139c5750b7a000c0168471056a0aec2af85170cea0dac1fe84b707560d3c4f44261909217a482242258cde157c39980268347049c337855f0346009a0f3c02b130900164c282b7057219ac66792e90922163c45c8133142e25541f3807d000906d6368838282671864335845b0266034c974859d0b3601643be8026826706d4556402b805a1ae4359802b053a0a6409984c111ae333c4c8413385320a7412e813305320a6c49a8ccf0a5504ce001802d08e203ac15a82bb0572236c4ca81bd147e0b5c24984ad248e159c2ba89ff0f020894497402b805a1acc001827f0d7211c407582bb057200ac09981e704e621a416c897f007e402c04a84b308121bdc37d89df0ace182c2b082610f162654116843485b310947c881f10bb6092c02c861b0ce109ce01581e7005a1ae4359813303ab1e4413283eb0c2e000c016847107522004139803f20160ff425a84090df613743d08561209e0752139c02d12ce22d44998963070e12fa0f3c02d0d721344260402b805a1ae4001847104e600ac2608a2d1476218c1ff803f092625ec12581e713220fb446b81d901a2163c50b85df0aa20e247db89da83cf000c016847125d2018450b858f13b60e242a8402b84e600b435982d70056247c0f3802d07fe246a0f3c3a9123600fc483402b87520d7401582d912da0ea4016849303ce0f9404388b51266259c1f6817912b626240fe43e5800600b423882b505760adc2fa860f0c2a44d402c87ab0a060b7a0f3c02d0926000c15d82b708a2122c335896312b60d7c1f686f703ce22d21d4c681174a07c414885db08a611442c2857f085602b4137831905f6167402c42d98056000c50f82d912d61bdc5d2835f091627a2015c02d00560ea450f896b080a092c2ed8fb713990ea601683ff081225b44e8824b1fed0d76001802d08e20d7450f8855201600fc37d84090f4227440ea85bd0fb63edc1d289ec86bb000c13f802d06ba0ff4015840507fe27342b08351130e08b43bd856100060d7c4f488010fb6162c2c4920704d217342d4853d198a009a1aec003007e0b6437b835f13d20d6e400858b0b12099413487bb198a02b417c42d9805a0aec15b92390f5244d42fa8087118a25141f38a02807f00b4001900b012a1bec3d0803e85af00b400182bb146228fc1ff892f05ae27fc2458589174a0b7c2de845912fd0b5e001802d08e20ad415c806f06be1bf437d86390f420d6c01f8575012a07c44bf4273805a1acc35c800308e20ad415c82d714c612b4923857513fe24bc037827306bd0b5e0f5802d0d72000c13f8a3b10c6078c4c882d7087625ec0d482d90bea23ec807895485b300b4249808711ae255450b83ed096a0e3216bc23311f509ce1d486fc83cf109c0434133805a) (ReplayFast.packedGroup 6 0xd7c1c585268efb0e1c703477987ce398a3b8c35f00de1e4a0c7c28b0aee19e41af806f0dee1bf40ed86330e4e063a3b7c3870a4d13a624c84e887ef0e2c1c38f0e86fb0aa433d865284bb1cfc91c80ed067e0df417183f307ee0e54057856704ba042229fc53f0bd11da660083e717111d9e53b835f158d1d4e5a78aeb07ce2a822b2c7330ac9142e33c850a82ab124c0aa4213842601521c0c387070114662db851881bf198c06f456b84f615aa281c29d0a050e4628b8390817b09f405e415588d605523a5c29b0532372a3a4c29b053a311a348c29b053a313a0dec29b053e0a7462941498d2205240de8b2907122cda348c149037a0e2c1c38b2a837b06f435986910e921d2c5a14749837a1aec3488b3e80930b840244691837a05241c386910e921acc35c8f6b0e97158421084ab0c2e0bec336867503da16dc2cd85e304991d260de8149070e1ccc348c149070e06f434886b308422d3c07283a90ac216dc30b84e7168a2bd4033866d0cea2c240d48a770b7a08ac823404985221894024845305e6161402c81a10e191d0635d86b91e991cce35d86b91ecd1a460a483870d2206f238cc7191d9a0e2475e471987160e1c75f46d5833a0dd40cd46a586be35c2312c29100920bd20dec1bd029112ce1c38eda837b2c641c38b1a8293052425986b915d212cc359814915d606f425886a509661aec0a48ae689672b640a4c1bd0daa1acc35c84b316da12cc35c86bb09562a7c5a08b690c2e05245a644b38d761acc3128aa10d661c5c0728b5909661c642048b350ac20ff45a18b4f07ce01f438486d109ea0b8c19c4719893212dc3e1923907ce2d3a38bc6bb0d662daa312c7170c4a1e4413288090c2e12640f684ab0b6e0ea40338bef0e3212dc3998b3902922d12399c3fd08121ccc5848af514ee2cac18d8561209d1cce1f381490e0a29d48208af28e331f0c3e292390df20f9c5a28af5201629da312c71709562cfc1708b4b07ce052438286250c42068437c8059005a18042f28b5514fe402c57e471789621a9454e46d5837a1b52375cecb0d563b22374cee50d563b8a370ce8b0d6a3a2236fc35f1af91b5658c8a8f0dbe21145928b270d6a12ac59186170da91b7e5478b190dbe2c9c0488b1a8dbf2a3c3a983a70c02144425582e103421b560a48b1a8d93375c4188dc48d4b16dc0338122892b125424c8c788c9715dc145835f00de1bf4393864a8d0f11b42358b388b332c9c3578b2286b348a45e141bd86b21ae435981bd16da0d6435c86bb037a0fac5b441bd86b21a1c3598aeb06b21acc3438b4306b21a1c08a81bc898316643e641bd8d761acc5b58b4f05362a0c56981910aea0cbc0f881bd09811a7e55d835f14d51a4635d8b4a8d0f0fac1ac86870d762cfa343c21b06b21aec1f58ae7010e188431283eb053607b453f8acf0b56016419785e504e91a166f486ab1bd519c677786ab1dd918fe35a8d7a8c773bb435a8eea8c532f8c35a8be08c371abc6f545e5852217941794359822a0d6459286b516460fac232c845164d0d665388b1916362b642328b270cf61abc591835901ca2c721accac106b206f4581446594e20fac59181ed010e076458186250c42166c02c820d163a147c577829100920bca1acc06f054205e4144860915de07c42ba846506b1182614480eb03521b7a303c6af17c117e635d8db08bdf3b843578ee48bc73e442ef80268abb456c2b592ea81fb47d407e454781463a4a109c7ef259a084c1fb42ef85de157430d8546878b121416a83c4870312541c045cf88da11ac79c45c188a24c52113c001044e426c0b291aa844f05bc92b41638b82058c11345c988de11b45a045c182c642322ddc4bb201516ce76b86b51da916c664086b5190516ae17081a1004e167426645998eca0aca2b5c287050a2f8a2b2cee10d6a3b8a2adcde90d6a379a2a8ce3d0d6a38fa12dc4710812096a2a7ced70d563b622a1ce410d5638fa298cb1516b20c6c5414519824e14620a4c33f00fa0522189c487062514ae2a08535067114861cc83f300ae4c3a28cc4170c2e19b42b083f48a070a7c14c8c728a030b141b344f785320a6c6e644f5892a0cfc1c3837e89cf12ac33544e398f631548058b7889bb11bc2388be287eb105c1cc84ab0c2e1754266924907e50316238846b17b502fe1fa83f3018a02fa26dce791ef2402c60e44cf9c962fac04a8f1884eb133c13a8b0289a7379c2058de089a309bc28c44cf84ea2c4411d8aec89970cfc26d42f788a61e1215ec2f7004d09d615e827482031f3c41f810123ed131614f82a92465130658a822d160112fe1ce83188153003c05486e4896711ac2368f3c83f70e6424281fa894332143558c82892f163c8ef435788da102416384b711360d5a22ac40b1b2d113e13f827b177510d62a1863488570a1407e4427a0920f9a1aac2c706a90ad61f38edc823b0a6c15a409b813604721f2c49907c90ef61c683bc87db1ad477943e5892a3272047c6852529000e001808e8017000c00543cd800613d21dec00309a50e8600185c8871b000c2804383853a0a6c625436b88ea171c8254363867a0da21aec48105af10cc37a42bb858a0eaa15cc2cf085a0afa15bc6b9163d0ad614c8dd084e71aac35c8ef684c33bd43598f8283f3128c7ad41ef8aea1e6a0eac5bd02b20742089c5770f35))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8a036c5770f3620845338a6f00da0f9c53b406d8cf203b4095857702f20a0414d870524721c2c39288070a3a1d6c05e8ff91ff60fc40d580ab00f601d40368505071a08cc389812480cb019456c86b715cd0196032809f9582087c547406580ca1adc56740658aee1e6c35b8a7e808b075408c81d5008a01945928ad115d22d0454f829d013e2db40098b4c813f0ecc08f8b1315020cbc1198ab680cb019408f8131158a2b7404f8a92838f402c11c877a8263154c0988a8f150e2a845338a89151606f40bc84e08263154c0988ad9157629ac56a829d10ce2a92098c55302622c0455e801315e904c6188827b054e04c4551823905661d6c3ae92390df20f9c3b34131854e05e4098826d012608e433d8ab882632a0c0098a7680cb154c24183b3023e4a440f582d7060a0ff40328b1915262bcc583862b167501960988a8f150e299c5448a8d15160a640324131826220d45354131838e04c45388b1d160644b458f41c795da2bd45788af9067e01f40e2c385048504c61538833105e019623d827b02f2024c1af832f08f2113437d822d038e07143d083af161501160ea804516822c645628add0e922a4c13e8065013f2d0c0098b3680cb2cfc58c8065160e08d4159875b247220aa022c045013e1504241811f0a1217cc2488311052249ac2ba81310f360f2a2f9caef16021ac457e409f808a027a2a0cb2516d21ac45b6409f823e027c284ca8f153a1ac455044e18cf6024a248cad915d61ac457343119582087e538835f0dee48e41f38b1a813f06e410f8311104a027a10fc21f15b22aec94d8a6a843f0a9c10f826d15820f2e56986b1159d09b61428179065e11e409b8aaa843f29c4098ca830d6229fa022c11f043e01145688ae9153e2a041af86f724720f9c5a64045823e01940228a8f153a2a3411a826c808b019417092910906047c12a83cb05221a5c312813105ea49ac27084d50b3a09bc2d385ab091211042a08335008a488a1e5caef157a2a9c2f9929b14d9019624187ff00c9087e08f821f164a2b4454f8b69150208ec94d421f837201941288275023e09b410f8b23159e29fc348832e84db2a3c5438a670f5a2a2210fc4a9109a0b8424181b9043e09b42c7859d0b460b7c10685bd0f7218048ef8818843f0b8424181b924d642242c285a30b4e12247d085f503422aac554855515610196170929109060ca41e581ed0c46189c06582af04ce016428482df041a00dc2208257066a0194953821e88f301bc7d5835e88bf0a6419741d58d4a2c8459e8ae503aa2d9422f8acd0aee1e6c41e445f96422b9422f8acd161e2a6c076867916920f9c03e870b017904ae14d822d035204ac055445f953611e433c8b2115ca3f4407692e903da1864335858f0b3a166c5ad8b4909220cfc1f3845f0e0a0e142a48b2f072e15842168b5283ab1a945908b3d0e361dcc5878acd053621045b3867b106e05e413e829b045a06a404980ab14fa1d741d3873903a9210610d83a914fa179c57d4773964204cc5b3867b053614545668afb02f220f4049c47b00de024c197471b8d4a2c8459e8a9b0e362c3c3b98acc8bd717ac5a9477381da1dcc5b3832b106f2bec47281f103de29f2195c22d03520caa3b9c3a916922bec1f3822d0b711c6e3528a9b02662d9c566801316911a9659e8acd16422d8c41b8ae516421c6c14d86a50ee60cbc41ec11514f91a9614d8b63022a29f419786b104762d9c3528afa8e372a6c38d8acc90771ac4590471b96422d8c38d88378d6e2d9238dcae5164209f45b1883b16ce20dc3b9871b0eb648e41f38b4890771ac45b14837800e29f45a484bb89760d7a41acae115aa2b5c8968ae2906729b45378a670c5629ea417cabf0c562b2a416c47b239d20ae1f38b36905329c458e809515dd14de19d85370665209611e8b2290332c6c53b8b0906362d12300cad914d62b5c56a831b15c1083e200820e891f185c24442939d9e13ec76a40ef8eb602aa003c6010b0a123c170829301de1a0c15787ff000d20462af8026900b39fc35d8e9c8e8331dc35d8c968c633b4435d8f408b671d042d9401f810e007c31847ff85c2189430ec4d50c391a9617081d9010e16742f2c623019601642f2461d8b3a077a2dcd23b015709f405543f9896e0fe461e453fa5d234b429f883087db35b41af8bd481531a945ec408f87da3bd200fc1d90b36021c15880f10d0616e430e8276800f077c2ce801f000e016404780a9030110b6093842d0cd91fee1c38810834706bc157861925d20184123859b0b3a068c21e87e08d871b0c7d045158522176c0f88247035e14523fcd33d2305181e3038be48fef31545bc882718f518760c0861d01a91fd629c8d628fe309f413d8d6084bf09ec09b8ffb04be07323f6c5a30c011fa61c38edc8fc7024476e409d8b0a15fc04e47e18cea088c11085590bd11f5e14c829d18cd1f561c48f328fa706445a747cf890e1fdc01647bf8f7e35f435c8db28f7f1acc3558d7a8f7329a455f8abd0a3e2b223d8cacf06be29fa1cec39d15591e9e1c38b4e8f471e4c35c8c1e8bf31e8c2fc8d7c8f471acc3578d788f2b12dc1c385ee8943128435986b919791e4e5f186ab17c91b7e36f8be48f171be43e28789896e1e1e1c387859ed21aec772478397ca1aec60e4781870e12da3bfc6470e611c8615087208a4f) (ReplayFast.packedGroup 6 0x162428f8b531faa0b8404381d90a76083202cc57f0b0a0164060839c8a5b1d6c91c83e71cb901360268b2080630b8430e80308a1331fc282c0131dbd0136209804d02662b945b382a9008a2bec53e8ab3248e071c5a944af8246104e1e18044881b004c68e415f80fa363a026c5050a12013412b857d02bd0ab66ad8d4b198e2e5c2068d9882bf2d9c15682e1010e12bc30e81e7082600c40af8e1d1ce230546998f73081b0a6c0e3415f83da0b8430e8031087e057c19c840d23da479c0cc91e08a130134091449d99a601f468e404d874e001c08a849d224a15f43728fb5011a16f413e86b10566493c738804d1a6512762be8e211b5a127465b450590762d8a25fc0131ec1127677e848f89223d9223dc2a90e9908f6152823d050605e4176444799be06a4675405b9aee2f7c1d780eb00b5110e702814f1a390d56217852e86a7171404a900b24b61c02188c44307c10b6e16d8814860b2eac25f8b82846b38840958eb6839b129480e41839cba402c7a940f98e721be407d80f9039a07442238187030607020fcc6410caa4b920f9c54d03f2042a0f2d01b179906368878e2c81ff07b46d040f79d6e0c6c7bb40cb8d6236b203ac045019601d47108d4b0cf603dc7d9811b175603ac23d806f01fe370412585db03e20b6434b8fb70aea385c7078ded093a0e5c188833f1c0903fe6e98d4b1f66046c5d5827d035208b407f80e51c1e078404a86fb0c16073409b8cd281ff374c11681a91c42385c30283d9091d03de02280931b8214547d64093853e352c08d81e5175501d602280cb012601d418280f71ad2356c1488fb50496176c16c88091f6e36846cc8d8107b6100416380ff0466331a07fcd6923aa045c06e8c390172454a07bc045012601d41aa827f08f603ac06583050cf60a6c0bc806f03e603dc12581f10aea063402d8729034e1b4c07f8a5281ef03dc1aa41f3808a024c03a80cb060a0d541a9817904fe0a6c3d6823501d619ec08b835f19661bdc91c863303e63fd207bc0f7053614221a9ce2d06a6409a1aac35501960c1408d8bbd05221ddc12585db05b215044048fb7181a30145f383db0c0a0b1c2828233172114168ee8743235113963958720860b36b473a811b18320c141a9c1ef03e10c166d6811b18323adc14d84e51f0d075e19f830480eb024c02280cb03ae36b46b4811b172e1ac403a8da885db06a433d82ed0a5a1a6c3a283b480eb08b413d829b022e30e403a8da101ca40fc6cc41d78372024c14d8045019614140eb867b06a516e609b8b9086a7045c08d908f06a50f56076832b17990d4e08d835286ab046c5e641d782363062049c0450196075c04983551b5a356c28a8fb486ab0d541ea86b10b7214542e9c11718b90f561aa84bb0d623d8428a8e5c86ab0d5408b8cb686ab12ec7b24093812636b41ea86b11b5202741aa4093853605e404945b9822e32ca049c867012619ec69b41d7808a075c08d81171705075e02280cb03ae046c5cb41d78236075a04ec249095a027480441d783ae30622b9c001069e45c20ebc01317f5032e06581d71ba6352c2b98dc107521a5c0248e1d1c1e385c27d848e8ae7046c5d5864303cb219c66941d7819607946b4811b172e075c1eac1171871075e0eb8d5b07521a5c0248da91b3213ec6d041d783ae36840d083559b32402c37b9239202d068617081a083af1554958912d0bea36a40eb8d9883cb032c321811b06a906861ea85ab03ca06842e9918c8a83053c5c84355822e0d5428483a90d2e01242a08759065d15065c18bcd182a301427d8c0c8a1314145de4355822e06e4282835517051416405832e86ab2f3411680ab0eb648e41f38bfa81970b840f6813301a61874018811b09da032c70b8e1d1b82383c1aa8baa89db2e5c6ad8da91b420e346cc40cb81a604cc08b806480630b8410680310b0a032c02c4065853613845c18c5d00ca32ca270c4e1177a12ec72e44e1853612fc25d9021065d12fe60a8bfb047612462dc83e686a704ac5e6404986a60122247c1171899034e17087ff01a6189c2f244738b763cb2234c11b06be2f7a1f1c4010f5e0f8a0e3c27f038d070e14281c30b8a3c52201cef1077f070c1df831c820b48e408243f1847e0aca1eac41907321f3a1e5c5dd06bd0ebe6bb806f17bd032e065876a871b0e5c201846886ab0c741df81e0862315cc31c84ec860b126c3a742d788e60cfc1c2835484db126c19f838510bd080e07581e1072e080a0c7c1790542063a10fc21f04664a0a10fcaa904722bb204fc29b013d07562e38458836b08cc58841318b1e0b02092cab704662c4a04fc233056501ee03d86b10d5a2da203dcb6b0d6e2db203ac1a907a9019611d832e808b0754022806500ea2c643568b4280eb0754022806500f6019403a828b0aee05e404f811f0ee229c204fc5770f361ab408f8a8280f72b643568aea80eb2b043568ad280db1aa45934065823219e40328b19158a2b74549806d10560ecc58380ed0e1602f403e8b3680db1adc59f4065823e01941d9806d15761a7c5448a6b15ae15dc37b806f2472076c29c85bd15c6123c20e87910c2e16dc2cd826f0cda12fc408406d823e027c1d9811f095201b45438abf00ea2b2c247841d0c2e0c142c78ac708a60cfc25183e700fa0fcc38482e3036901d6140829b0a7248e43ad82b30466)) (q (ReplayFast.packedGroup 6 0xe39c87250382097c0bd817900062eaa07cc6a724b2116c228865d078d03de6638cfd1a2a2e44362832e81970ab415981370ec20004316831f02ed0306401809322ee144c373409386764bc418080839e4236047238e911bda3b1433c812a802f01342d18683049e0cb415781ed0d4e116c2288019002e00ee07080e70422170a00bc019049e00e401d85a70d420064401811b01ce0a548ab820b0ada16340c08513002e0cec936830100410136026804480eb30e40af8d4a80b745bc0cc9168809b006435085a70b46200c026805b03c604fc218880b02b619d42fa8fa1185233ac22383d91a55016e00c86a10b4e168c401803900b60bac03a404d8032168c401804d25d2202c0ad80830a22112c2c6408380321a842d38fb722ee3e8469a8cdf1a4a342c2e38314809b006435085a7100617b404182af00360132041c0190072168c17585a700eb496435086831f4233443b6811b0432005c14a844904ed016e00d8fa0807300e469a404d901606cc8ba91b523e61d440b380398d3a33f2012cd35198e337c68a8b910dba349200cc019052220040124037822e2c82012c037008a045c01c8019004a14540228413054a176c1258fb705b20a44404805b192a3cdc79f804d1e0d016e00c8025007214540228413054a176c1258fb705b20a44404807518fe3bc47748ec5009b02e4302820e8073009400c83a90181007e069829103b201242ce801e804b0094016c117008900960128c7f1da600b45ef835f0dee0c746f2402d82360112012c075192a00b4209802500ea3d1c00c80c10d2e012479b84fb1e7d00b600c80d3004a030200cc02d003235dc01c83c3248e0ab201cc037003300b4026801901060d6c6e08e751cba004c2e94019809a045c0168019009a10c400485f5095a15d492381eb01820274072811b007231fc7698e871bca06a4155867b050605e402d403980ea325479f85551d35006602681170506032c33d809309160f0c2c4908f05be16f400c84c5101600e47438de519fa06a40bc81370e1d00e6262867b007203dc6e9831b1c1d03de847812b1d52071c675403997060f545d54019805a024c24585891002099413383c3211e032c33d804d059200647748c7f17be37947788477094a05e41cb83691dbe0cf401c847a80330dd4124829f01ee006470781c719a500661ba80f9026e08e407f8ca7193e02542ca913322e600642d286c281ff0a7c0e380131ea503e62068c2881ef09245c18bab0b722e4411c8bfb00fa4422049c283009a046c0498ee91da62f7c1d781e10dfa1c9c67e81371f7e3792049c04d019601d479b8c950126013408d807508e62fc2065c02d0196122c1e1858905be16f407c835b183203dc77e40f9805a032c1e181331eee3bf48928c19038e34da065c02d009a030409980cb1dd231fc7698de51d0e3b7c15384a300fa12bc5ef81e10dee48e4320810d1de202bc21286170f2216dc17b826f04ca016493540cb850601d43eb8e9b1e6e32546fc8f2d045a06a407684af17e202541f380f90e0900b6016804d006e046c5cb8da91ab635dc06587db076216f46cc831b071a03fc6b440379aee01d46c4402d805a38ec738803701060ec481540839c7601d4729402d809a045c0e8804d006e046c84780831df23a1c01683b11dfa379411e8cfc805b013401b811b0106074463f908f205a379474381a905463be41958575005a030425285fb06fa204c6a2402d805a3bc41f48ede865705e408d8ed303520a8c77c828325623bc40d080c10cf6016a041c037009a07441b183b10236423c0418eb31c3a0cac7c343b18b120b84400820d04ca167492c85350b51020e35880831c410d8e20980751e8e325435892b10182068479f41d1809a045c0e88e1d03a20d8c6f2437582960d9a1b1c6b106c505de1908176818f334c0638e0486c7074401b80311c41074601b803103a232cc25f8f8683a300dc018808303a2142218ed2391f99074601886b101073bf465b823b091d00de01b80831b8240b402685d31c7614b40554083809a045c0418037095e14bc6e941c38b121f6c0328800810712bc8478283006e40b40bc80831df23ba463f8bdf1d0e171423b8095054606a40e881c30e6e1cf41d786330c8a3b4c22683b10b1214020c1c75d0155020e816818280cb1f9413282f8806f12bc02680371c76045c738902b18ba0b846e080651cba394c8ef87db0b1e0c1201bc037095e020c7d98de4818f0dd4922408383da2eac70e8e0f071a385a01bc04d022e100c257804d211e153433d857d0916162440082df04ce09943f280830bba3be47748c7f17be129418e8ef1018e1eec1b38369006e118411487ef07f50c7623b831d072e1e741b185668bbb1ac425f8cb28afb12bc201854d004a3be47748ed317be17140f080950df6182c3808cfc804b01d4012454d9f520a0c77e8c191f0e3ddc11d903e880712bc17082af03da187420185418b120be43ed43059f46077a17cc7bb06ce00dc17c418381560c143ad875d24721be40c1900b07ce329a201c54100ea3be47748bdf075e100a2a0cbf11e8e3cdc1c68f3e895f046c02644139d0e01d474d40939bca024c6fc40c19dfa01d47a5404d95f62c842578413009a0302297ce1d1756147c70740c1808a29f4587848b0b1203045b192470bd60b7a060cb0f008a) (ReplayFast.packedGroup 6 0x6c2ba83750d1600b415880d5010e35fc0ec821d0a76166c17c803b8076421c026d1a102da4592016c6b700361a2c33c857500060064016804d0182009461c8d69029e02242c78d8f00ea067c398870b07cd02266b480bb18710136001804d004a32cc7b091df0b1e0abc0638002809b05e409b829b003234f40018375009a093c7598fe9206101360bc81370536006469e800306ea0134636814f03521c3c7f48fe30782005a026c00306ea00040bc829b003234f4076870f0352013400b85a922ea158483d86651d220c848b6404d8b1e477c751402d800615d46a58e1d026e208c6e980258f7619aa00dc003003608ac405901125d216942d183750049006e00c801b1df636ac70f8d3d0111006e001800f0cf20a1c00d8d771bca31fc09b817901da0a9c0c586db0e4606a43958e87055e3b7c03e92e50b1e4a7c35386270053188c010c45108ba012c1b4401b8006006c007c0d5010e024c6bf800f259a0dd4014401b8d6e000c00c802d01160dd401080c1159a006c97482490b4a009200dcd69029e013400b85a92362156400d8cd0809b16941e080288043000c1ba8137000201341578021018f1eec353404d80060dd48b8804d049d022e00180190b46161c2c081df011630e46b480c1017704fc3158da081170a1c044c13702f201760c58725030500b60018d4b1c3a313409b802d06ea0132016c5a325d200b46e9404d800245c400b80218b4a0082016c5a3027e18ac70b4003805a000a010d19d00521fbc8c281992229000e00180190e22008406b85a700ba000c00c833120063f142b08137011200048b8804d20f6016c18b83210fde01148b3816308620d82010c00300321c448018fc50042022609b828304723b4c6f28efd1df631fc7d481790cf615dc07686db031606fc39387d880430064001803900ba011480187111f8a04dc19880a30112052c350814301763fcc2d4800d00421b8c181804c81131c441988fa122de41ec00087ef0646481c041c0831d8900e6405803880bb08ac00180190662043401cd0030e2201742818d3d1f8600e433c86ad196e03b411a40399f1232d470f80391d6901766bb828300b9020e79186ad1e4101fe133871e80bb35dc6f28efd1c7631fc7438fa9007305e401ac0ed05d9003e01080250bd213540a24003800635fc049808701aa020c10e8019006a01fc045821d056203c434180191f4205140a184d7001e060413b8115052900d60108d35198e33f466980390cf20a2c0bc829b199e076440584470b1e079c80690ef23d247948f890a10db6022401a852300b9024e2d181d88107000c06a8087042e1e7a03fcd35198e15dc68a404d9b023c842bb8f06807700ec0b38173212900ee8e5816521810086010803b02d605d4848403ba38e05a485e4025804a00ec0b78171217900ee850817323e100968b8919d02ea420a010d1f1214205b48d84015a16645e418690aa8007000c00c80150076035c03f8039004a0304026802080ff00ec2d280d7002a000c00c85610ab24ba409f880b00fe056c97880831a2a30a468e8ceb1a56127419f81c48107089c928805b0106061c86f816520ad020e6c483851b1d016e83d830b22d100ee00a8003003200ec0a5814502a2050c26a800d00b600e401280192022020c19a83030b52163c07c80c0810749b493f833b0846011202dc66f0c2e1864936880b066a0c0c03f403b802a000c01d801900723abc03a8cbf01fe03dc026d011026e15cc869403b802a000c2d4859b0b3a163c04180ff1d5e3e8403a87ef02b617a400d81370c322124000866f009e016c28b823902220cd476240258aae39ca010cf490e3a3b4a00ac04d055e006400a80d70b4a07b4353929f25d2116c228821504b2095c01d811b036613b401280211ca6370471d84e118b9008609b91a722ca44640cb80c6802b013400180190196163c2ce81ed01ee020c07f810d04ae046c07080e701b60304049814b03ba0cec00a83c900410436124804481ff356c72e8dc123be317207ccc8b1bda477c78640f79b123cb464a91df1bf1032e00185a8804300849788300812704dc04987ef259a010c19c83dd1e3503063638daa812704dc06087a5069e434486c816d20a50136001804c8107331c6148cd323be347203fcc8b01da020a026c24d049e08ac00c811b01ce036c84780170b4a167403f809307820132049c14b03ba024c30b866c80ff356c7298dc11c7638b45de82a1065d013600c855d01ee01346bb8ed31bca2f7c09b817908f101368ab908f0032157436282b30eb61d7491c86f9009a020c06583f501fe4bc4021404da2ae01fc31b868300320bf419d804d0c2e12ac3e882f7072219b2026c6c501fe00043d2804d201610443d985cb07260d3c416404d83ca2e0a00bc5a90cce19842ac855f24b20bec137827108b6117418c82bc8007006402688030b46000c00d92cd24b1000e022801700060132060c001111a04dc0378bbc800700642d1813f008a09242d386a1100608ac2ba869902360384073855d211e03041cf80f722ae03e414b800325e2020c02180ff0e0a48e437c875b056635dc2348ed281ff03fc09b810c80871a8c0004003a11e18dc17e9207082249b43d987b50086207436086bd056619e4376875b0eba04a4427923901fe000c086cc3900ea07ca07fc18d18b9))) (q (q (ReplayFast.packedGroup 6 0x102c5ed408987da3af2033c0611b6e042400f806118821264044829d0d721acc6e28dc703d60d6c0998dbd1bea36ec6dc8db5070e019c6df816f87fe02ea033cd3f06b636e46dd8425027e185c2db84ab0b1e019c12e87eb173d04260308dc30d7636da078c2a3017702e419b4061811202ec00f806108de19e435c86ab188637ac21d81571bc2378c0788109054614fc6e44109872e0ffc24c80ed02120cdc38287070a9249840b983e081e302bc05c88311b91018605d80890876022405d824b003e05ec0bb80f1032637a4709829d01ee05d40ab8e1b0332375c3648061015e37bc0b78e08833314e405c8707066e49841a682e31c120e245c78dee82af092c2db8157027e065e2cd85e28327126412582910bb60bd40f8848b0aea0ea47db8253032e1acc0c98bb0832f37845d18ddd031a376a0c9cd511c2a37fc6f8818d80de06061c5835682af10940ab417b823602220bace1307fa102490d8def0c2e064a078cc4318a21acc1d48c52817702ec34480de8177022400f817502f6037c07881810d2e02ec70c40f18626012426986bb01e105ee6278c51080e102c6258313189105d600f817b02ea037c34b857b1bea06046f38e191bf60a743598e2501a6375405c877d066d060634b86bb0d5e378c6f08deb09f6034c6e4417b81be01240bd80f11bcd05ee02486bb0c3505de238846b174d05d662186bb189d022656a808915b21acc35c803915d105ce1b78dde82e307b40d1416f87120cda06fc55b0d76037a044cad90d762b9a00fc117003e022456c401f822e007c0448aee82d739043578e3c82870b94908401f822e050c044816b1646007c0b6c6b5164905ae1f5811514e212c456080d1199e076426c84d50abe0584581858f05422aac0a790070e5a1be41af8b190b0e0d9c01282d10a36018c21e915682d318fc6bc4143822e050a0b3c40f080e1014763416597b20e245ea416387fe101c603415fa3161eaa0a8c3ff080a3b020a1c089028604545384143811203ac23884650d2e16645d281f1091615d40a48b190fce2c7c5938b1d072e19ec560806f16360e1c36640ff87fe2d62044c11701fe022456a40ff8d76045c07f411197760ffc5dc40ff811203fc0888afd15e6333c08a8a6d05362af410f832e822303fc088812f83b2021c29d82b105c21502088c0ff0562022425886b91cee1e4415881d901a2333c086859d0b3613642af8587010e0354953824d025e0be421e8676821b03442c382d506cd03fe04486b31601022604481170d662bac00f86b915d103e608b814881ef1acc35c8e2681e31acc71240df8d72388a044c6bb0111032e203840b1805022604481170196007e1d4801e8197045c35c80cb16d20a6c667811515a22a04092832f1681032e35c80cb01af1ae45b440cb83b216742cd8087056212c466780d107d61bbc0b0855f0b0e079c1b38025025e146c8ca843d22ae343468f838922f1022606581170d6600e404440cb822e031e35980c18d722db205dc3ff1c21022e35d86b91ced022600f8b6a810716f415d407588e211ac603405d8d761ae460d405b8ede0d7a026c6b30d7239ea021c77f096d00ee2f08fda80730ea447287cb03e22bac5698a8303de2d0a01bc1a9054241341b6402d854e0eea011c4850045005e14e81c6801f0004350837a800700640079003002e00dc00140178032000c00b811716c9005e00780030d5a045c5b34003800631fc0078efd1aee14146f24003801e006422b800f00323f140018f891c3e32d40098f62800700640078fc5026e08e43568e21196e005c00185a90b1e477c7b2401b8e5e1d8405540038006006400780390d5a005c1ba8001066215842ac808316ce028c124917120f6016c345831706421fbc16e917522ce4c6c0b140178032003c7e28e2102f234f42ba805c801f000c00c801b1ce638ec66f801701aa021c0498d7f001e08741b383750d161adc0838e710cba00ea00bc01b1c76006473986b71ce2005c02692e8802f006c66f8dc11c760a6c6ad817918ba006473986b71ce200b44058043009a370466f8e2d029e356c2d480170ab2056c8d8818721bd010e6e08cdf1c5a053c001829b1ab605e462e80191ce61adc738802d06ea010c026c58f01fd010e2d480170ab2056c8ac402d8b464ba409f8e2d1cd2053c72e807d1f4a1902012c36725260b541b9401b8006006400d8d3519fa1adc699802501aa021c0498ccf07d6034405783670bea34746758d2b05aa0b4434a849b1a4a342c3a3839707c5009600d8cfd003234d435b8cd3198e00946148d3325d2125c68e4025803633f400c8d35185203b46698679198e04ac675401b8006006c2ba802d10160094808402d8006006c2ba8375003200b46bb8efb026e1a2c02182b101aa021c6bf81d9043a14ec2cd82f9009a494a021c0191df619e46f28d7702f20a0c09b800318fe03b4153870f03523a1c15780891dbd00b6001801b0aea0dd400c802d1b5604dc03a80d5010e35fc10e92a71f42037c19c80431e4101d600c802d1b5604dc00d85750d3232d403a8019196a387c1578f63000636ac044c497018d01d607680030aea0dd400080191c3e0a6c6d58d3d068e1d4475a80750d7a18dc1278fed025501d60d480ed02f2206c40f86490f320e3c03e819b0e5a1ce482681cf0cfe13f42bc402d8006) (ReplayFast.packedGroup 6 0xb3c29b84850b1212e41aa4097812e2f02107c38b1c89050e6438389191d03d6617835f18ad025e09b8b9280e70e240a14023859e0ccc341839909563fc403982f1012e03d40114073859e3fc419982f100e5082e2178fea840f0ad46f140a1814235cc8058d5281430d7c0508ecf012a38ca0ffc35f186907ee37c835f0d663cf20f9c2af045107be8058eda801f04dc00741e9972a40049228b8c83cb2de48058c7a83bb0d6473f40a981523b32011c48508ce0d140114037854206a42498231080e17f401b8207089a1e5a028c43100a1076e116823b179d07663fc853883a3367c1ff8da6838b35cc1ff8d748383070422a81c4800b0a442ed82f508a60bcc337870d0009058e3fa8d748197058c0658c0e839f3b441ff8ece838b368c0e0c3ff080e366a082c3b7020906fe36f8ed883670adc5af41a5953e1ae454741a396c21acc58f419f95421acc547416d81fe2d8206bc16d01ae2c8a0b6c6bb02d905ce33886b902e500e60dc803883330a741518b02831b124c1f241818dd61ae43598f2882eb1e8c359879282e71acc7bd40c1908a030459341718dd21ae43598f6a824b11c42368a74820b01041dc81e881f70c2c90a40e98a1e1bfa066c7b1167d0286144847101f500e600d8067003e028414d86bb0d721acc0668039153e2db456884b102e22c4c29c92390eb6049405540cd879e2a745b48b6b052220040698697167e173c5888b5101720cdc1c38b4a8143006c033801f151e0a9c0668b2301422114593817501d102862bd88e50a2a2c645608a711ffe0282074cb1d072e11ac1e784b100c62a3c0768493075205c45928b03014219e405c87050e0e152419b9261069a0dbc58d40cd8d6a1abc5928b270d2e034c58e84fb160502865478539160500ae24c83e707121bca012c5590b4a169c3e480268037019c00f801b004a00ac05080cd01d204148ad81730d7236920b9c6b918221acc1af8f830df214fc3ae8d2f013e3ac2082c2910bb60ea41798575020a1acc6d341058f361acc60940e98236041453d80e90522176c17981ef1595041647280e98d722d7a066c01f0036009401580a1019a1ae47a140cd87521acc7a240a198fa3b4458f824b0932028477a843b1dce046c5ee8d7500de15dc0ed81810b7a3edc76140a184960a442ed88e50d2e0bcc7db8d7517ba3b9c2ba818d1d8500ae0128067003e00ac05080cd01d21aec08d8c0f1b4612ec7ae40e98d7632ba066c6bb16b90286015846d004a019c00f8ef318fa126435a8ef50d2e451415a92390f861fa425b402b804a006c31840258036019c00f8149004a109416c817b0056028435c86b30942046c3d187bf09763daa050c02b029210940bd82d90942046c05086e880570524212817b05b200ac35c86b31ea100ae0a4842502f60b642a740258036019c01280cd0d761ae40158043020a01740748dae820b1acc024878300921acc2fc84bb0f090336012801b00ce010c01580cd0c5205a4074c35f0dee48e41f38564819b00ac02485ef014302441f3933d0dbd010e08d8148805716cc0248052804b007c01286bb0d66064c0248cba804b007c64081930d5e0124642401b80ce006c24c802500561f2c05086b91ebe0f9c38292390df21f0c0668c11008610ec5af4043a46e02347af804316be092c0638f1d14420b0a066c7cb02362d7a050c0a108762c7a050cee70f963bd4139846f054e126476e807d07ce1c1438492390df21cbc3e180a117ba3e4c0468b1f0496031c7618389081212da063c5610872481c33a92a701d10286258811b02e235d4742809919f500ae012802b0d761ae42bd8f7e808711bc2358f6e8057009477986b50af63bd2012c01b00ce00ac02186b9004a15ec050819903f6031a050c57b02e5010e015857b004a0a9c25880430dd21e4c03e83e70f7e47d438481790e5e02843558b2701463a3404c871081430f9c384872f0e1601f415380ed164a3c0c051867b102e1654745826303fe0692012c57b01421aec35c915b00ba36bc2b281790af61aec258833103da1ae475c84ab054e01f48ef81050b1e1bdc3ad86a705f6149491b80ab04de0994310804b011a08ac01280cc814315ec2b282a700fa0f9c384872f096215ec19881ed0dc205a404c8d010d6a33fa04cc1790c9900ae01580a10132066635986b91f2215ec153849902e61efc7b58f7b02f201f41f3846b23be1c2491c858f0e5e1f0c0cd814d033e12dc2048198833f0e240cccf290ac20bbc02585a882e73e4427386170b6e055c09f858f0b36009c2af86cb04562b4405591df0eb63a9c2728d1e813315ec02187bf0dd20264355811b164d02662bd80131e05010e0ab813f0b1e2b048ef8b1a80570a3c2bd84b1066212ac294856507ce48e43ad802b0d761ae46d780ab23be08ac5b4858f01321a9c26882fa805715ec08d8b250d6a2c8a00dc067003e15ec00d8c7d0d7232c200dc57b032612840f68f9102ae185c2db813f02f600ac2c7859b07fa10840b985e3004e157c337822b00861ae461e8c2b18e2006c3904043892a31e46328c75184630c41c480430e41064e2d886bb0d7232e20bdcf910c2e16dc09f859b0bc6009c2af866c82ef11bc2388b8682eb12c401d417388de11ac655403b8a52048a015c4ab0c2e17540158399082e00ec29083f324e6498c339410997c2)) (q (ReplayFast.packedGroup 6 0x10410f416d986205e45bc80eb19060a3426e8493080a0e2417284b70f861f1437c816d18ca0abc0f1866b04ba138c3dd86ef009505b63d48c830cf2124c15086330352045421d8c7b072e0d3410083de8067001c019805d02da1aec35c85b301be045c0c98daf09761cca0b6c0070066017407585b301be045c0c985650926021403e83e7080e1c243478eff0da2142c1e884f482c70f4c1bf4155892612dc3e192390a7239fc01bcdc9010a3a02019c0330876078c01b80070aba058c14e86b9000e2fd4249815500e208ac31e810b8a72042c6eb807d1d4d055614e8127080a05520b1c007006e00cc0f18159087610c45fa849302da15845c7833b05c6052c0b784b50002063c0b1819f1ade38cc09b8cf482c70f3c29c82d702c5067e38287090df21b44054835f09ea01f46a1418f972a2ecc09b8b8c82df12dc10f8cf5070e33da0b6cbf509260f3c38c84b7080a0ad41588bd51d924aac6b641598f861f1491c86f90a72077203cc219174500ce01b800700f21ae4019856108720cec1048493079e05641ff824d2436367479d84bb1ead056610f8d191a3e021466a403382062fd424983cf14420af425b87c30f8a1f1c91c873f0f521be42ff80d90c5e00cc5ff8f3106be364a0aac493057a12dc19b87c3017248e46eb83e71d4d01e601b800702aa158421c8b8f06760d44947820900f20f3c0b6915707fe073c90c8bdb02b238da0b6cb8d1a0233640ac8cf482ab2fd4249815102aa4ba438c858f096e1f0c3e292390e7e1be4054808907ce09b46ee4159879e06e405086f7247214e40b186dd1d0505560a88bf509261c640eb84b70f1e02a203cc24b00e100de0038117006e078c21d811500f22de463b8c831886319461880eb031d00de003811717ea124c1e78037049201c40a181550d722e1c64c909907f105560ac8c42806f001c01b806702b21ae414d8b87193230f40aa8c7082b32de463b8c830c9630c20aac32f046630aa08acc550d72318201bc03700f31ae45c38c99187a0ba4638403796f231dc6418c7b0dba30c2003c0790786124c1e78007006e046c08a86b30e2e2bac5a187bd02da02145a7411580f2046c01b83c3000e2c9c56c8b19163611b402382ca806f001c08d8115033d001e03c821b000e00c43de86970236055401b86bb15fa18ac588403795de00dc56c4155951e1aec54e400780f20f0c249811b000e00e40aa819902b205bc17a8af715ea0bc4579416f84be0b3c56b816f15c10bd600383c30c56124c5838b0905e22c2a0acc3cf04be12c458d80631606011c078415580f20f0c10d811b074e16f454b8a93152a0e1c0ac815485e7124c74e8dd51d4a3aac178c3ff01090bbe09b871085730ae47818de906fa3a2a15cc6790d5637ac3298e8c8487124c1c482e506220cda03cc11b018201e40c4415382a61ae435d8f2480f3045408d80790d72090c974858f04af06945748b4d23be2b42121c6b900720694589862b15fd049e74a862b1c9101e603c811b0072045409382b9048619ac3dd8575034a2c6c56c8b2515de2c741f3870306d5090e08a811b034a2c0c592867901da00e415185390e0a07ce56c8aef0ca62b02093c11b00f2045424683cf0962090c974866b0c320974093845d0f7610f41b285a10096141c33685b5001a004426481f28487046c03c8115163600e412b8b17080a0e2456c802b00fa111423782431d150bae30a8f9c85af338c09b8e2884af315463a8c79184630c41c4800e80f301e40c4c11b01ad021623687fa80f3046c01c8115034a01e435c8aff15d22d04042858f09d22d32042d2e90c562c4a03cc11b022a069412b803915b22c945778b190cf201e458d856101da124c03e833f010a2c0c974861904ba163c2cd8381085a1e340c48b1c810b01f415380ed03521904382904d158101e608d811515b2095c0d28b17080a00ac58d4047870e2c62019c0330a720f9c6f78dfd1bae2624136403398a232ac64c88d3191a0e5c16382d7067e09b417283e107be131c1d583ad064e00cc1bf85910b26021402384fd0b5a01e41de41d7a28e124c0a881d719d90b76956834c83af48e41e780ed22fe14e433c8e7f03ae3a0a16cc397067e124c33d85490f1a1eac16ac39707fe09b4172869b2269025e04b8b9c824f4ba4335861904ba166c3dd81270ed6012a01bcac1160600dc59142d1963a29c40f08ac0859f2b741c38ade859329d41c38a76858700e400f8a8a857b0fdc78483891e61083e1078e4d0712390a107c387041d0aee64883871935031e76e83ff1db501c67db823500e2031a15bc4c51bd60a8474642b59d7e101476e42b19d7a1014768414382860e2c1c38c88855b102c71b42ab822e06f2152d2390ef10a561c48bea85230b1c265428f822e2e22011c415004501ce2028072804b157c012428982922cea143c2851cc909de144847884c70a6c1f8405d80ba18a204cc2a10131097e3438044839b12640e6425d89be187212cc6110739095e2e48044803706e400d406183720182129ce67026e34a2127c4992075093660483ff182108f65c083ff16fd08d62b08ff2843f15849038439043d08a62b08ff30296481c21c8e3919b20ffc10fc7ef22ad087635d8d908433019c8058de0806f03b405c8036842b1be410a863f2305085637c835f23061ad476b4211885e) (ReplayFast.packedGroup 6 0x19a03ac0070d7601c4238829d05e602e429c83370e0a1be403a8f2f06be364203ac53924721d6c13f86bb070e37ec04f8d1680e301c40188697179e18ac5df4071879e01d40658c07072e2ff45d68493010a0f9c5f987072472200493087c31732099405984b6806f01ac00e800b05c2001c0388037100216242bd87db04ca0ec43f282f8806f02042038471092600dc018869702b212dc05b8e7f256238ca05bc69700620e1c74092b11c6900de040840708e2124c01b80d3016e01e425b83871d9e0e3471940b79db60e3471a4037806e0a4c73f4037880e124c01b840708e20a8c05c84fb09660cda040c3cf010215ec3ed83b11c7a16f48a288271dd5020676a80b70102379a05bc03103b23a22040c493079e45140428ee080e301ac00e800b000e2f840408bd70af62e545d98bd925622f0c0388497174502065d18407092602145ec4071855e0b84353830503be11442c282de80d700740058007079e01ac35d8071010215ec3ed812f0762317c2de8ca5104e32a2040c0070016007403586bb00e20f3c08b8c9701023294018869718de317c14c85e7187502062498c3b08e20d7c37c87c5096e0e1c6504071822e2e12035c01d0016001c03580710af604bc1d88c5519020e3463d4071800e002c00e806b00e200c434b811718aa30c46408741188631941af85fd046206a437b85f7076a308a038c007003a01ac23883cf228a045c3a08c7909260e1c25b87c50df2463a035c11716f10076005800707520d6c0f58133003a01ac03884b507fe02dc0408e9f0c563962040c3ff0102019c6ab84bb1c9d02060618d671a8e361c05c855500fa0cfc1e98080818718ac74c84bb1b9d02de1ff83cf022218ac5e44071853a2fbc05b80c3018e036c7268d55041e0e9403840db81b63a5c6b28dcd1d3e07843cd8397012a1bec1a5928681b714e4116912d247238040778d8a818f2f1c3158bb68187124c25b83370f8a02e437c8e2b178e402c74f40b7853a02dc1c383890186031c2b084391fe6481c104928f22ae3374673912d1a25031e7218f05225a3a3a061cbb50c562f1205bcbef092612dc19b87c30f8a02e491c86f907ce372c0338ba11b9e07846a0406b97de0f3c0ac806b07fe073c06381c517b612ec6f0406b8926055438c85611fe608240b7401d80160d6c00381eb17de04cc1d48493003a045c03580c3096e050c05b807116fa30cc64784f70749030e1e783ff047a32446348c3505d2316205bc2bb070e2dec3a58c57038e3092035c7c50f9a1be43b2806b246e03d404a81ff192101ae5b88b7316ee2dd411680aa803b002c0f5835b0752001c00e8561171e3fcc104803318f6308c034c3ff043d00ce0f38086803b2fbc249871902a212dc3e286f9022e138a005c01d01be002c00e8033022e064c14e86bb0d7201a475c856507ce01f438492390e5e1d6c6d7825d055e05e405592e5033608ac2c7814d0d4e45ac01040698016007400381170326017413f86bb0d7214e491c875b013e34e2005c01d01be001c019811703260a9c02e847109260f3c0b491f502f2030c37082af0aca0f9c382870724721be493087c301fa483c0358069011a03c41059145096e002c77683970167477c2c7837109de4962005c3cf228a1be42b280eb092619e435a80db0252147477580b3016e0e5c805800b09f206b41b785af07bd03c60a981670055030e00e816901be001c019811703260a9c02e847101d6124c1e780b90a721c1438386f924c2483c04680c30416451419b80db1dfe15c477640db89261ad47758397069a13e41b78564818714e4383926101720f3c0a981670486159200ec033000e036c35c80f104920abc0f192e90cd6186412e859b08b6114422e82250216030c1b4804b09920072085c7c1109217c402585170b8103c6078829d22b6124c0858707247249843ad8127087201445c782bf05c601040b6821f19de349c05c834c82db0f3c1ff921b1d5a027c693412789260a74085870724c205b4093847117d22f445ff80b90485049e0b68493053a042c91c87c30eb61c1c93087090e5e456c25b81271d4e382404f8d1e824f0a741c481271bde3a546c1843b00fa02e478b92e506e20d320b6c3cf080a288421d812681e3456c08b83cf02ee03c421c8051057e42640c78c2a81e331446518493191a10141c484b70f9a1d9407892e90cd6168c3dd40f198e2027c61540db8066001c1e784dd02da03c42b0843900a22e3c15f835105c64a3c020819f043e12d4063807901b5067e6718cf901720b7429c40db892612dc1ff8de11d0633e405c814f020e036c8a840f1892603c412481e325d219ac30c825d02a2163c2cd845b044a16f40cf8bd91db60e5c22c853f1c69067e26e8079096e0e246ed91df1ad901e63e187c524721be41f3807881e303b426e8347092603c45ec8ddf1dc6267c6b88ebf1d0247d415381790cf202e429c87050e121c1c37c851d0e5e498407e81a9035601ac0348e3508763b6c1cb834d09f20b9c1e683410ad21c8467b40f181e20e246ed8d6d1cfa0f9c03e87090e5e026467940f189ba067c764867901e1067e2498405005612dc42c8dc881e303b426e8bd51bb635b473e91f5054e05e41f3870501e214740a881a9087638c20b6c0070066045c63c8c4302da31d421c8051057e31ec1ff8c23031f)))) (q (q (q (ReplayFast.packedGroup 6 0x12dc3e286f9246e133c0288e5701023582028c25b03f6367a026cc0b07fe2f040268c0120022e4c04b821f052a0002026cc0b072e0ffc235849317ee01345f58561087201449038ff304924a3c104915717250136235838b058e12dc3e280d9075a0eac0e581c9000208248e980e72401011e0058047009a1662031c58901061d5c8cd404d808e001c007804d248e29c458c8ac1095a15d40c88b1a809b011c007800b000e0f3c2588063009a122c2c482df0b7a29c45778827163901361e784b100c603142498b1914e22c9c5778b1d10520b44075867b072e01d2023c00f0016011c026808b096a01aa045c00700160134303800f008e022c10880530bf20d7c37c87c508e2124c3ca408b801e011c005804d2336020e03583890bdd0206238852680d705ac2fc806b026e00040a286a109aa135c106406b9a061abc67f404d801e011c243800b079e1764218809d001201347db852b0c6a01861cd80e1078d0136023800f095a15d404e9247000e0f3c026847100c210141588d6d03220ad2030c4930e32055425b87c5022e1be48c8404d813a491c2498bd717aa11b4202838b022e12dc0ac8b78808f003c0058007079e011c245858905be16f4026914500d2181c1cb8080809b003c023848b0b120b7c2de8007079e162c0a2804d00d601841ff839708b208a2035c5bd018a0544035839708b238c4033801f1c6a00ac3fb406b9c6e35cc7608edb19f20e24922404d976607a40268164808f002c023806b0bf1020622c816a80d7011c003800b0c0e03ac0348397079e451402980c5092601bc035867b0d5e38f404a81e100eb1bdc37d86f90ace1e843e28349096d01ae72083bf1e0101a677786af1dd5011e00380c5079e011c2b08ff3058a082402680a10df61e8403083ff072e0fbc11440619c6e35cc67c81370e6a087a026cbdb00d22e3201fc397007d011e00380c5008e054424980a10df21f1438c84b6808f054400380c50016124c5eb8bdb17ca2f541c584b70f861cfc3d482d517b100fe04a928903c100c60268542801f002c06084b100160cc4007843b001605cc1ff84b10662003c125800702ea11c4028803f0016045c2508181000e05d42388171005603da007c4b100160cc4023803f0d661ae473d87bf0062003c7a84047801605cc0038175007e1ae43598e7b0962011c08b84a0808f0a740e38710807f12c40058331007e10ec258800b066200fc125800702ea11c40b9804700a30e5c1ff856108723edc90386751fe616f417185f5058a057c89a4047801605cc1ff800b030200fc0038175022e128423881710056018201fc03f001612c419885430f7e011c0b9800f80a20604007838902e1011e00584b1066200fc3df8543000e05d408b84a108e2124c1ff8397225a402c04a84590df61be42de85c70f421f1474583ad096e092438890011f6e04dc0c0831720de038c83f403f8016001c0ba84b10662153c01f824b00d605cc023835f0f7d01ae125815c808f1be43e286fb0f42002c003817508e212c4198849307fe0e5c25b838b030215847db80831fe500fe00585430063002c003817508e212c419884930f7e0d7c37c87c5006212d420281810ac23fcc0a582ef000100c62588331096e0e2c0c085611fe6052c10f8710801f003c388401d81161542005c00b003a001c3aa401d803a001c00586bb007e011c01c806b00620ec413a80cd159e2b9c038c6f9030501ae003800b003a1aec01f8047096201ac097812280d7029c1e78b51096210fc53f8493167e2d5457e809516962b3c7ec8202808f124c1d4835b03d604cc161804700d62a349708a8708be2a4a035c3a903d6029c099835b010e17d406a80af0fe62c245838abf161601bc10180951f4d011e161827b024a124c5358a79059229bc1ff822d008e12da01fc00b01ae002c01f806b003a001c00586b9007200fc5408471006e15ac2498b41034a2ba40688ccf169a157c5898387045a011c25b83fd080a01c459940478536130201fc00b003a1ae40038a81007200dc35c8ae916ae0a6c0e38ab6803b002c0038a71003a00fc03a80310d2e0ec413a825116322b040378b1b008e43b203acb1d05860e34591403f8d121a64249863707520d6c0f586bf1632029c58d881b10722a3c58e82c3158200cc0688095040613cc2af867d0cfe3f747eb85230741007600580d70016007401f83fd080a2c5c0d2856101a201c6169833a807f002c00e803f00d704340d2403f800e002c538803908e203ac2498ad9034a2c94667867916362c0c02382a1096e07cc3e2401d8016001c00e8a70806f007c08a401d879e12c40318b25163a0b0c1cb81d48017001c005801d00d600dc35d8071007e0ec434b80310d76124c0408075096a02ec05b80b2817737541e58d4c816f0cfc1f3807d09761c246b58d5d0da2058c2aa4075806211c403a80b38d2e00c4752862b1cbd020635d88050c56395203ac29d092602141c380bb1ba900fe005801d00d600dc00386bb00e211c41e7803f07fe38440e08075239e1bdc91c83e71ea901d6170806f00ea3ce201fc2e1007e01d640085890af601943ed403f800e1aec038807501a600fc79c8dfb1e5e16ec72a403f88e2124c01f8f551c0e397c1cb900b012a1bec37c87a10f8a0eb410e84b706961e6a01fc471070e021425b8e11007e) (ReplayFast.packedGroup 6 0x1c5eb8ed91cfe33d4075800e800f00bc01b80a30062046c07282b702f200d45e1800719c500d60bc8039050605e409b822f04ee2f9401a8b788073340c67c8b8d0cf61822018c02f006e028c3428005003600c415b87bf023605d408b80eb09420ae438283e702e100de002802f0346001400d8039005e00dc8009247078600fc35982ab1cde304c7b881c71a6100fe0028e391aea3b7467d8137000212d41c4821f1d8500e6002802f0036068c01c86b3055639bc7a2811b1826369c4338d30807300bc0028ef71bc63b4401c87e318f900e6002802f022e068a01bc27304c100be002801b005e00dc1ad8133007e2c7c08e8289168e2c345658ae3007208b457c403981560cbc3ad8a7b2472086c1f38a98806f00bc01b83eb027e163c01c86b904ad00e65478b1b1582477c56c4037805e00140d9402f800a006c0178067003e046c01b835b007e35647288e5b177612ec62d4037800a006c0178067006e00e4153813f0b1e015c35c8e6100fa0f9c384872f25ca357a02bc13f0b1e019c1538e3500fa0f9c384872f25ca354a01cce390d7239b2017c0050036045c08d803906b607ac0998bef007e015c2278383031a016402d806b0dee1bf491c863900c237dc6a48e031ba23834017806f06360e8c346406187ce0182035d00b0856365c0378f3480c33cac6c685e71d41016e5d48bf9084e2f2a02cc38318d6324c61b85e71701015e00d8c7d17ba081c99e80a0807f16dc3c8826f04ca096402c81b70b5500e608d811700721ae401f84e7027e163c2cd851900ae016c6eb8baf1a9e384c0d4822d050e04dc66a405b80b601846c98ea700a23d5a030c3e70e0a1be480591df1b39016e5cd91df17fd015e6388cab187a31445c38051845a01c4805403f80721ae408b80051962386c6d28f5f07ce477c91c858f0eb64ba4055822d1d6100e608d856b022e001401c84e7027e1e442c7859b052e146401f805117c637a477185bb1dd901460768679009a2e8c6e48de10432350c0d480950b8e1bdc37d86510c66182c40681d3030a0daa026c0ed009a2f647408d711db606a40bc8077201501361f387050df2477c023cb95201635ca01fc56b1886320c6188c6516f2079433c86d8807331f477a8bdd1bc603b415386791aea081c38286f9209a402c0d48ee703c63a12017c47100b500ae09b81a9045e0a1a007c22f05d90036116903e80171f1403c86f903de38d2004c2a703f1001e09b8276800b002c00780090af6001434b800717de124c1e7800d0d661e0c8c985f90d6615ec029878b06bd0036005800f001215ec0028697000e2fbc24983cf228a181c2fc857b00a60d7c37c87c50f2900160048039000e002c0078009001a00ac35985db0a2a1a5c2bd824b1f6e0014017824b07b605445f78493079e1c6416684b70f8a1be401f80a8805f022473e86f72472045c29c8c74805707c42ba85db0d2e15ec5f7803904963edc002802b080a00ac01c824b07b6124c1e782cd005e3ccc1c4803f80e6197c080402f8716020425b8d9f05223652015cd851e160644788400d801e00242ed8697000e15ec5f783cf001a1acc5eb8a7117b6092c7db800507b62f541638bd9059a107c16c400d801e00242ed85150d2e001c2bd8bef0016124c6058a8317ee2f4c1ff824b1f6e2fac1c584b70f8648e429c828e8013002c02380090e2e0024005800f001a17e402380070d661e0c35d84930056162410887db1e4e101401783890f0900be23884b70f8a1be48e7836706f60edc0c3921c80570034007800b008e002400386b30f06121c029802f0bf20d7c37e86390d76124c01584051e4e12d41fe87830bf2014c03783cf0f0a1a34162833b06661f7c378805721fe0f5c867402f8bf21acc16f857503221e12015c5f906be1be43e284710d661e22006c047000e002c35980090f0611c435d8e79001e124c1e78f792326136c41386f90b7a1f1425b87db0d661e1c0294009808e1acc007800b000e003492384ad0aea00245a18a830fa62b4a004c00d001e121c25685d90b0a10c4004857f00563edc2958061004d00ae023800b001a003c2439247095a17642c28809013a10c4004802b08e217d4135857f0d661fc434083cf021e0e5422d8461073604b421a8bed0ab206ec0a2822b24620acc3ad87630f52191c01784b5080a00047258d85026e343a017c493096e00bc1ef915706e23482015c5f50d66001c5e986b3000e2f042aa828e801b011c359800f0016001c00680ff150600ac2b0803f0916162416f85a90b7a163c5ac88271ac2398c033801f23be318a01fc47101fe124c5a18b5916022b4c0f086f90f8a1e9c25b402b81fe2a0c23880510916162416f85bd00ea2d644138e6300ce007c0158c62801b001c005800f008e1acc026803f091620042c4858b04ce099416f81450b9a00342b092070b5214f492f859e801b01ac2de8075001a0e2473188271eb100362de807504fe11c424983cf096e1f343b2836706d2435c1a1800d004e4a042ac91790b52045c06e80e70cb6013c0de8223044e0acc678822d19c101d678c88271c9500fe0058007008e1acc0268471079e01442b08ff3058a082401f84b507fe07441298000807f087c68d8cc91a5200fc670405180a201ae20283ff1e310146249805100d60e2c3ea406b9e160e1c788405188e2)) (q (ReplayFast.packedGroup 6 0x35e0008da081a7000478d40d180023cfa066c0011de1032e0008f7c8193000464540c780023252062c00118d9030e0008c7e8183000465940bf80022c8205dc0011df502de0008ed2816b000476240b380023be2058c00116b502be0008b0e815700045b340a980022d92053c00116c502860008b2e813b00046b44097800236aa04ac001187102460008d8e811f00046bb408b800236a2044c001156502160008cd2810700046634081800230a203cc00119f901de0008d3480eb00045cb407380022f7a038c001183101be0008be680d7000460a406980023492033c0011721018e0008d1480c30004685405d800234ca02dc0011ec501660008ea280af000476f405580023472029c0011bf101460008de4809b00045a4404780023d82022c0011969010e0008f20807f000477e403d800232da01cc0011e9500de0008f88806b0004710403180023c8a017c0011e3d00ae0008dec8047000477d81211649007e090801d8002011200dc0011ba63a8c2488d68802f0484001c0010005003e2c487ba80170004005400d80023f0a005d043196d001e0008e1d0d6e387a002cf65000312c4000800b0662001c35986bb000a15ec2fc87850e2e39e408b8cbb1c4a124411c8d3a800b001c359800b0002001435d8f8109620cc40298149008630740068117062632ec73c829d0bf2219c69d400d8002002c00386b30d760014006801b1cf1003600386bb0d66002c00080051f02010c60e8f7920161bdc91c800d19761e141f38e24801b001c359800b0002001435d80f91f01001e00580010b32000400584b10662001c2f783c30bf215ec00680630d5e181c0b5806906a6340a006c001001612c419880070af600340318068801b000400584b10662001c08b8c810786181c2bd816b20161bdc91c83e71bcd001e00280070016000400686af003a045c64281bf0dee48e42f7800b0d5e0f9c6f5400d801600040298f01001a32042f780911bcd00360028117000d002e000800500161aec0068017001e15ec400812f1cd6317c1328e5f1aba49e424b8066801f003c0248149003e019c62f8e550236397c5df84bb1ab9003e00d8e6a801b002c35d8001000a06e401582e1001e09ec01781ed0292046c08b81a10d2200c40118bad1c2200346ea402380463d547528bfd045a402c37c875d01563642011c27b07ce1c1437c803520163aac1168022806b09ec0ed802280632e146278c6f195208b480586f90eba02ac61d402f9e822d7408b8caf1eba046c6078e190976368a015c00b0d761ae400080051efe07b406f8eb9045a36bc015819309221cca015c001022e035a011c29b09e1002e00080050016005c17080230092007c0338e3d1c6a315424a800f009238cc003808503420ab2011c01b1c71002e00080050372008c170800b001f0ec40e1400b801e07b40038117034206e424a811b005600bc00580a10dee48e40188ee11d02147c76d4031a34a0f9c26987811bb900be5eb8ba317b20424042402b98ca2de463d851f1901003e00783b1025e0f0c7738c7d17ba00ac805400f801e2f747688007022e35d463e835f00571bdc91c82068047000406b8001005e017426e802b01be045c0c98001000a023c25581b90aca0f9c38286f92016441431d808d0732106401183c50b2e4b8c05f84cc805f00040c4402b8002001406f8007022e064c00e805d0aca0f9c10a8704803b0014007401780360072007c11b000f052458f4001805e001400d8001001e1acc5808007001e1acc01b8001029200bc06080e510021f6c2de853100622a0c5508ab9002e2d62007c037001e00040a484b1000e00ac40087db024600c6133861f01921ff403f8669042500ae000802f0181003e0008ad9000a006c0008aef0002001c015802f056e001400d803702920304072880104f22c9c33d800f18ca358c0098e808057001c01782b7000a006c01b80010292007c06080e5100209e4593867b1606003e06281a914e203ac41491050dee18cc0bc8ac0800f00bc01b800102920f0c060400180021acc01780370146001400d87f1022e001c0338c6319c238bc04f82a50eb5001e01780010d6600dc051811b0d72001c6a88e271bb22ec466b80e5035208b409b82871c29001e01780370002045c08d86b3000e1efc61f8b9d1992039400b8d9e800f00bc00086b3006e028c002801b084a015408d81172462001c072800f19e22e4c0288d28801f039411c80ab0eb648e400781c7195a0f9c7ac400f847202ac3ad92390ed1001e35c86b309623aec3888175000e053c09b80eb007a3f9c095400789621c440ba81c702e5000601780050036045c00080671c8231546a980131c690006002801b005e00dc05180310236001c40081170fb617342de826904f21094800805501ca0adc0008ba3199a37240158de0800300bc0078001172a358c6b9802b835208bc8234001826e000425a802522ad003e6818c2319ee19ec2ca804c800f00bc002801b022e001c0338e4118aa38cc0488e34800f00dc0518031023603940038d43174633346e4802b1bc1001e08b8037014600bc018811b01ca0adc0038b951afa30c46b18909008e35cc66180eb050a19ec0d486f7049e053c11785f70c6602d40588287208e08140be817f027a04ec2df86030779001e01780370146046c15b81790506) (ReplayFast.packedGroup 6 0x1c242a4872f06f2026201cc0b90f6e027a01bc02100321c440a4800b01ce19e40038003027600fc04780ef00a205e405f824b023601c4075803700a2023c0bc81170186129407d859500ad00de02885f50d3618140ce80cd0e5a10942a3851d0cea07d42d291b28017000c005811b000e14fc0108023006d001624880048017002c01bc0370186000c003853f007e0144047801300ad002e01b80190006001c29f807101d605240d782470042039c33c86ad001a002c01a81790046028c21d81cd019603641cb81130072001403e83e723be1c1438487070a3a023427c872f24c209941bb8fc101e617d43ee40378006045c003853f0042008c08b80be80471ab405540218032008408b80a8804300640228003000e02ec29f80370216016c04b400780320cc402e80070212008c08580bb012e08fc049812e800f006402e807f00d60cc404880930042001c02b80c300a2023c03a91df0b1e00a2003c0190662001c35b81330182011c8ef84bb0b1e00a407c402180320cc402e80910126022c00180910032017403f8331012601dc1228020805309741608029253d0086061805100320cc402b807d054e023c0bc825d055e01ac33c91f501d601cc09691df1f82163c31180210581024e12e8d7f01aa021c01985e9042e041c01840918032017403f8091014201cc12a801900ba01fc19881231afe024c0b0810706cd028608b801900ba0244050808b800e1adc04580c10922011a050c08f01de030c028805700fa0264398870b0255024609280b280ff006408d80a900ef02fc35b80a680e701ac03a8007053601ca03ac08f016e192c02840738d6e03fc197808a80230e14008406f88020042036c3090021019e191801080c3152c008401b89d6005e00b800300c2019c115824b048e0fac05d813f0b1e039c05f812705661d6c91c872b0036025404080c50e42043a00dc01b021a0f9c02a87210121019e3c8826504de04fc7c8861700ce19bc2db819680cf14cc287859b004d018620e817a80bf006408d8561046a2e3c3f78107010601dc04280630c96019a027c04f164501661728010809f01b45924049a10201240da8b22809308fc11b8b02808701049174015867200540084031866a0404008402f858e0042015c1570015004600880b502422c5a00bc41d026900460158011002e12a4007812115b62ccc33c811915862cac0988a90805700ac00b802f02422cd2017c05f008600bc00b80592522048408f844100de07b413f927705661d7437c82e10092013c1af81c30061017e0218011002e04841d8801c8087005c01786b70085016614d8017053a0464622404f802e0484561401180560042021c121166500ae015800f008500ae01586ad1665010e358802e8057048400bc0170032013c01740178032005c01580f1008614fc07e402b8142005c00c80430056034c0ab80fc8057016400c80430502032491c875b0056027c0304059822e028200bc0170141013e05a86b7008500be0178121166100c6721900b1e09004659a81210061003e34480110176048434480110176003c36b801c801f003c02785a90b120072027c689002202ec33285a70e75004600880190b12007a008c00f0032054439d926b0b52199c008400f801e0062008c6650cb2099c13287e0801f120c00884bd001e007a008c0110b42199439d40118022168c39d40118aa601d421984370852175c2e6865b0cd2013c24185a324d6099402f87ed023210cc261858f0202051413282670cd2196c2de8429086e10cc1fe92412636004409c807f1f422abc09b813d00e62e2c02c91df16dd04f667c8ce91a4618ac61341379842332c660801319c101ce4138ab0809f120c2d1926b04ca099c3f685bd00de01cc0a5824106d215bc02782211f4233946838cdb063633ca039c073003904d609084ff003901be037812114e504c61f3870b00fa03b405e91df026203c607881211609032629c80c881f70aa416d8692811b11f437c80fb1f2615d4046877506cd03f60a380b481cf0a04145808e81770064054811b017603f408b80e70089016e009805a81cf042c073807704fe027c09b875a825f04bc02240fb900e1c941458141026a062a00ac015027a03ec0a190ac82a3120c00c414982920144154803e82930a7c14d803480e301c407e41478d5a00c20a1c13d061242e209ec01501f60c7c18390ae81f70c8c19080fa802b00548bc8325061e484a080c13d020220fc0a3413d820204f418b82ff215d04f6854830b23f5049e0938051054e030a03ac41d235d016603a812114d10006000805880d701ac07e40b381de08dc059405d80ee017435b8078827701440a780ee81ff03fc35b80f8826f48e41f3805a8267020c11f808a825f124402d40738b460d9a038c0730d5a01c2035c0730d6e01aa096c12b0d6e001c1f3804681d3183c2e886ef036219bc13280e8825701441f3805680030004221401980020062094c0010c9d049e00086c4824b00043ac411d80022a6a08ac001159904460008d4a821f0004626410d80022b92085c0011c3d04260008f8481ff00047a440fd8002305a07cc0011e8d03de0008f6c81eb000474d40f180023a42077c0011d0d039e0008eb481cb000475b40e38002329a070c00116a5037e0008ea881bb000477440db8002383a06cc0011eed))) (q (q (ReplayFast.packedGroup 5 0x1bd41fe84a90c1a005c1d980cf06ba006c00a884d000e006456b8ae3000a02e402c914e8033128c0cc83e70e0e498400c8abf161a2c2c8ef8059072e151200cc3e70e121cbc03e8005003205e40cd400783322d1c5638b0915be2c6c557849f04fa00e2002c00700fa00640108b1f000a2c72010c3e70e1601f40768491017a07dc7dd400795c62b8402c800680332b2c0028ac8802b00741ae801b0952005c1d98a8f150e2a645448a9504fa05e402c8a8905362a344268a85029e027c8dd84630da9004608c8000801b002c55081190155002e5698ab9003a02ac0058009094e2d84593829d093e2bac13e800d150600e458a817916da19e40768103169e1d4c0fe849100fa1c14384858f045608e428e872f1602069c0cd808d029a099413482210c26029401285a8801b047c055400b95d62c9c00e800f0af62dac580823b09222d3a004c07b009d001e1cb8582800b128c0378397017201642b1864080070484000c003000e0084073800b000a005c004843b022e049c00080dd01c6036c06f8069001a03da000c00b003200ac0028007002e009c00482350042039c08b8015004615dc01780010022200c9788030802316a4902920d098601b48fe40018b4e06548dc920500220002015c02d004f00ac00180070042039c0058005002e002408b8015049603a421d8041006e00cc01a8cc5004e13542c3815b0b52163c407808500aa477c0404037800e000c004843b049600ea015c003000e0084073800b000a005c0048117002a10ec125802b006e00ee02f83da806f01040018007000a002412580e9022e10ec0058033006a331401384d502b6041c03c808500aa12440404027849603a401380ad05d619d413782650872010a01ac2710e2a0bac2ef804b004e166c2d44033849615842af80250136435a015c02b005b0d9c0018007000a002412580e90b46012c30a82fb08a211741b2402b8012001c11a80030042039c0058005002e045c00a824b004615dc01791d90b4e475c8e98067212d008e0938063016e03d402980c7001a034200ac1270106023c088809d01ae0254006c49f0071002600680090229003600380050016000c0118d7f010e00cc0068015006201a433181048047038401d80028013002c0578089000e0084005800508ea005c33c800d021a04a408e804d01620e5c004400d9afe021c0b08033002a00c433181068013126c076802d00fa00fc0044005804200dc01180190e2200dc00580210d5a03940a480e7007a006400180070e2200dc00580210d5a03941198035001a045c002802a807b032c022849f0079011601a8039007b045c01e403f8e0a) (ReplayFast.packedGroup 3 0x440028a9d150e09f400183fd000e047c5338a851512098c3ad875f0e561b3c00b85f50032106c23f86b715322a5c54f838d0af62a2a00cc23f00c2195c35b85bd0fb62a7a00bc4890652163c3908a8c802b004435686b1153e003c54e40038006001c0088001002a2a3c00c8003002a2b040088a8f1636004c56c40158006001c00b801b003a005400fcad1169a004c574401d802e000c00080070033120400c401b802e000c000800709021ab400cc6f50015005e00180110032005c54f4019800e00562c48014802f00440018a8f0002001c27f86ad154100562868000800f007c0004005801a0044000801d0902)) (q (ReplayFast.packedGroup 2 0x163c38480290e5e02645814003800a000c004800d0d622b3c5738013169500260048005000e15ec1d888010fb61624170806480130014001800700122b3c35b8ad08013002400786b715ce2d2c8ef84910b1e00a4024400f96d22ba45a68ab7047e1242002c003000a1ab4007801e8007000400a800d0952) (ReplayFast.packedGroup 0 0x812100062c6c5608011151e001c5558ad90026477c03e83e70016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29082 : (runProg 6 (evenMask 217) (s29082,get4 s29082 0) p29082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h80 h88 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,Z6426,(R u1 Z3 1)⟩,⟨Z1376,Z4620,(R Z7741 u104 104),Z1376⟩,⟨Z2244,(R Z5171 u103 103),Z2244,Z2244⟩,⟨Z3015,(R (R Z5559 u87 87) u103 103),Z3015,Z3015⟩⟩,⟨⟨(R Z323 u8 8),(R Z4148 u96 96),(R Z6800 u68 68),(R Z323 u8 8)⟩,⟨(R u29 Z1504 29),(R Z4919 u12 12),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R Z5265 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5655 u96 96) u103 103),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4311 u84 84),(R Z7017 u70 70),(R Z722 u70 70)⟩,⟨Z1820,(R Z4990 u12 12),Z1820,Z1820⟩,⟨(R u49 Z2529 49),(R (R Z5371 u84 84) u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,(R Z5751 u96 96),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z4468,Z7532,(R (R Z1091 u86 86) u87 87)⟩,⟨Z2001,Z5067,Z2001,Z2001⟩,⟨(R u120 Z2763 120),(R Z5468 u86 86),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3671,Z5861,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4049 u12 12),(R Z6570 u104 104),(R u65 Z30 65)⟩,⟨Z1408,Z4652,(R Z7808 u104 104),Z1408⟩,⟨Z2276,(R Z5195 u84 84),Z2276,Z2276⟩,⟨Z3037,(R Z5580 u87 87),Z3037,Z3037⟩⟩,⟨⟨Z504,Z4182,(R Z6834 u68 68),Z504⟩,⟨(R u29 Z1564 29),(R Z4936 u12 12),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2396 45),(R Z5289 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3259 u128 128),(R Z5681 u103 103),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4348 u86 86),(R Z7102 u71 71),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1836,(R (R Z5007 u12 12) u96 96),Z1836,Z1836⟩,⟨(R u49 Z2577 49),(R (R Z5396 u84 84) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3512,Z5781,Z3512,Z3512⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z4522 u96 96) u103 103),Z7554,(R Z1172 u24 24)⟩,⟨Z2138,(R Z5103 u87 87),Z2138,Z2138⟩,⟨(R u120 Z2867 120),(R Z5494 u86 86),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3710,(R Z6014 u68 68),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4082 u12 12),Z6658,(R u65 Z71 65)⟩,⟨(R Z1437 u12 12),Z4692,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2292,(R Z5222 u87 87),Z2292,Z2292⟩,⟨(R u64 Z3058 64),(R Z5607 u96 96),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z544,Z4219,(R Z6871 u68 68),Z544⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4955 u12 12) u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z5314 u84 84) u86 86),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R Z3289 u56 56) 64),(R Z5710 u96 96),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨Z907,(R Z4388 u87 87),(R Z7265 u104 104),Z907⟩,⟨Z1894,(R Z5027 u12 12),Z1894,Z1894⟩,⟨(R u113 Z2615 113),(R (R Z5419 u86 86) u87 87),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3572,Z5804,Z3572,Z3572⟩⟩,⟨⟨Z1316,(R Z4550 u96 96),(R Z7608 u104 104),Z1316⟩,⟨Z2182,Z5126,Z2182,Z2182⟩,⟨Z2958,(R Z5516 u87 87),Z2958,Z2958⟩,⟨Z3756,(R Z6126 u71 71),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4114 u12 12),(R (R Z6735 u68 68) u71 71),(R Z165 u12 12)⟩,⟨(R u29 Z1479 29),Z4730,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2322 109),Z5245,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3087,(R Z5630 u103 103),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4256 u84 84) u86 86),(R Z6961 u70 70),(R u80 Z603 80)⟩,⟨Z1763,(R (R Z4972 u12 12) u87 87),Z1763,Z1763⟩,⟨(R u113 Z2512 113),(R Z5351 u84 84),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R (R Z5729 u96 96) u103 103),Z3359,Z3359⟩⟩,⟨⟨(R Z988 u87 87),(R Z4428 u96 96),Z7496,(R Z988 u87 87)⟩,⟨Z1967,(R Z5046 u12 12),Z1967,Z1967⟩,⟨(R u120 Z2671 120),(R Z5442 u86 86),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3617,(R Z5829 u103 103),Z3617,Z3617⟩⟩,⟨⟨Z1353,Z4588,Z7698,Z1353⟩,⟨Z2211,(R Z5145 u96 96),Z2211,Z2211⟩,⟨Z2988,(R (R Z5535 u87 87) u96 96),Z2988,Z2988⟩,⟨Z3817,Z6274,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R Z6502 u104 104),(R u1 Z16 1)⟩,⟨Z1388,(R Z4630 u103 103),Z7749,Z1388⟩,⟨Z2253,Z5176,Z2253,Z2253⟩,⟨Z3022,(R (R Z5564 u87 87) u103 103),Z3022,Z3022⟩⟩,⟨⟨(R u65 Z434 65),(R Z4158 u103 103),(R Z6807 u68 68),(R u65 Z434 65)⟩,⟨(R u29 Z1508 29),(R (R Z4923 u12 12) u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z5269 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3158,(R Z5660 u96 96),Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4325 u86 86) u96 96),(R Z7084 u71 71),(R Z747 u16 16)⟩,⟨Z1824,(R (R Z4994 u12 12) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2549 113),(R Z5376 u84 84),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3464,Z5759,Z3464,Z3464⟩⟩,⟨⟨(R Z1116 u24 24),Z4494,Z7537,(R Z1116 u24 24)⟩,⟨Z2035,Z5072,Z2035,Z2035⟩,⟨(R u120 Z2774 120),(R Z5476 u86 86),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3679,Z5868,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z35,(R Z4055 u12 12),Z6579,Z35⟩,⟨Z1412,Z4663,Z7825,Z1412⟩,⟨Z2280,(R Z5203 u84 84),Z2280,Z2280⟩,⟨Z3044,(R Z5587 u96 96),Z3044,Z3044⟩⟩,⟨⟨Z509,Z4188,(R Z6842 u68 68),Z509⟩,⟨(R u29 Z1568 29),(R (R Z4940 u12 12) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z5295,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3265 64),Z5688,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4360 u86 86),(R Z7138 u71 71),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1846,(R Z5012 u12 12),Z1846,Z1846⟩,⟨(R u49 Z2587 49),(R Z5402 u84 84),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3533,Z5788,Z3533,Z3533⟩⟩,⟨⟨(R u29 Z1255 29),(R Z4528 u96 96),Z7578,(R u29 Z1255 29)⟩,⟨Z2156,(R Z5109 u87 87),Z2156,Z2156⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z5500 u86 86),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,⟨Z3716,(R Z6050 u70 70),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4090 u12 12) u103 103),Z6681,(R u1 Z91 1)⟩,⟨Z1449,Z4702,Z1449,Z1449⟩,⟨(R u45 Z2304 45),(R Z5228 u87 87),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3064 64),Z5615,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z557,Z4235,(R (R Z6888 u70 70) u71 71),Z557⟩,⟨Z1734,(R (R Z4959 u12 12) u86 86),Z1734,Z1734⟩,⟨(R u49 Z2496 49),(R (R Z5326 u84 84) u86 86),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3325,(R Z5715 u96 96),Z3325,Z3325⟩⟩,⟨⟨(R Z933 u84 84),(R Z4403 u87 87),(R Z7312 u104 104),(R Z933 u84 84)⟩,⟨Z1925,(R (R Z5031 u12 12) u103 103),Z1925,Z1925⟩,⟨Z2628,(R (R Z5425 u86 86) u87 87),Z2628,Z2628⟩,⟨Z3579,Z5809,Z3579,Z3579⟩⟩,⟨⟨Z1323,(R Z4559 u103 103),Z7619,Z1323⟩,⟨Z2186,Z5131,Z2186,Z2186⟩,⟨Z2967,(R (R Z5521 u87 87) u96 96),Z2967,Z2967⟩,⟨Z3762,(R (R Z6138 u71 71) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z255,(R Z4119 u12 12),(R (R Z6742 u68 68) u71 71),Z255⟩,⟨(R u93 Z1486 93),(R (R Z4906 u12 12) u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z5251,Z2329,Z2329⟩,⟨Z3094,Z5638,Z3094,Z3094⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4272 u84 84) u96 96),(R Z6966 u70 70),(R Z615 u68 68)⟩,⟨Z1787,(R (R Z4977 u12 12) u87 87),Z1787,Z1787⟩,⟨(R u113 Z2516 113),(R Z5356 u84 84),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3382,(R Z5733 u96 96),Z3382,Z3382⟩⟩,⟨⟨Z997,Z4442,Z7513,Z997⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5054 u12 12),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u49 Z2693 49),(R Z5449 u86 86),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3632,(R Z5836 u103 103),Z3632,Z3632⟩⟩,⟨⟨Z1357,Z4595,(R Z7707 u104 104),Z1357⟩,⟨Z2224,Z5155,Z2224,Z2224⟩,⟨Z2993,(R (R Z5540 u87 87) u96 96),Z2993,Z2993⟩,⟨Z3823,Z6357,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,Z6518,(R u65 Z21 65)⟩,⟨Z1393,(R Z4639 u103 103),(R Z7769 u104 104),Z1393⟩,⟨(R Z2268 u12 12),Z5181,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3028,(R Z5569 u87 87),Z3028,Z3028⟩⟩,⟨⟨Z466,Z4164,(R Z6813 u68 68),Z466⟩,⟨(R u93 Z1533 93),(R Z4927 u12 12),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z5278,Z2382,Z2382⟩,⟨(R Z3206 u128 128),Z5667,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4332 u86 86),(R Z7088 u71 71),(R Z776 u71 71)⟩,⟨Z1828,(R Z4999 u12 12),Z1828,Z1828⟩,⟨(R u113 Z2553 113),(R (R Z5382 u84 84) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,(R Z5767 u103 103),Z3491,Z3491⟩⟩,⟨⟨Z1160,Z4507,(R Z7542 u104 104),Z1160⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5083 u84 84),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2803,(R (R Z5485 u86 86) u103 103),Z2803,Z2803⟩,⟨Z3688,(R Z5974 u68 68),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4070 u12 12),(R Z6606 u104 104),(R u1 Z39 1)⟩,⟨Z1417,Z4671,Z7844,Z1417⟩,⟨Z2284,(R (R Z5211 u86 86) u96 96),Z2284,Z2284⟩,⟨Z3049,(R Z5598 u96 96),Z3049,Z3049⟩⟩,⟨⟨Z524,(R Z4199 u87 87),(R (R Z6856 u68 68) u104 104),Z524⟩,⟨(R u93 Z1595 93),(R (R Z4946 u12 12) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,Z5301,Z2435,Z2435⟩,⟨(R u64 Z3271 64),Z5696,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4368 u86 86),(R Z7165 u71 71),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1865 u104 104),(R Z5018 u12 12),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2591 49),(R Z5407 u84 84),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3542,(R Z5794 u103 103),Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1287 93),(R Z4535 u96 96),Z7583,(R u93 Z1287 93)⟩,⟨Z2161,(R Z5114 u87 87),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R Z5507 u86 86),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3724,(R (R Z6072 u70 70) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4095 u12 12),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u1 Z102 1)⟩,⟨(R Z1462 u96 96),Z4707,(R Z1462 u96 96),(R Z1462 u96 96)⟩,⟨(R u109 Z2313 109),(R Z5233 u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3070 64),Z5619,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z562,Z4244,(R Z6946 u70 70),Z562⟩,⟨Z1750,(R (R Z4964 u12 12) u86 86),Z1750,Z1750⟩,⟨(R u49 Z2502 49),(R (R (R Z5332 u84 84) u87 87) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3335,(R Z5719 u96 96),Z3335,Z3335⟩⟩,⟨⟨Z957,(R Z4412 u87 87),(R Z7324 u104 104),Z957⟩,⟨Z1943,(R Z5036 u12 12),Z1943,Z1943⟩,⟨(R Z2651 u56 56),(R (R Z5430 u86 86) u87 87),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3591,Z5816,Z3591,Z3591⟩⟩,⟨⟨Z1330,Z4567,Z7688,Z1330⟩,⟨Z2191,Z5136,Z2191,Z2191⟩,⟨Z2976,(R Z5526 u87 87),Z2976,Z2976⟩,⟨Z3769,(R Z6154 u71 71),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4126 u84 84),(R Z6754 u68 68),(R Z269 u8 8)⟩,⟨(R u93 Z1490 93),(R (R Z4910 u12 12) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z5256,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3101 u128 128),Z5644,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4282 u84 84) u103 103),(R Z6992 u70 70),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1800,(R Z4981 u12 12),Z1800,Z1800⟩,⟨(R u113 Z2521 113),(R Z5362 u84 84),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3422,(R Z5738 u96 96),Z3422,Z3422⟩⟩,⟨⟨Z1004,Z4451,Z7517,Z1004⟩,⟨Z1983,(R Z5058 u86 86),Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R (R (R Z5456 u86 86) u96 96) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3642,Z5842,Z3642,Z3642⟩⟩,⟨⟨Z1362,Z4602,Z7718,Z1362⟩,⟨Z2235,Z5160,Z2235,Z2235⟩,⟨Z2997,(R Z5550 u87 87),Z2997,Z2997⟩,⟨Z3848,(R Z6370 u104 104),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3887,Z6546,(R u65 Z25 65)⟩,⟨Z1401,(R Z4644 u103 103),Z7789,Z1401⟩,⟨Z2272,Z5186,Z2272,Z2272⟩,⟨Z3032,(R Z5574 u87 87),Z3032,Z3032⟩⟩,⟨⟨Z497,Z4171,(R Z6830 u68 68),Z497⟩,⟨(R u29 Z1554 29),(R Z4931 u12 12),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),Z5283,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,Z5673,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4340 u86 86) u103 103),(R Z7092 u71 71),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1832,(R (R Z5003 u12 12) u96 96),Z1832,Z1832⟩,⟨(R u113 Z2557 113),(R Z5388 u84 84),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3501,Z5773,Z3501,Z3501⟩⟩,⟨⟨Z1168,(R Z4518 u96 96),Z7548,Z1168⟩,⟨(R u109 Z2110 109),(R Z5099 u86 86),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2809 u56 56),(R Z5489 u86 86),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3694,(R Z5994 u68 68),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4077 u12 12) u96 96),(R Z6622 u104 104),(R u1 Z43 1)⟩,⟨Z1424,Z4683,Z1424,Z1424⟩,⟨Z2288,(R Z5217 u86 86),Z2288,Z2288⟩,⟨(R u64 Z3053 64),(R Z5602 u96 96),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z531,(R Z4211 u96 96),(R Z6863 u68 68),Z531⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4951 u12 12) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2468 80),Z5310,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3280 64),Z5705,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z895,(R (R Z4379 u87 87) u96 96),Z7248,Z895⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5022 u12 12),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2605 113),(R Z5415 u84 84),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,Z5799,Z3564,Z3564⟩⟩,⟨⟨Z1307,(R Z4544 u96 96),Z7592,Z1307⟩,⟨Z2177,Z5120,Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z5512 u87 87),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3735,(R Z6094 u70 70),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4104 u12 12),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u65 Z130 65)⟩,⟨(R u29 Z1473 29),Z4724,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z5240,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3080,(R Z5625 u103 103),Z3080,Z3080⟩⟩,⟨⟨Z594,Z4248,(R Z6953 u70 70),Z594⟩,⟨Z1759,(R (R (R Z4968 u12 12) u87 87) u96 96),Z1759,Z1759⟩,⟨(R u113 Z2508 113),(R (R Z5341 u84 84) u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,(R Z5724 u96 96),Z3352,Z3352⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4418 u87 87),Z7490,(R (R Z983 u84 84) u87 87)⟩,⟨Z1948,(R Z5041 u12 12),Z1948,Z1948⟩,⟨(R u120 Z2659 120),(R Z5437 u86 86),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3613,(R Z5822 u103 103),Z3613,Z3613⟩⟩,⟨⟨Z1346,Z4580,Z7692,Z1346⟩,⟨Z2205,(R (R Z5140 u96 96) u103 103),Z2205,Z2205⟩,⟨Z2984,(R Z5531 u87 87),Z2984,Z2984⟩,⟨Z3797,Z6207,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z316,(R Z4135 u87 87),(R Z6793 u68 68),Z316⟩,⟨Z1500,(R Z4914 u12 12),Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R (R Z5260 u96 96) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5651,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4306 u84 84),(R (R Z7009 u70 70) u104 104),(R Z692 u16 16)⟩,⟨Z1815,(R Z4985 u12 12),Z1815,Z1815⟩,⟨(R u49 Z2525 49),(R (R Z5366 u84 84) u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,(R Z5744 u96 96),Z3452,Z3452⟩⟩,⟨⟨(R u29 Z1044 29),Z4462,(R Z7523 u104 104),(R u29 Z1044 29)⟩,⟨Z1993,(R Z5062 u96 96),Z1993,Z1993⟩,⟨(R Z2755 u56 56),(R (R Z5461 u86 86) u96 96),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3649,Z5851,Z3649,Z3649⟩⟩,⟨⟨Z1369,Z4612,Z7734,Z1369⟩,⟨Z2240,(R Z5166 u103 103),Z2240,Z2240⟩,⟨Z3005,(R Z5554 u87 87),Z3005,Z3005⟩,⟨Z3856,Z6386,Z3856,Z3856⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,Z6430,(R u1 Z5 1)⟩,⟨Z1380,(R Z4623 u103 103),(R Z7742 u104 104),Z1380⟩,⟨Z2245,Z5172,Z2245,Z2245⟩,⟨Z3017,(R (R Z5560 u87 87) u103 103),Z3017,Z3017⟩⟩,⟨⟨Z406,Z4152,(R Z6801 u68 68),Z406⟩,⟨(R u29 Z1505 29),(R Z4920 u12 12),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R Z5266 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5656 u96 96),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z724,(R Z4312 u84 84),(R Z7018 u70 70),Z724⟩,⟨Z1821,(R (R Z4991 u12 12) u96 96),Z1821,Z1821⟩,⟨(R u49 Z2530 49),(R (R Z5372 u84 84) u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,(R Z5752 u96 96),Z3460,Z3460⟩⟩,⟨⟨Z1101,(R Z4470 u96 96),Z7533,Z1101⟩,⟨Z2003,Z5068,Z2003,Z2003⟩,⟨Z2768,(R Z5471 u86 86),Z2768,Z2768⟩,⟨Z3672,Z5862,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4050 u12 12),(R Z6571 u104 104),(R u65 Z31 65)⟩,⟨Z1409,Z4655,(R Z7810 u104 104),Z1409⟩,⟨Z2277,(R (R Z5197 u84 84) u96 96),Z2277,Z2277⟩,⟨Z3038,(R Z5584 u87 87),Z3038,Z3038⟩⟩,⟨⟨Z506,Z4183,(R Z6839 u68 68),Z506⟩,⟨(R u29 Z1565 29),(R (R (R Z4937 u12 12) u84 84) u86 86),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2397 45),(R Z5290 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3260 u128 128),(R Z5682 u103 103),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u80 Z826 80) u96 96),(R Z4350 u86 86),(R Z7103 u71 71),(R (R u80 Z826 80) u96 96)⟩,⟨Z1837,(R (R Z5009 u12 12) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R Z5397 u84 84),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3527,Z5782,Z3527,Z3527⟩⟩,⟨⟨(R Z1173 u24 24),(R (R Z4523 u96 96) u103 103),Z7557,(R Z1173 u24 24)⟩,⟨Z2150,(R (R Z5104 u87 87) u96 96),Z2150,Z2150⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z5496 u86 86),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,⟨Z3712,(R Z6022 u68 68),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R Z4083 u12 12),Z6666,Z88⟩,⟨(R Z1439 u12 12),Z4698,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2298 45),(R (R Z5224 u87 87) u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3060,Z5608,Z3060,Z3060⟩⟩,⟨⟨Z546,Z4220,(R Z6874 u68 68),Z546⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4956 u12 12) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),(R (R (R Z5316 u84 84) u86 86) u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3319,(R Z5711 u96 96),Z3319,Z3319⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z4390 u87 87) u103 103),Z7274,(R (R Z930 u84 84) u86 86)⟩,⟨(R u109 Z1905 109),(R Z5028 u12 12),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R (R (R Z5420 u86 86) u87 87) u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3574,Z5805,Z3574,Z3574⟩⟩,⟨⟨Z1318,(R Z4551 u96 96),Z7612,Z1318⟩,⟨Z2183,(R Z5127 u96 96),Z2183,Z2183⟩,⟨Z2959,(R Z5518 u87 87),Z2959,Z2959⟩,⟨Z3758,(R Z6130 u71 71),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4115 u12 12),(R (R Z6737 u68 68) u71 71),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 Z1483 29),Z4731,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z5246,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3088,(R Z5631 u103 103),Z3088,Z3088⟩⟩,⟨⟨(R u80 Z604 80),(R (R Z4258 u84 84) u87 87),(R Z6962 u70 70),(R u80 Z604 80)⟩,⟨Z1765,(R (R Z4973 u12 12) u87 87),Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R (R Z5352 u84 84) u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,(R (R Z5730 u96 96) u103 103),Z3373,Z3373⟩⟩,⟨⟨Z991,Z4435,Z7497,Z991⟩,⟨(R Z1971 u104 104),(R Z5048 u12 12),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2678 u84 84),(R (R Z5443 u86 86) u96 96),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3618,(R Z5830 u103 103),Z3618,Z3618⟩⟩,⟨⟨Z1354,(R Z4589 u103 103),Z7699,Z1354⟩,⟨Z2212,(R Z5146 u96 96),Z2212,Z2212⟩,⟨Z2989,(R (R Z5536 u87 87) u96 96),Z2989,Z2989⟩,⟨Z3818,Z6349,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,Z6510,(R u1 Z18 1)⟩,⟨Z1390,(R Z4631 u103 103),Z7750,Z1390⟩,⟨Z2254,Z5177,Z2254,Z2254⟩,⟨Z3023,(R (R Z5565 u87 87) u103 103),Z3023,Z3023⟩⟩,⟨⟨(R u65 Z446 65),(R Z4159 u103 103),(R (R Z6810 u68 68) u104 104),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),(R Z4924 u12 12),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z5272,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3169 64),(R Z5661 u96 96),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4326 u86 86) u96 96),(R Z7085 u71 71),(R Z748 u16 16)⟩,⟨Z1825,(R Z4995 u12 12),Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R Z5377 u84 84),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,Z5760,Z3465,Z3465⟩⟩,⟨⟨(R Z1117 u24 24),Z4495,(R Z7539 u104 104),(R Z1117 u24 24)⟩,⟨Z2041,(R (R Z5074 u84 84) u87 87),Z2041,Z2041⟩,⟨Z2777,(R (R Z5481 u86 86) u103 103),Z2777,Z2777⟩,⟨Z3680,Z5872,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4058 u12 12) u84 84),Z6582,(R u1 Z36 1)⟩,⟨Z1413,Z4666,Z7827,Z1413⟩,⟨Z2281,(R Z5206 u84 84),Z2281,Z2281⟩,⟨Z3046,(R Z5590 u103 103),Z3046,Z3046⟩⟩,⟨⟨Z510,(R Z4190 u84 84),(R (R Z6848 u68 68) u104 104),Z510⟩,⟨(R u29 Z1569 29),(R (R (R Z4941 u12 12) u84 84) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z5296,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3267 64),Z5690,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4362 u86 86),(R (R Z7147 u71 71) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R (R Z5013 u12 12) u103 103),Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R Z5403 u84 84),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3536,(R Z5790 u103 103),Z3536,Z3536⟩⟩,⟨⟨(R u29 Z1266 29),(R Z4531 u96 96),(R Z7580 u104 104),(R u29 Z1266 29)⟩,⟨Z2157,(R Z5110 u87 87),Z2157,Z2157⟩,⟨Z2893,(R Z5501 u86 86),Z2893,Z2893⟩,⟨Z3718,(R Z6058 u70 70),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4091 u12 12) u103 103),Z6682,(R u1 Z92 1)⟩,⟨Z1455,Z4703,Z1455,Z1455⟩,⟨(R u45 Z2306 45),(R Z5229 u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3066,Z5616,Z3066,Z3066⟩⟩,⟨⟨Z559,Z4236,(R (R (R Z6893 u70 70) u71 71) u104 104),Z559⟩,⟨Z1735,(R (R Z4960 u12 12) u86 86),Z1735,Z1735⟩,⟨(R u49 Z2497 49),(R (R Z5327 u84 84) u87 87),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3326,(R Z5716 u96 96),Z3326,Z3326⟩⟩,⟨⟨(R Z934 u86 86),(R Z4404 u87 87),Z7313,(R Z934 u86 86)⟩,⟨Z1936,(R (R Z5033 u12 12) u103 103),Z1936,Z1936⟩,⟨Z2648,(R (R Z5426 u86 86) u87 87),Z2648,Z2648⟩,⟨Z3581,Z5810,Z3581,Z3581⟩⟩,⟨⟨Z1327,(R Z4560 u103 103),Z7620,Z1327⟩,⟨Z2187,Z5132,Z2187,Z2187⟩,⟨Z2968,(R Z5523 u87 87),Z2968,Z2968⟩,⟨Z3763,(R (R Z6140 u71 71) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z264,(R Z4120 u12 12),(R (R Z6743 u68 68) u71 71),Z264⟩,⟨(R u93 Z1487 93),(R (R Z4907 u12 12) u87 87),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z5252,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3098,Z5640,Z3098,Z3098⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4274 u84 84),(R Z6967 u70 70),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1788,(R (R Z4978 u12 12) u87 87),Z1788,Z1788⟩,⟨(R u113 Z2517 113),(R Z5358 u84 84),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,(R Z5735 u96 96),Z3384,Z3384⟩⟩,⟨⟨Z998,Z4443,(R Z7514 u104 104),Z998⟩,⟨(R Z1975 u70 70),(R Z5055 u12 12),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u113 Z2708 113),(R Z5451 u86 86),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3633,(R Z5837 u103 103),Z3633,Z3633⟩⟩,⟨⟨Z1358,Z4596,(R Z7709 u104 104),Z1358⟩,⟨Z2225,Z5156,Z2225,Z2225⟩,⟨Z2994,(R (R Z5541 u87 87) u96 96),Z2994,Z2994⟩,⟨Z3824,Z6358,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,Z6533,(R u65 Z22 65)⟩,⟨Z1394,(R Z4640 u103 103),(R Z7770 u104 104),Z1394⟩,⟨Z2269,Z5182,Z2269,Z2269⟩,⟨Z3029,(R Z5570 u87 87),Z3029,Z3029⟩⟩,⟨⟨Z476,Z4167,(R Z6814 u68 68),Z476⟩,⟨(R u93 Z1536 93),(R Z4928 u12 12),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),Z5279,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3207 u128 128),Z5669,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4334 u86 86),(R Z7089 u71 71),(R u80 Z804 80)⟩,⟨Z1829,(R Z5000 u12 12),Z1829,Z1829⟩,⟨(R u113 Z2554 113),(R Z5383 u84 84),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3495,Z5769,Z3495,Z3495⟩⟩,⟨⟨Z1164,Z4510,(R Z7543 u104 104),Z1164⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5087 u84 84),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2806,(R (R Z5486 u86 86) u103 103),Z2806,Z2806⟩,⟨Z3689,(R Z5978 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4071 u12 12),(R Z6610 u104 104),(R u1 Z40 1)⟩,⟨Z1418,Z4672,Z7846,Z1418⟩,⟨Z2285,(R (R Z5214 u86 86) u103 103),Z2285,Z2285⟩,⟨Z3050,(R Z5599 u96 96),Z3050,Z3050⟩⟩,⟨⟨Z525,Z4202,(R (R Z6857 u68 68) u104 104),Z525⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4947 u12 12) u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u64 Z2441 64),Z5304,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3274 64),Z5699,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4371 u87 87),Z7204,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5019 u12 12),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2602 113),(R Z5409 u84 84),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3543,(R Z5795 u103 103),Z3543,Z3543⟩⟩,⟨⟨(R u93 Z1292 93),(R Z4536 u96 96),Z7584,(R u93 Z1292 93)⟩,⟨Z2170,(R Z5116 u96 96),Z2170,Z2170⟩,⟨(R u113 Z2927 113),(R Z5508 u86 86),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3727,(R Z6078 u70 70),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4098 u12 12),(R (R Z6717 u68 68) u70 70),(R u1 Z104 1)⟩,⟨(R Z1463 u84 84),Z4708,(R Z1463 u84 84),(R Z1463 u84 84)⟩,⟨(R u109 Z2314 109),(R Z5234 u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3071 64),Z5620,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z563,Z4245,(R Z6948 u70 70),Z563⟩,⟨Z1752,(R (R Z4965 u12 12) u86 86),Z1752,Z1752⟩,⟨(R u49 Z2505 49),(R (R Z5335 u84 84) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R Z5720 u96 96),Z3337,Z3337⟩⟩,⟨⟨Z959,(R Z4414 u87 87),Z7343,Z959⟩,⟨Z1945,(R Z5037 u12 12),Z1945,Z1945⟩,⟨Z2652,(R (R Z5432 u86 86) u96 96),Z2652,Z2652⟩,⟨Z3593,(R Z5818 u103 103),Z3593,Z3593⟩⟩,⟨⟨Z1332,Z4568,(R Z7689 u104 104),Z1332⟩,⟨Z2197,Z5137,Z2197,Z2197⟩,⟨Z2978,(R Z5527 u87 87),Z2978,Z2978⟩,⟨Z3773,(R Z6156 u71 71),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4130 u86 86),(R Z6755 u68 68),(R Z270 u8 8)⟩,⟨(R u93 Z1491 93),(R Z4911 u12 12),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z5257,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3102,Z5645,Z3102,Z3102⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4294 u84 84),(R Z6994 u70 70),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1812 u103 103),(R Z4982 u12 12),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,(R (R Z5363 u84 84) u96 96),Z2522,Z2522⟩,⟨Z3427,(R Z5740 u96 96),Z3427,Z3427⟩⟩,⟨⟨Z1005,Z4452,Z7518,Z1005⟩,⟨Z1984,(R Z5059 u87 87),Z1984,Z1984⟩,⟨Z2731,(R (R Z5457 u86 86) u96 96),Z2731,Z2731⟩,⟨Z3644,Z5844,Z3644,Z3644⟩⟩,⟨⟨Z1363,Z4603,Z7720,Z1363⟩,⟨Z2236,Z5162,Z2236,Z2236⟩,⟨Z2998,(R (R Z5551 u87 87) u103 103),Z2998,Z2998⟩,⟨Z3852,(R Z6372 u104 104),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3888,Z6550,(R u65 Z26 65)⟩,⟨Z1402,(R Z4646 u103 103),(R Z7797 u104 104),Z1402⟩,⟨Z2273,Z5190,Z2273,Z2273⟩,⟨Z3033,(R Z5575 u87 87),Z3033,Z3033⟩⟩,⟨⟨Z499,Z4172,(R (R Z6831 u68 68) u104 104),Z499⟩,⟨(R u29 Z1555 29),(R Z4932 u12 12),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2393 45),(R Z5285 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3216 64),Z5675,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4343 u86 86),(R Z7098 u71 71),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1833,(R (R (R Z5004 u12 12) u96 96) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z5389 u84 84),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3503,Z5774,Z3503,Z3503⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4519 u96 96),Z7550,(R Z1169 u24 24)⟩,⟨(R u109 Z2115 109),(R Z5100 u86 86),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2815 120),(R Z5491 u86 86),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3696,(R (R Z5998 u68 68) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4078 u12 12) u96 96),Z6634,(R u1 Z44 1)⟩,⟨Z1426,Z4687,Z1426,Z1426⟩,⟨Z2289,(R Z5219 u86 86),Z2289,Z2289⟩,⟨Z3054,(R Z5603 u96 96),Z3054,Z3054⟩⟩,⟨⟨(R Z533 u12 12),(R Z4212 u96 96),(R Z6865 u68 68),(R Z533 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4952 u12 12) u86 86) u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2474 80),Z5311,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3283 64),Z5707,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z897,(R (R Z4380 u87 87) u96 96),(R Z7249 u104 104),Z897⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5023 u12 12),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2612 113),(R Z5416 u84 84),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3566,Z5800,Z3566,Z3566⟩⟩,⟨⟨Z1309,(R Z4546 u96 96),(R Z7597 u104 104),Z1309⟩,⟨Z2178,Z5121,Z2178,Z2178⟩,⟨Z2942,(R (R Z5513 u87 87) u103 103),Z2942,Z2942⟩,⟨Z3737,(R Z6107 u71 71),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4110 u12 12),(R (R Z6726 u68 68) u70 70),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 Z1474 29),Z4726,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z5241,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3081,(R Z5626 u103 103),Z3081,Z3081⟩⟩,⟨⟨(R u80 Z597 80),Z4251,(R Z6954 u70 70),(R u80 Z597 80)⟩,⟨Z1760,(R (R Z4969 u12 12) u87 87),Z1760,Z1760⟩,⟨(R u113 Z2509 113),(R Z5342 u84 84),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3353,(R (R Z5725 u96 96) u103 103),Z3353,Z3353⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4423,(R Z7493 u104 104),(R (R Z984 u84 84) u87 87)⟩,⟨Z1949,(R Z5042 u12 12),Z1949,Z1949⟩,⟨(R u120 Z2660 120),(R Z5438 u86 86),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3614,(R Z5823 u103 103),Z3614,Z3614⟩⟩,⟨⟨Z1347,Z4583,Z7694,Z1347⟩,⟨Z2208,(R Z5141 u96 96),Z2208,Z2208⟩,⟨Z2985,(R (R Z5532 u87 87) u96 96),Z2985,Z2985⟩,⟨Z3799,Z6210,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z317,Z4143,(R Z6795 u68 68),Z317⟩,⟨(R u29 Z1501 29),(R Z4915 u12 12),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R Z5261 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5652,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4307 u84 84),(R (R Z7010 u70 70) u104 104),(R Z694 u16 16)⟩,⟨(R Z1817 u103 103),(R Z4986 u12 12),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),(R (R Z5367 u84 84) u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3454,(R Z5745 u96 96),Z3454,Z3454⟩⟩,⟨⟨(R u29 Z1050 29),Z4463,Z7525,(R u29 Z1050 29)⟩,⟨Z1996,Z5064,Z1996,Z1996⟩,⟨(R Z2758 u56 56),(R (R Z5462 u86 86) u96 96),(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3651,Z5852,Z3651,Z3651⟩⟩,⟨⟨Z1370,Z4614,Z7735,Z1370⟩,⟨Z2241,(R Z5167 u103 103),Z2241,Z2241⟩,⟨Z3006,(R Z5556 u87 87),Z3006,Z3006⟩,⟨Z3857,Z6406,Z3857,Z3857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,Z6434,(R u1 Z11 1)⟩,⟨Z1382,(R Z4627 u103 103),(R Z7743 u104 104),Z1382⟩,⟨Z2247,Z5173,Z2247,Z2247⟩,⟨Z3018,(R (R Z5561 u87 87) u103 103),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),Z4155,(R Z6802 u68 68),(R u1 Z408 1)⟩,⟨(R u29 Z1506 29),(R (R Z4921 u12 12) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R Z5267 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5657 u96 96),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4314 u86 86) u87 87),(R Z7029 u70 70),(R Z745 u16 16)⟩,⟨Z1822,(R Z4992 u12 12),Z1822,Z1822⟩,⟨(R u49 Z2531 49),(R Z5373 u84 84),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,Z5754,Z3462,Z3462⟩⟩,⟨⟨Z1102,(R Z4471 u96 96),Z7534,Z1102⟩,⟨Z2031,Z5070,Z2031,Z2031⟩,⟨(R u120 Z2771 120),(R Z5472 u86 86),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3675,Z5866,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4051 u12 12),(R Z6572 u104 104),(R u65 Z32 65)⟩,⟨Z1410,Z4656,Z7819,Z1410⟩,⟨Z2278,(R Z5199 u84 84),Z2278,Z2278⟩,⟨Z3042,(R Z5585 u87 87),Z3042,Z3042⟩⟩,⟨⟨Z507,Z4186,(R (R Z6840 u68 68) u104 104),Z507⟩,⟨(R u29 Z1566 29),(R (R (R Z4938 u12 12) u84 84) u87 87),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z5292,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3261 u128 128),(R Z5684 u103 103),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4351 u86 86),(R Z7121 u71 71),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1838,(R (R Z5010 u12 12) u96 96),Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R Z5398 u84 84),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3528,Z5786,Z3528,Z3528⟩⟩,⟨⟨Z1174,(R (R Z4524 u96 96) u103 103),Z7559,Z1174⟩,⟨Z2151,(R (R Z5107 u87 87) u103 103),Z2151,Z2151⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z5497 u86 86),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,⟨Z3713,(R (R Z6030 u70 70) u71 71),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4084 u12 12),Z6674,(R u1 Z89 1)⟩,⟨Z1442,Z4699,Z1442,Z1442⟩,⟨(R u45 Z2299 45),(R Z5225 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3061,(R Z5609 u103 103),Z3061,Z3061⟩⟩,⟨⟨Z547,Z4227,(R Z6876 u68 68),Z547⟩,⟨Z1712,(R (R Z4957 u12 12) u86 86),Z1712,Z1712⟩,⟨(R u49 Z2493 49),(R (R (R Z5319 u84 84) u86 86) u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3320,(R Z5712 u96 96),Z3320,Z3320⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4395 u87 87),Z7285,(R (R Z931 u84 84) u86 86)⟩,⟨(R u109 Z1906 109),(R (R Z5029 u12 12) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R (R (R Z5423 u86 86) u87 87) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3575,Z5806,Z3575,Z3575⟩⟩,⟨⟨Z1321,(R Z4552 u96 96),Z7614,Z1321⟩,⟨Z2184,Z5129,Z2184,Z2184⟩,⟨Z2962,(R Z5519 u87 87),Z2962,Z2962⟩,⟨Z3759,(R Z6134 u71 71),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4116 u12 12),(R (R Z6739 u68 68) u71 71),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1484 93),Z4732,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z5247 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3092,Z5633,Z3092,Z3092⟩⟩,⟨⟨Z607,(R Z4266 u84 84),(R (R Z6963 u70 70) u104 104),Z607⟩,⟨Z1770,(R (R Z4974 u12 12) u87 87),Z1770,Z1770⟩,⟨(R u113 Z2514 113),(R Z5353 u84 84),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,(R (R Z5731 u96 96) u103 103),Z3375,Z3375⟩⟩,⟨⟨Z992,(R Z4438 u103 103),Z7498,Z992⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5049 u12 12),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2681,(R (R Z5446 u86 86) u103 103),Z2681,Z2681⟩,⟨Z3619,(R Z5831 u103 103),Z3619,Z3619⟩⟩,⟨⟨Z1355,(R Z4590 u103 103),Z7700,Z1355⟩,⟨Z2215,(R Z5147 u96 96),Z2215,Z2215⟩,⟨Z2990,(R (R Z5537 u87 87) u96 96),Z2990,Z2990⟩,⟨Z3820,Z6350,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,Z6513,(R u65 Z19 65)⟩,⟨Z1391,(R Z4632 u103 103),Z7754,Z1391⟩,⟨Z2256,Z5178,Z2256,Z2256⟩,⟨Z3024,(R Z5566 u87 87),Z3024,Z3024⟩⟩,⟨⟨Z459,(R Z4160 u103 103),(R Z6811 u68 68),Z459⟩,⟨(R u29 Z1510 29),(R Z4925 u12 12),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z5275,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3183,(R Z5662 u96 96),Z3183,Z3183⟩⟩,⟨⟨Z750,(R (R Z4327 u86 86) u96 96),(R Z7086 u71 71),Z750⟩,⟨Z1826,(R Z4996 u12 12),Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R Z5380 u84 84),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,(R Z5763 u103 103),Z3467,Z3467⟩⟩,⟨⟨(R Z1119 u24 24),Z4496,(R Z7540 u104 104),(R Z1119 u24 24)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5077 u84 84) u96 96),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2785 u86 86),(R (R Z5482 u86 86) u103 103),(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3682,(R (R Z5954 u68 68) u70 70),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4063 u12 12) u86 86),Z6586,(R u1 Z37 1)⟩,⟨Z1414,Z4667,Z7828,Z1414⟩,⟨Z2282,(R Z5207 u84 84),Z2282,Z2282⟩,⟨Z3047,Z5593,Z3047,Z3047⟩⟩,⟨⟨Z511,(R Z4194 u86 86),(R Z6849 u68 68),Z511⟩,⟨(R u93 Z1591 93),(R (R Z4942 u12 12) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z5297,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3268 64),Z5691,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4366 u86 86),(R Z7152 u71 71),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1852,(R Z5015 u12 12),Z1852,Z1852⟩,⟨(R u49 Z2589 49),(R Z5405 u84 84),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3538,(R Z5791 u103 103),Z3538,Z3538⟩⟩,⟨⟨Z1278,(R Z4532 u96 96),Z7581,Z1278⟩,⟨Z2158,(R Z5112 u87 87),Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R Z5502 u86 86),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3719,(R Z6062 u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4092 u12 12) u103 103),Z6683,(R u1 Z100 1)⟩,⟨(R (R Z1460 u84 84) u96 96),Z4704,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u45 Z2307 45),(R Z5230 u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3067,(R Z5617 u103 103),Z3067,Z3067⟩⟩,⟨⟨Z560,Z4242,(R Z6907 u70 70),Z560⟩,⟨Z1736,(R (R Z4961 u12 12) u86 86),Z1736,Z1736⟩,⟨(R u49 Z2498 49),(R (R (R Z5329 u84 84) u87 87) u96 96),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3327,(R (R Z5717 u96 96) u103 103),Z3327,Z3327⟩⟩,⟨⟨Z936,(R Z4410 u87 87),Z7318,Z936⟩,⟨Z1937,(R (R Z5034 u12 12) u103 103),Z1937,Z1937⟩,⟨(R Z2649 u56 56),(R (R Z5428 u86 86) u87 87),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3585,Z5814,Z3585,Z3585⟩⟩,⟨⟨Z1328,Z4563,Z7623,Z1328⟩,⟨Z2188,Z5133,Z2188,Z2188⟩,⟨Z2973,(R (R Z5524 u87 87) u103 103),Z2973,Z2973⟩,⟨Z3764,(R Z6146 u71 71),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z266,Z4122,(R (R Z6744 u68 68) u71 71),Z266⟩,⟨(R u93 Z1488 93),(R Z4908 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z5253,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3099 u128 128),Z5641,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4278 u84 84),(R (R Z6984 u70 70) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1789,(R Z4979 u12 12),Z1789,Z1789⟩,⟨(R u113 Z2518 113),(R Z5360 u84 84),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,(R Z5736 u96 96),Z3385,Z3385⟩⟩,⟨⟨Z999,Z4447,Z7515,Z999⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5056 u12 12),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z5454 u86 86) u96 96),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3635,Z5838,Z3635,Z3635⟩⟩,⟨⟨Z1359,Z4599,Z7712,Z1359⟩,⟨Z2230,(R Z5157 u103 103),Z2230,Z2230⟩,⟨Z2995,(R Z5546 u87 87),Z2995,Z2995⟩,⟨Z3830,Z6359,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z6535,(R u65 Z23 65)⟩,⟨Z1395,(R Z4642 u103 103),Z7776,Z1395⟩,⟨Z2270,Z5184,Z2270,Z2270⟩,⟨Z3030,(R Z5571 u87 87),Z3030,Z3030⟩⟩,⟨⟨Z478,Z4168,(R Z6815 u68 68),Z478⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z4929 u12 12) u103 103),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 Z2384 45),Z5280,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3208 u128 128),Z5670,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4336 u86 86),(R Z7090 u71 71),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1830,(R Z5001 u12 12),Z1830,Z1830⟩,⟨(R u113 Z2555 113),(R Z5385 u84 84),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3498,Z5771,Z3498,Z3498⟩⟩,⟨⟨Z1165,Z4511,(R Z7544 u104 104),Z1165⟩,⟨Z2083,(R (R Z5091 u86 86) u96 96),Z2083,Z2083⟩,⟨Z2807,(R (R Z5487 u86 86) u103 103),Z2807,Z2807⟩,⟨Z3690,(R Z5986 u68 68),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4074 u12 12),(R Z6614 u104 104),(R u1 Z41 1)⟩,⟨Z1420,Z4675,Z1420,Z1420⟩,⟨Z2286,(R Z5215 u86 86),Z2286,Z2286⟩,⟨Z3051,(R (R Z5600 u96 96) u103 103),Z3051,Z3051⟩⟩,⟨⟨Z529,Z4203,(R (R Z6858 u68 68) u104 104),Z529⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4949 u12 12) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 Z2452 64),Z5305,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3276 64),Z5700,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z883,(R Z4375 u87 87),(R Z7207 u104 104),Z883⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5020 u12 12),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2603 113),(R Z5410 u84 84),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3559,Z5796,Z3559,Z3559⟩⟩,⟨⟨(R u93 Z1293 93),(R Z4542 u96 96),Z7585,(R u93 Z1293 93)⟩,⟨Z2171,Z5118,Z2171,Z2171⟩,⟨(R u113 Z2928 113),(R Z5509 u87 87),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3732,(R Z6082 u70 70),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4099 u12 12),(R (R Z6718 u68 68) u70 70),(R u65 Z128 65)⟩,⟨(R (R Z1464 u84 84) u96 96),Z4722,(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨(R u109 Z2315 109),(R Z5236 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3072,Z5622,Z3072,Z3072⟩⟩,⟨⟨Z564,Z4246,(R Z6949 u70 70),Z564⟩,⟨Z1755,(R (R Z4966 u12 12) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R (R Z5338 u84 84) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R Z5722 u96 96),Z3339,Z3339⟩⟩,⟨⟨Z960,(R Z4415 u87 87),Z7344,Z960⟩,⟨Z1946,(R Z5039 u12 12),Z1946,Z1946⟩,⟨(R Z2653 u56 56),(R (R Z5435 u86 86) u103 103),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3594,(R Z5820 u103 103),Z3594,Z3594⟩⟩,⟨⟨Z1333,Z4572,Z7690,Z1333⟩,⟨Z2198,(R Z5138 u96 96),Z2198,Z2198⟩,⟨Z2979,(R Z5529 u87 87),Z2979,Z2979⟩,⟨Z3794,(R Z6162 u71 71),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z314,(R Z4131 u86 86),(R (R Z6756 u68 68) u104 104),Z314⟩,⟨(R u93 Z1493 93),(R Z4912 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R Z5258 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3103 u128 128),Z5646,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4296 u84 84),(R Z6995 u70 70),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1813 u103 103),(R (R Z4983 u12 12) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),(R (R Z5364 u84 84) u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3430,(R Z5741 u96 96),Z3430,Z3430⟩⟩,⟨⟨Z1009,Z4458,Z7519,Z1009⟩,⟨Z1987,Z5060,Z1987,Z1987⟩,⟨Z2734,(R (R Z5458 u86 86) u96 96),Z2734,Z2734⟩,⟨Z3645,Z5845,Z3645,Z3645⟩⟩,⟨⟨Z1364,Z4604,Z7725,Z1364⟩,⟨Z2238,Z5163,Z2238,Z2238⟩,⟨Z2999,(R Z5552 u87 87),Z2999,Z2999⟩,⟨Z3854,Z6378,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3889,Z6554,(R u65 Z27 65)⟩,⟨Z1406,(R Z4648 u103 103),(R Z7798 u104 104),Z1406⟩,⟨Z2274,Z5191,Z2274,Z2274⟩,⟨Z3034,(R Z5578 u87 87),Z3034,Z3034⟩⟩,⟨⟨Z500,Z4179,(R Z6832 u68 68),Z500⟩,⟨(R u29 Z1556 29),(R Z4934 u12 12),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R Z5286 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z5677,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z816 80),(R Z4344 u86 86),(R (R Z7099 u71 71) u104 104),(R u80 Z816 80)⟩,⟨Z1834,(R (R Z5005 u12 12) u96 96),Z1834,Z1834⟩,⟨Z2575,(R (R Z5392 u84 84) u103 103),Z2575,Z2575⟩,⟨Z3505,Z5777,Z3505,Z3505⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4520 u96 96),Z7552,(R Z1170 u24 24)⟩,⟨(R u109 Z2121 109),(R Z5101 u86 86),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2818 120),(R Z5492 u86 86),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3707,(R Z6006 u68 68),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4079 u12 12) u96 96),Z6638,(R u65 Z69 65)⟩,⟨Z1428,Z4688,Z1428,Z1428⟩,⟨Z2290,(R Z5220 u86 86),Z2290,Z2290⟩,⟨Z3056,(R Z5605 u96 96),Z3056,Z3056⟩⟩,⟨⟨(R Z534 u12 12),Z4215,(R Z6869 u68 68),(R Z534 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4953 u12 12) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5312,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z5708 u96 96),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨Z898,(R Z4383 u87 87),(R Z7257 u104 104),Z898⟩,⟨Z1871,(R Z5024 u12 12),Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R Z5417 u84 84),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3569,Z5801,Z3569,Z3569⟩⟩,⟨⟨Z1310,(R Z4547 u96 96),(R Z7606 u104 104),Z1310⟩,⟨Z2179,Z5122,Z2179,Z2179⟩,⟨Z2946,(R Z5514 u87 87),Z2946,Z2946⟩,⟨Z3738,(R Z6114 u71 71),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4111 u12 12),(R (R Z6727 u68 68) u70 70),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1476 29),Z4727,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z5242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3082,(R Z5627 u103 103),Z3082,Z3082⟩⟩,⟨⟨(R u80 Z598 80),Z4252,(R Z6955 u70 70),(R u80 Z598 80)⟩,⟨Z1761,(R (R Z4970 u12 12) u87 87),Z1761,Z1761⟩,⟨(R u113 Z2510 113),(R Z5343 u84 84),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3355,(R (R Z5726 u96 96) u103 103),Z3355,Z3355⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4426 u96 96),Z7494,(R (R Z985 u84 84) u87 87)⟩,⟨Z1950,(R Z5044 u12 12),Z1950,Z1950⟩,⟨Z2662,(R Z5440 u86 86),Z2662,Z2662⟩,⟨Z3615,(R Z5825 u103 103),Z3615,Z3615⟩⟩,⟨⟨Z1348,Z4584,Z7695,Z1348⟩,⟨Z2209,(R Z5142 u96 96),Z2209,Z2209⟩,⟨Z2986,(R (R Z5533 u87 87) u96 96),Z2986,Z2986⟩,⟨Z3800,Z6211,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z320,(R Z4146 u96 96),(R (R Z6798 u68 68) u104 104),Z320⟩,⟨(R u29 Z1502 29),(R Z4916 u12 12),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R Z5262 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z5653 u96 96),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4308 u84 84),(R (R Z7012 u70 70) u104 104),(R Z695 u16 16)⟩,⟨Z1818,(R Z4988 u12 12),Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R (R Z5368 u84 84) u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3455,(R Z5746 u96 96),Z3455,Z3455⟩⟩,⟨⟨(R u29 Z1056 29),Z4466,Z7527,(R u29 Z1056 29)⟩,⟨Z1998,(R Z5065 u103 103),Z1998,Z1998⟩,⟨(R Z2760 u56 56),(R (R Z5463 u86 86) u96 96),(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3656,Z5856,Z3656,Z3656⟩⟩,⟨⟨Z1374,Z4618,Z7736,Z1374⟩,⟨Z2242,(R Z5169 u103 103),Z2242,Z2242⟩,⟨Z3009,(R Z5557 u87 87),Z3009,Z3009⟩,⟨Z3860,Z6415,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3874,Z6494,(R u1 Z15 1)⟩,⟨Z1383,(R Z4628 u103 103),Z7748,Z1383⟩,⟨Z2248,Z5175,Z2248,Z2248⟩,⟨Z3020,(R (R Z5563 u87 87) u103 103),Z3020,Z3020⟩⟩,⟨⟨Z429,Z4156,(R Z6803 u68 68),Z429⟩,⟨(R u29 Z1507 29),(R (R Z4922 u12 12) u86 86),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z5268,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5658 u96 96),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4319 u86 86),(R Z7082 u71 71),(R Z746 u16 16)⟩,⟨Z1823,(R Z4993 u12 12),Z1823,Z1823⟩,⟨(R u49 Z2532 49),(R Z5375 u84 84),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,Z5756,Z3463,Z3463⟩⟩,⟨⟨Z1114,Z4487,Z7535,Z1114⟩,⟨Z2032,Z5071,Z2032,Z2032⟩,⟨(R u120 Z2772 120),(R Z5474 u86 86),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3677,Z5867,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4054 u12 12),Z6578,(R u65 Z34 65)⟩,⟨Z1411,Z4662,Z7823,Z1411⟩,⟨Z2279,(R Z5201 u84 84),Z2279,Z2279⟩,⟨Z3043,(R Z5586 u87 87),Z3043,Z3043⟩⟩,⟨⟨Z508,Z4187,(R Z6841 u68 68),Z508⟩,⟨(R u29 Z1567 29),(R (R Z4939 u12 12) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z5293,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,(R Z5685 u103 103),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4352 u86 86),(R Z7122 u71 71),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1840,(R (R Z5011 u12 12) u96 96),Z1840,Z1840⟩,⟨(R u49 Z2586 49),(R Z5401 u84 84),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3531,Z5787,Z3531,Z3531⟩⟩,⟨⟨Z1254,(R Z4527 u96 96),Z7561,Z1254⟩,⟨Z2152,(R Z5108 u87 87),Z2152,Z2152⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z5498 u86 86),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,⟨Z3715,(R Z6035 u70 70),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4087 u12 12),Z6678,(R u1 Z90 1)⟩,⟨Z1443,Z4700,Z1443,Z1443⟩,⟨(R u45 Z2300 45),(R Z5226 u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3063 64),Z5612,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z548,Z4234,(R (R Z6887 u70 70) u71 71),Z548⟩,⟨Z1723,(R (R (R Z4958 u12 12) u86 86) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2494 49),(R (R Z5322 u84 84) u86 86),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3323,(R Z5714 u96 96),Z3323,Z3323⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4402 u87 87),Z7311,(R (R Z932 u84 84) u86 86)⟩,⟨Z1924,(R (R Z5030 u12 12) u103 103),Z1924,Z1924⟩,⟨Z2626,(R (R Z5424 u86 86) u87 87),Z2626,Z2626⟩,⟨Z3578,Z5808,Z3578,Z3578⟩⟩,⟨⟨Z1322,Z4556,Z7618,Z1322⟩,⟨Z2185,(R Z5130 u103 103),Z2185,Z2185⟩,⟨Z2965,(R Z5520 u87 87),Z2965,Z2965⟩,⟨Z3761,(R Z6136 u71 71),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4118 u12 12),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),(R Z4904 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z5249,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3093,Z5637,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4270 u84 84) u96 96),(R Z6965 u70 70),(R u80 Z610 80)⟩,⟨Z1774,(R (R Z4976 u12 12) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z5354 u84 84),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3380,(R Z5732 u96 96),Z3380,Z3380⟩⟩,⟨⟨Z993,(R Z4439 u103 103),Z7512,Z993⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5050 u12 12),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u49 Z2682 49),(R Z5447 u86 86),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,(R Z5835 u103 103),Z3620,Z3620⟩⟩,⟨⟨Z1356,(R Z4592 u103 103),(R Z7705 u104 104),Z1356⟩,⟨Z2223,Z5152,Z2223,Z2223⟩,⟨Z2991,(R (R Z5539 u87 87) u96 96),Z2991,Z2991⟩,⟨Z3821,Z6351,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,Z6514,(R u65 Z20 65)⟩,⟨Z1392,(R Z4638 u103 103),Z7761,Z1392⟩,⟨Z2259,Z5180,Z2259,Z2259⟩,⟨Z3026,(R Z5567 u87 87),Z3026,Z3026⟩⟩,⟨⟨Z465,Z4163,(R Z6812 u68 68),Z465⟩,⟨(R u93 Z1532 93),(R (R Z4926 u12 12) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),(R Z5277 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3205 u128 128),Z5663,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4328 u86 86) u96 96),(R (R Z7087 u71 71) u104 104),(R u80 Z756 80)⟩,⟨Z1827,(R Z4997 u12 12),Z1827,Z1827⟩,⟨(R u113 Z2552 113),(R Z5381 u84 84),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R Z5766 u103 103),Z3489,Z3489⟩⟩,⟨⟨Z1120,Z4506,(R Z7541 u104 104),Z1120⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z5080 u84 84) u103 103),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2787,(R (R Z5483 u86 86) u103 103),Z2787,Z2787⟩,⟨Z3684,(R (R Z5958 u68 68) u71 71),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4067 u12 12) u87 87),Z6588,(R u1 Z38 1)⟩,⟨Z1415,Z4668,Z7835,Z1415⟩,⟨Z2283,(R Z5209 u86 86),Z2283,Z2283⟩,⟨Z3048,Z5597,Z3048,Z3048⟩⟩,⟨⟨Z512,(R Z4198 u87 87),(R Z6850 u68 68),Z512⟩,⟨(R u93 Z1592 93),(R (R (R Z4944 u12 12) u84 84) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z5300,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3270 64),Z5695,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4367 u86 86),(R Z7154 u71 71),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,(R Z5016 u12 12),Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R Z5406 u84 84),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3540,(R Z5793 u103 103),Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1281 93),(R Z4534 u96 96),Z7582,(R u93 Z1281 93)⟩,⟨Z2159,(R Z5113 u87 87),Z2159,Z2159⟩,⟨(R u49 Z2908 49),(R Z5506 u86 86),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3722,(R (R Z6070 u70 70) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4094 u12 12),Z6684,(R u1 Z101 1)⟩,⟨(R (R Z1461 u84 84) u96 96),Z4706,(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u45 Z2312 45),(R Z5232 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3069 64),Z5618,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z561,Z4243,(R (R Z6924 u70 70) u104 104),Z561⟩,⟨Z1749,(R (R Z4963 u12 12) u86 86),Z1749,Z1749⟩,⟨(R u49 Z2500 49),(R (R Z5331 u84 84) u87 87),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3333,(R Z5718 u96 96),Z3333,Z3333⟩⟩,⟨⟨Z941,(R Z4411 u87 87),Z7323,Z941⟩,⟨Z1940,(R (R Z5035 u12 12) u103 103),Z1940,Z1940⟩,⟨(R Z2650 u56 56),(R (R Z5429 u86 86) u87 87),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3589,Z5815,Z3589,Z3589⟩⟩,⟨⟨Z1329,Z4564,Z7625,Z1329⟩,⟨Z2189,Z5135,Z2189,Z2189⟩,⟨Z2975,(R Z5525 u87 87),Z2975,Z2975⟩,⟨Z3767,(R Z6150 u71 71),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z267,Z4123,(R Z6750 u68 68),Z267⟩,⟨(R u93 Z1489 93),(R Z4909 u12 12),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z5255,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3100 u128 128),Z5642,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4280 u84 84),(R Z6987 u70 70),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1799,(R (R Z4980 u12 12) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2519 113),(R Z5361 u84 84),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3405,(R Z5737 u96 96),Z3405,Z3405⟩⟩,⟨⟨Z1003,Z4450,Z7516,Z1003⟩,⟨Z1978,(R Z5057 u84 84),Z1978,Z1978⟩,⟨(R u113 Z2719 113),(R (R Z5455 u86 86) u96 96),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3639,Z5841,Z3639,Z3639⟩⟩,⟨⟨Z1360,Z4600,Z7714,Z1360⟩,⟨Z2233,Z5158,Z2233,Z2233⟩,⟨Z2996,(R Z5549 u87 87),Z2996,Z2996⟩,⟨Z3843,Z6367,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R Z6538 u104 104),(R u65 Z24 65)⟩,⟨Z1396,(R Z4643 u103 103),Z7778,Z1396⟩,⟨Z2271,Z5185,Z2271,Z2271⟩,⟨Z3031,(R Z5572 u87 87),Z3031,Z3031⟩⟩,⟨⟨Z489,Z4170,(R Z6829 u68 68),Z489⟩,⟨Z1553,(R Z4930 u12 12),Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z5282,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,(R Z5672 u103 103),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z4338 u86 86) u103 103),(R Z7091 u71 71),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1831,(R (R Z5002 u12 12) u96 96),Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R Z5387 u84 84),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,Z5772,Z3500,Z3500⟩⟩,⟨⟨Z1167,(R Z4516 u96 96),Z7546,Z1167⟩,⟨(R u45 Z2084 45),(R Z5097 u86 86),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2808 u56 56),(R Z5488 u86 86),(R Z2808 u56 56),(R Z2808 u56 56)⟩,⟨Z3691,(R Z5990 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4075 u12 12),(R Z6616 u104 104),(R u1 Z42 1)⟩,⟨Z1422,Z4676,Z1422,Z1422⟩,⟨Z2287,(R Z5216 u86 86),Z2287,Z2287⟩,⟨Z3052,(R Z5601 u96 96),Z3052,Z3052⟩⟩,⟨⟨Z530,(R Z4210 u96 96),(R (R Z6859 u68 68) u104 104),Z530⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4950 u12 12) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2457 u16 16),Z5306,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3277 64),Z5701,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z894,(R (R Z4378 u87 87) u96 96),Z7245,Z894⟩,⟨(R Z1868 u68 68),(R (R Z5021 u12 12) u103 103),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2604 113),(R Z5411 u84 84),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3563,Z5797,Z3563,Z3563⟩⟩,⟨⟨Z1304,(R Z4543 u96 96),Z7588,Z1304⟩,⟨Z2176,(R Z5119 u103 103),Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R (R Z5510 u87 87) u96 96),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3733,(R Z6086 u70 70),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4103 u12 12),(R (R Z6720 u68 68) u70 70),(R u65 Z129 65)⟩,⟨(R (R Z1465 u84 84) u96 96),Z4723,(R (R Z1465 u84 84) u96 96),(R (R Z1465 u84 84) u96 96)⟩,⟨(R u109 Z2316 109),Z5238,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3076,Z5624,Z3076,Z3076⟩⟩,⟨⟨(R u80 Z592 80),Z4247,(R (R Z6951 u70 70) u104 104),(R u80 Z592 80)⟩,⟨Z1756,(R (R Z4967 u12 12) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R (R Z5339 u84 84) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,(R Z5723 u96 96),Z3351,Z3351⟩⟩,⟨⟨Z962,(R Z4416 u87 87),Z7390,Z962⟩,⟨Z1947,(R Z5040 u12 12),Z1947,Z1947⟩,⟨(R Z2654 u56 56),(R Z5436 u86 86),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3595,(R Z5821 u103 103),Z3595,Z3595⟩⟩,⟨⟨Z1344,Z4579,Z7691,Z1344⟩,⟨Z2199,(R Z5139 u96 96),Z2199,Z2199⟩,⟨Z2983,(R Z5530 u87 87),Z2983,Z2983⟩,⟨Z3795,Z6199,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z315,(R Z4134 u87 87),(R Z6768 u68 68),Z315⟩,⟨(R u93 Z1499 93),(R (R Z4913 u12 12) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R Z5259 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3104 u128 128),Z5650,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z671,(R Z4302 u84 84),(R Z7003 u70 70),Z671⟩,⟨(R Z1814 u103 103),(R Z4984 u12 12),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),(R (R (R Z5365 u84 84) u96 96) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R Z5742 u96 96),Z3451,Z3451⟩⟩,⟨⟨(R Z1015 u24 24),Z4459,Z7522,(R Z1015 u24 24)⟩,⟨Z1989,Z5061,Z1989,Z1989⟩,⟨Z2754,(R (R Z5459 u86 86) u96 96),Z2754,Z2754⟩,⟨Z3647,Z5846,Z3647,Z3647⟩⟩,⟨⟨Z1368,Z4611,(R Z7733 u104 104),Z1368⟩,⟨Z2239,Z5164,Z2239,Z2239⟩,⟨Z3002,(R Z5553 u87 87),Z3002,Z3002⟩,⟨Z3855,Z6382,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3891,Z6562,(R u65 Z28 65)⟩,⟨Z1407,Z4651,(R Z7799 u104 104),Z1407⟩,⟨Z2275,Z5192,Z2275,Z2275⟩,⟨Z3035,(R Z5579 u87 87),Z3035,Z3035⟩⟩,⟨⟨Z501,Z4180,(R Z6833 u68 68),Z501⟩,⟨(R u29 Z1557 29),(R Z4935 u12 12),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R Z5287 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3258 u128 128),(R Z5680 u103 103),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4347 u86 86),(R Z7101 u71 71),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1835,(R (R Z5006 u12 12) u96 96),Z1835,Z1835⟩,⟨(R u49 Z2576 49),(R (R Z5395 u84 84) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3506,Z5780,Z3506,Z3506⟩⟩,⟨⟨(R Z1171 u24 24),(R (R Z4521 u96 96) u103 103),Z7553,(R Z1171 u24 24)⟩,⟨Z2136,(R Z5102 u87 87),Z2136,Z2136⟩,⟨(R (R Z2839 u87 87) u103 103),(R Z5493 u86 86),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩,⟨Z3708,(R Z6010 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4080 u12 12) u96 96),Z6654,(R u65 Z70 65)⟩,⟨Z1431,Z4691,Z1431,Z1431⟩,⟨Z2291,(R Z5221 u86 86),Z2291,Z2291⟩,⟨(R u64 Z3057 64),(R Z5606 u96 96),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4218,(R Z6870 u68 68),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4954 u12 12) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),(R (R (R Z5313 u84 84) u86 86) u87 87),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R Z3286 u56 56) 64),(R (R Z5709 u96 96) u103 103),(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨Z906,(R Z4386 u87 87),Z7258,Z906⟩,⟨(R u45 Z1873 45),(R Z5026 u12 12),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),(R (R Z5418 u86 86) u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3570,Z5802,Z3570,Z3570⟩⟩,⟨⟨Z1311,(R Z4548 u96 96),(R Z7607 u104 104),Z1311⟩,⟨Z2180,Z5124,Z2180,Z2180⟩,⟨Z2956,(R Z5515 u87 87),Z2956,Z2956⟩,⟨Z3741,(R Z6118 u71 71),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4112 u12 12),(R (R Z6734 u68 68) u71 71),(R Z164 u8 8)⟩,⟨(R u29 Z1477 29),Z4728,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z5244,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3086,(R Z5629 u103 103),Z3086,Z3086⟩⟩,⟨⟨Z601,(R (R Z4254 u84 84) u86 86),(R Z6960 u70 70),Z601⟩,⟨Z1762,(R (R (R Z4971 u12 12) u87 87) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2511 113),(R Z5347 u84 84),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R (R Z5727 u96 96) u103 103),Z3357,Z3357⟩⟩,⟨⟨(R Z986 u84 84),(R Z4427 u96 96),Z7495,(R Z986 u84 84)⟩,⟨Z1956,(R Z5045 u12 12),Z1956,Z1956⟩,⟨(R u120 Z2665 120),(R Z5441 u86 86),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3616,(R Z5826 u103 103),Z3616,Z3616⟩⟩,⟨⟨Z1349,Z4587,(R Z7697 u104 104),Z1349⟩,⟨Z2210,(R Z5143 u96 96),Z2210,Z2210⟩,⟨Z2987,(R (R (R Z5534 u87 87) u96 96) u103 103),Z2987,Z2987⟩,⟨Z3811,Z6214,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4147 u96 96),(R Z6799 u68 68),(R Z322 u8 8)⟩,⟨(R u29 Z1503 29),(R Z4918 u12 12),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),(R Z5263 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z5654 u96 96),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z696,(R Z4310 u84 84),(R (R Z7014 u70 70) u104 104),Z696⟩,⟨Z1819,(R Z4989 u12 12),Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R (R Z5370 u84 84) u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,(R Z5750 u96 96),Z3456,Z3456⟩⟩,⟨⟨(R u29 Z1057 29),Z4467,(R Z7531 u104 104),(R u29 Z1057 29)⟩,⟨Z1999,Z5066,Z1999,Z1999⟩,⟨(R u120 Z2762 120),(R (R Z5465 u86 86) u103 103),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3670,Z5860,Z3670,Z3670⟩⟩,⟨⟨Z1375,Z4619,Z7739,Z1375⟩,⟨Z2243,(R Z5170 u103 103),Z2243,Z2243⟩,⟨Z3011,(R Z5558 u87 87),Z3011,Z3011⟩,⟨Z3861,(R Z6418 u104 104),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29082 ok29082)
