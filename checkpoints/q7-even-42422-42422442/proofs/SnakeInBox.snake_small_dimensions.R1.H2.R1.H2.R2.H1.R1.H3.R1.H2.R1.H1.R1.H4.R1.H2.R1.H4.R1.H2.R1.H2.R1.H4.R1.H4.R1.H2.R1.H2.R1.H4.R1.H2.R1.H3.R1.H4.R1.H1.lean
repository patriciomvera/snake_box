import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s42574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 1130531062973005892) (lf 57349)) (node (lf 11342758052) (lf 864785690951942188) (lf 11342758052) (lf 11342758052)) (node (lf 15638077641) (lf 1116979579476443166) (lf 15638077641) (lf 15638077641)) (node (lf 15638257831) (lf 7527136368864564609070) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 3539287) (lf 639588113840177160) (lf 5033287691)) (node (lf 4362412049) (lf 1144014369366499382) (lf 4362412049) (lf 4362412049)) (node (lf 53331750395921) (lf 1135012669683630144) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 9371864829330008408128) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 774698305241579536) (lf 9076734911060837531662) (lf 5435957261)) (node (lf 11511308769138242404392) (lf 1144050653250650179) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843401) (lf 7527136360068471586846) (lf 1843401) (lf 1843401)) (node (lf 113039213253971786519461942) (lf 882790748511567884) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1466531) (lf 136352529350776) (lf 1108015258624950328) (lf 1466531)) (node (lf 17248559295) (lf 9150368766067990708240) (lf 17248559295) (lf 17248559295)) (node (lf 193520556802128) (lf 7822338313941447966760) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445872513899808129212) (lf 138005219033110) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335431) (lf 3195179) (lf 1130531063107223622) (lf 1335431)) (node (lf 7315234859) (lf 1144008871808360492) (lf 7315234859) (lf 7315234859)) (node (lf 59928551661581) (lf 783720903631814700) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 9371954891426951331886) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112710479093899) (lf 3309923) (lf 1098968476816801800) (lf 112710479093899)) (node (lf 31339638579221) (lf 1116998268757762112) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 1144030864054665300) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 9150539935839179931724) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327047) (lf 900827137522073616) (lf 1044949469739221014) (lf 30238650327047)) (node (lf 2056383) (lf 1116978479159509008) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 6715389554328785485864) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 738675560569667598) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229502117) (lf 864777994370547742) (lf 9076734941847163109446) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 7896026197850478526480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 9372080988917983051816) (lf 1876163) (lf 1876163)) (node (lf 141304359002305) (lf 1130533259848810532) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 1130534362313244752) (lf 4630683653)) (node (lf 3154468879) (lf 963865983540813870) (lf 3154468879) (lf 3154468879)) (node (lf 130306960629957) (lf 918829991964803118) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 9371810779537410097204) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980976582788) (lf 3211639) (lf 936856480001851400) (lf 7527046286980976582788)) (node (lf 1098981675319574692) (lf 954875284275494988) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443482325) (lf 7527028273677414498334) (lf 16443482325) (lf 16443482325)) (node (lf 112434676557187077582389300) (lf 90170355646472) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1302559) (lf 86871888125982) (lf 8707800041680603316260) (lf 1302559)) (node (lf 12953559213) (lf 9371657637358869921808) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 9371729708147047514152) (lf 15101305045) (lf 15101305045)) (node (lf 1693419988264583224) (lf 1130538755930636302) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 100616656707719) (lf 1144021518340046878) (lf 9076870070726705397868) (lf 100616656707719)) (node (lf 12027736542807803314182) (lf 9371846788543219826704) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258181) (lf 7379562415175108132908) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 1044926383417786406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 140754334580840) (lf 4765048839)) (node (lf 3154485289) (lf 1008913530995081268) (lf 3154485289) (lf 3154485289)) (node (lf 16040681671) (lf 1144013271868620852) (lf 16040681671) (lf 16040681671)) (node (lf 130307497500845) (lf 9371864823832450269238) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745239183) (lf 3359103) (lf 140753863868424) (lf 11745239183)) (node (lf 135252212596902) (lf 1144030866671910996) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101255893) (lf 7084333437505344225310) (lf 15101255893) (lf 15101255893)) (node (lf 9298276040563618513076) (lf 130852286480392) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1581213) (lf 105563585773603) (lf 1153035864956862502) (lf 1581213)) (node (lf 8523341879) (lf 7379472327789397770256) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 9297978760649094119464) (lf 6376054815) (lf 6376054815)) (node (lf 1007723) (lf 138005084798996) (lf 1007723) (lf 1007723))) (node (node (lf 2751782921) (lf 963877533915988008) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874309) (lf 9298167898639304491024) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 9371954890327439704108) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 114359611818040) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 1130534361507938372) (lf 155655)) (node (lf 15570641062) (lf 954857684640227372) (lf 15570641062) (lf 15570641062)) (node (lf 5167996939) (lf 783718704608559144) (lf 5167996939) (lf 5167996939)) (node (lf 16577781959) (lf 9150449847353957941294) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3539291) (lf 936826793187459080) (lf 11476787339)) (node (lf 11215908652483279650832) (lf 918839888039215168) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 5436416017) (lf 1117002669220626504) (lf 5436416017) (lf 5436416017)) (node (lf 1144045712696983726) (lf 8265105220901695832128) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026940559) (lf 810737552788455440) (lf 1153056754067488782) (lf 14026940559)) (node (lf 1007677) (lf 711654512695427088) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 9150449838557864919070) (lf 778333) (lf 778333)) (node (lf 136905775538391) (lf 1044920335097200652) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 55528894341157) (lf 139651064234110) (lf 8560181070686570725444) (lf 55528894341157)) (node (lf 581699) (lf 7084360451406527102992) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 9298077839840896450600) (lf 17248821457) (lf 17248821457)) (node (lf 14093884496544902398014) (lf 90170355810340) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597579) (lf 3195187) (lf 1130534361642156102) (lf 1597579)) (node (lf 59926403915789) (lf 819750794189783086) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 900814493943660588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425608) (lf 7084369478396991160372) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95118293082253) (lf 3211625) (lf 936839987327189000) (lf 95118293082253)) (node (lf 31339638464533) (lf 1135014321366990912) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1144031963566293078) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 9372081008709192351820) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 954842291477438480) (lf 747687701855387684) (lf 10256777031044682629126)) (node (lf 1400987) (lf 6346391609265000529936) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 7822194198753371848744) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363702) (lf 137998239203342) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412490009117514285188) (lf 918841536971112478) (lf 9076861042636729712710) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 9371765723749927010320) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 8264925065921484406828) (lf 1892547) (lf 1892547)) (node (lf 141304224751809) (lf 1107975678689460260) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 140751448268880) (lf 13221798021)) (node (lf 61026049777679) (lf 1116999921649516590) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 1116988375569465390) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501035) (lf 9150539922645040398388) (lf 8389501035) (lf 8389501035))) (node (node (lf 25840603766799) (lf 3424633) (lf 936857579513495560) (lf 25840603766799)) (node (lf 65424767508519) (lf 1117004870861127756) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003799) (lf 9297915704756752678942) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641320629) (lf 16844783624) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777399822) (lf 107213659275304) (lf 1153035864822644772) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 7084306408210998558736) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 7527082322370501181480) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554793) (lf 16844783636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875364007) (lf 878297596123529256) (lf 1153056760912593012) (lf 127005875364007)) (node (lf 13490512007) (lf 9150503874056812068880) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 8265006130714777223212) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1071947981182058534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 108862792384647) (lf 3244363) (lf 1130537662727225452) (lf 108862792384647)) (node (lf 4362461225) (lf 864791188308672547) (lf 4362461225) (lf 4362461225)) (node (lf 16040648847) (lf 954863187030343734) (lf 16040648847) (lf 16040648847)) (node (lf 1067481769849749676) (lf 9298167919530025418806) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 3506559) (lf 6125057699778824273932) (lf 11745222791)) (node (lf 31339772813353) (lf 1135024766928781398) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711950551) (lf 8264925058224903012382) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040562678857908) (lf 135250333057032) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1581201) (lf 109961632350243) (lf 936856480001851448) (lf 1581201)) (node (lf 12953575607) (lf 8264916043329066860560) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 7822284270745919422504) (lf 1827031) (lf 1827031)) (node (lf 2056427) (lf 91269867290646) (lf 2056427) (lf 2056427))) (node (node (lf 57727112241161) (lf 1116999921246863400) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532530700077023300) (lf 9372080975723843518480) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986815079) (lf 7084360467899201519662) (lf 7986815079) (lf 7986815079)) (node (lf 3244303) (lf 129752774836280) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 1130538759554515012) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 1008900885470511148) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 900812294920405032) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 9150485876150976970798) (lf 1908841) (lf 1908841))) (node (node (lf 24740152582155) (lf 3440993) (lf 107756703105032) (lf 24740152582155)) (node (lf 12282405043) (lf 954870336271843392) (lf 12282405043) (lf 12282405043)) (node (lf 14027432081) (lf 963882480913006668) (lf 14027432081) (lf 14027432081)) (node (lf 7449944145) (lf 9150593972437638709312) (lf 7449944145) (lf 7449944145))) (node (node (lf 115460667555987) (lf 819744752043212816) (lf 140751447654420) (lf 115460667555987)) (node (lf 1564861) (lf 810733704497758224) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 9298113863140357341214) (lf 680011) (lf 680011)) (node (lf 140204444672183) (lf 1071941932861472780) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88255274414891845003001860) (lf 783715955963707422) (lf 9076734940747651481668) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 8264952072126085890064) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 9371900844932887904296) (lf 843877) (lf 843877)) (node (lf 140204310388927) (lf 1130512369127571492) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 872488965) (lf 3424567) (lf 140750777180230) (lf 872488965)) (node (lf 130303739076749) (lf 864786790463569966) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1008900885000749100) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020816129196200) (lf 9297978767246163886132) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 112710479093893) (lf 3285391) (lf 107756703383560) (lf 112710479093893)) (node (lf 64324987297813) (lf 918844288233209928) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 1135043456009207928) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 85221546491912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 1008885487811190800) (lf 1153012775078117412) (lf 253979)) (node (lf 1548349) (lf 7084261372214724771856) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 6641611585233067819048) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 936833944174329870) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88858040197222780681601030) (lf 963877533244899358) (lf 9076861048134287851600) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 7896071233846752313360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 9297969755648862617644) (lf 1925283) (lf 1925283)) (node (lf 9482770506747171569856) (lf 91269867438118) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1071984265065775208) (lf 1543577607)) (node (lf 131403384938639) (lf 1144009973803499566) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 864790094971142196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 7822284278442500816950) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961376916589078724614) (lf 3219847) (lf 1044949469739221000) (lf 9961376916589078724614)) (node (lf 65424633159703) (lf 1144026468625399884) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 7084324430306089467934) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028053) (lf 138001997414408) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671595665) (lf 95667980976163) (lf 1044926379994841126) (lf 10671595665)) (node (lf 16980091037) (lf 7895963147455695224848) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 9371756729744811786280) (lf 14832738461) (lf 14832738461)) (node (lf 16712130793) (lf 114359611818004) (lf 16712130793) (lf 16712130793))) (node (node (lf 8486285992611741450374) (lf 819747494782369827) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 9150539902853831098384) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304034852) (lf 7822338316140471222316) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3547567) (lf 1107976778201088038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061023700435124228) (lf 3457357) (lf 140754334613612) (lf 9740061023700435124228)) (node (lf 532527) (lf 918841538581725238) (lf 532527) (lf 532527)) (node (lf 1071978771065159822) (lf 1135007172125491254) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1957999) (lf 9150485886046581620800) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 85771571191824) (lf 1153035863212032012) (lf 9346855575561)) (node (lf 66524279136297) (lf 1117015865977405536) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040023) (lf 7084360459103108497438) (lf 2040023) (lf 2040023)) (node (lf 69827109511255) (lf 698136016963354636) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1008911880251736208) (lf 112163273539660) (lf 1044943972181000248) (lf 1008911880251736208)) (node (lf 12819292335) (lf 6641611572038928285712) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 9298023796645367906344) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675216444) (lf 138001863180310) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833158153) (lf 1144021519011135528) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512069) (lf 810734804814692382) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 7084369475098456277038) (lf 7449927751) (lf 7449927751)) (node (lf 3293461) (lf 138005084799032) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 140754334285892) (lf 1335429)) (node (lf 15772000427) (lf 1135001675037114412) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 1008898685977493544) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 9298113871936450363438) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 90163711868936) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 1008911880586788928) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 1144026466008154188) (lf 123709085556881) (lf 123709085556881)) (node (lf 893033) (lf 9372062987713613070400) (lf 893033) (lf 893033))) (node (node (lf 1243039678052057092) (lf 864770297789153296) (lf 936838887815544854) (lf 1243039678052057092)) (node (lf 2056381) (lf 918820095554846736) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 9298167906335885885470) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 140747891376140) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125905692598437) (lf 878300893987373086) (lf 9076861041537218084932) (lf 125905692598437)) (node (lf 46734412161093) (lf 7084369458605781860368) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 9150593959243499175976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099197104318) (lf 1130517866685792292) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409392645) (lf 3309881) (lf 1130531063778312272) (lf 1409392645)) (node (lf 1062952877763674252) (lf 900815587818102830) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 810743600907714606) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 7896071253637961613364) (lf 7449960523) (lf 7449960523))) (node (node (lf 7526974222789667537028) (lf 3195253) (lf 129749620293640) (lf 7526974222789667537028)) (node (lf 103366241173668) (lf 1117002671837872200) (lf 103366241173668) (lf 103366241173668)) (node (lf 12544308438262509879316) (lf 6420223629252828135454) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867061) (lf 8254554120) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269899) (lf 1134986279256612880) (lf 140748494667812) (lf 1269899)) (node (lf 4094074925) (lf 7895918111459421437968) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 7822203205952626606120) (lf 8389402717) (lf 8389402717)) (node (lf 66528440295481) (lf 1130533258372415502) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811120685952352403462) (lf 1116999920575774750) (lf 1153056758496673872) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 9371810759746200797200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 8264961094718503436332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 891803996086911014) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 1108013062084804712) (lf 2617368583)) (node (lf 1071952929991475342) (lf 878301994975412276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040730823) (lf 963869286773473332) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639725) (lf 9298023804341949300790) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96216999387271) (lf 3441021) (lf 1099005860212703240) (lf 96216999387271)) (node (lf 135802505322663) (lf 1117009263874179139) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577716439) (lf 8264916051025648255006) (lf 16577716439) (lf 16577716439)) (node (lf 139104664461525) (lf 127553751547912) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1843359) (lf 98966516031540) (lf 7674737338654227218470) (lf 1843359)) (node (lf 4362592287) (lf 6420241635954756255760) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 7822239234749645635624) (lf 6510338135) (lf 6510338135)) (node (lf 17249018089) (lf 129752774836244) (lf 17249018089) (lf 17249018089))) (node (node (lf 2751782949) (lf 900812295390167080) (lf 2751782949) (lf 2751782949)) (node (lf 40136939708425) (lf 9150548910053085855760) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 9298113870836938735660) (lf 15638241445) (lf 15638241445)) (node (lf 3227913) (lf 107762541953080) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083120300038) (lf 3473749) (lf 140754334629998) (lf 9740205152083120300038)) (node (lf 368681) (lf 1008913531129298998) (lf 368681) (lf 368681)) (node (lf 53331750395977) (lf 954868684588482624) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584176538450182190) (lf 7896125303430559924288) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 44531361898505) (lf 878288798419763216) (lf 1153055654421626892) (lf 44531361898505)) (node (lf 66524816023593) (lf 1144037459110920259) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711852233) (lf 9297969747952281223198) (lf 16711852233) (lf 16711852233)) (node (lf 69826975260759) (lf 738675560435449868) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 417827) (lf 117660831678550) (lf 1071971067906097208) (lf 417827)) (node (lf 17114325167) (lf 7527055287578597376016) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348688) (lf 8265042157312772997160) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664527069) (lf 138004279394326) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7046897705) (lf 878300894926897196) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 918821195871780894) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 9150404811357684154414) (lf 6912794663) (lf 6912794663)) (node (lf 3277079) (lf 1130512371275055172) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 1062957274601717828) (lf 90117)) (node (lf 127554691580068) (lf 900827139401121836) (lf 127554691580068) (lf 127554691580068)) (node (lf 1044949476249747652) (lf 1134993977985957918) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 7822284274044454305838) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3359067) (lf 936825693675814920) (lf 9597722763)) (node (lf 532521) (lf 1144021519950659638) (lf 532521) (lf 532521)) (node (lf 5436448785) (lf 1144019868938387520) (lf 5436448785) (lf 5436448785)) (node (lf 140203773452463) (lf 9150539929242110165056) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957257) (lf 878296495001272336) (lf 1153035863346249742) (lf 5435957257)) (node (lf 516157) (lf 1144050657881211000) (lf 516157) (lf 516157)) (node (lf 2040033) (lf 7822284265248361283614) (lf 2040033) (lf 2040033)) (node (lf 113038991888536552793096246) (lf 891797947766325260) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1351717) (lf 138548935098435) (lf 140753863868472) (lf 1351717)) (node (lf 140750441922748) (lf 9297942718657935556624) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843423) (lf 7896125290236420390952) (lf 1843423) (lf 1843423)) (node (lf 9335178535360133824700) (lf 17181925398) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597575) (lf 3309867) (lf 1062958374113345606) (lf 1597575)) (node (lf 3020201997) (lf 1144021519279570988) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947140) (lf 810742501396086828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 9298276001523035996206) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552835723) (lf 3342691) (lf 140748494503944) (lf 112711552835723)) (node (lf 64325255864371) (lf 1116999922857476160) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309199059) (lf 1008923974744932438) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 9298113888429124780108) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371463) (lf 918813493921341456) (lf 140751447654422) (lf 47830836371463)) (node (lf 1466539) (lf 1134992877669023760) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 7084324435803647606824) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 747682759824424974) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125905692565637) (lf 878307491057238046) (lf 1153035867104346182) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 8264961079325340647440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 6715398563727063498796) (lf 1876131) (lf 1876131)) (node (lf 141304358969569) (lf 1071946881670430756) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 1098992668690514000) (lf 4630814725)) (node (lf 3154436111) (lf 963877534318641198) (lf 3154436111) (lf 3154436111)) (node (lf 121509793800333) (lf 954858788983832622) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 9150485879449511854132) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3252619) (lf 1044942872669356040) (lf 1171471)) (node (lf 134153036538020) (lf 963882476215304259) (lf 134153036538020) (lf 134153036538020)) (node (lf 16443416773) (lf 7822176178857304195102) (lf 16443416773) (lf 16443416773)) (node (lf 112434528969722038816768052) (lf 91269867290632) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 34636696838159) (lf 107212988186654) (lf 8781587017975575740452) (lf 34636696838159)) (node (lf 12953559197) (lf 6346436645261274316816) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 6715425583125804515368) (lf 15101305037) (lf 15101305037)) (node (lf 1693419988264484920) (lf 140754333843470) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 127005875314855) (lf 774711505823563816) (lf 9076897092324469669996) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 7822338300747308433424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 7527136367765052981292) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 1130531060959739942) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 1071986464089030764) (lf 11208351879)) (node (lf 4362461229) (lf 1116999922052169780) (lf 4362461229) (lf 4362461229)) (node (lf 13624729743) (lf 864791194482769974) (lf 13624729743) (lf 13624729743)) (node (lf 139104127393965) (lf 9371900852629469298742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 3383707) (lf 140753998102536) (lf 10671480971)) (node (lf 135252682399910) (lf 1008923970718318659) (lf 135252682399910) (lf 135252682399910)) (node (lf 14430150857) (lf 7379481342685233922078) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040563618382004) (lf 138004682096648) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1843357) (lf 105564056289344) (lf 1153049059096592422) (lf 1843357)) (node (lf 4228243487) (lf 7527046280379342618640) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 9371765736944066543656) (lf 8523603999) (lf 8523603999)) (node (lf 2072827) (lf 138005219033108) (lf 2072827) (lf 2072827))) (node (node (lf 7046766631) (lf 1008898686447255592) (lf 7046766631) (lf 7046766631)) (node (lf 44535120437257) (lf 9371954874934276915216) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 9298276000423524368428) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 138002668585016) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 1098986071620747332) (lf 548871)) (node (lf 15570641060) (lf 954870334929666092) (lf 15570641060) (lf 15570641060)) (node (lf 12175328511995280900106) (lf 810740302372831272) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781927) (lf 9298023799943902789678) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3318163) (lf 140747017928712) (lf 13624270987)) (node (lf 1466419) (lf 918839882200670272) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1135017067730141256) (lf 6510223377) (lf 6510223377)) (node (lf 7449976937) (lf 9150548936441364922432) (lf 7449976937) (lf 7449976937))) (node (node (lf 14026940557) (lf 810727102260609040) (lf 936838887815544852) (lf 14026940557)) (node (lf 516123) (lf 756690508969213968) (lf 516123) (lf 516123)) (node (lf 761939) (lf 9298023791147809767454) (lf 761939) (lf 761939)) (node (lf 136905775538359) (lf 1130531059214909452) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 55528894275589) (lf 756694358199435294) (lf 9076689904751377694788) (lf 55528894275589)) (node (lf 614467) (lf 7527082309176361648144) (lf 614467) (lf 614467)) (node (lf 1843409) (lf 9371864816135868874792) (lf 1843409) (lf 1843409)) (node (lf 14093884496544365527102) (lf 137999715598372) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3375413) (lf 1098987171132375110) (lf 1597587)) (node (lf 95119232770189) (lf 878301994572759086) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 918828892453175340) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425576) (lf 7379517383576880857140) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112710479126669) (lf 3309929) (lf 1044926379994693640) (lf 112710479126669)) (node (lf 64325255864357) (lf 1144019869408149568) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1117015863360159840) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 9371954913417183887446) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044239291965458) (lf 954870333050617872) (lf 7674593222366639472676) (lf 10256777044239291965458)) (node (lf 2056363) (lf 6420178585559972954128) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 9150359772062875484200) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968232630) (lf 882790748645785614) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8412526037914533249156) (lf 954849988058832926) (lf 8707908152260916215888) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 7379562399781945344016) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 9297942734051098345516) (lf 1892515) (lf 1892515)) (node (lf 141304224555201) (lf 1130538757407031332) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 107763146522757) (lf 3547567) (lf 140754334384208) (lf 107763146522757)) (node (lf 96218744414351) (lf 1135002771930857507) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 1135002774078980142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 9150593965840568942644) (lf 7315742797) (lf 7315742797))) (node (node (lf 25840603750411) (lf 3449251) (lf 1044943972181000200) (lf 25840603750411)) (node (lf 65424767508503) (lf 1135019264605519939) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 9371702681051725103134) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 107762541953032) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86441664369572064459407374) (lf 94568940011564) (lf 1153049058962374692) (lf 86441664369572064459407374)) (node (lf 16980091061) (lf 7379454313390888255504) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 7822230227550390878248) (lf 16980353237) (lf 16980353237)) (node (lf 16712130805) (lf 107762541953044) (lf 16712130805) (lf 16712130805))) (node (node (lf 127005875298439) (lf 810740302842593320) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503909063) (lf 9298077826646756917264) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 9150449846254446313516) (lf 7852564549) (lf 7852564549)) (node (lf 3416479) (lf 1130534359494672422) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133315338247) (lf 3293515) (lf 1108015261108060268) (lf 40133315338247)) (node (lf 3154452497) (lf 864791194952532022) (lf 3154452497) (lf 3154452497)) (node (lf 1071978771065159878) (lf 963870386285101110) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1135037413930401964) (lf 9371954895824997842998) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745353871) (lf 3539327) (lf 7674584201973245181964) (lf 11745353871)) (node (lf 66524279136309) (lf 1144031961552699459) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843415) (lf 9150368773764572102686) (lf 1843415) (lf 1843415)) (node (lf 2023543) (lf 138005219033096) (lf 2023543) (lf 2023543))) (node (node (lf 1843345) (lf 109961632350275) (lf 1044942872669356088) (lf 1843345)) (node (lf 12953575599) (lf 9150359758868735950864) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 7896071247040891846696) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 137999849668630) (lf 2072701) (lf 2072701))) (node (node (lf 3825541157) (lf 1134999476013858856) (lf 3825541157) (lf 3825541157)) (node (lf 12101424440460528091144) (lf 756691609286148126) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047274567) (lf 7822230230848925761582) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 138004547862584) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 140750642249755) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1008900880973979692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925323) (lf 918826693429919784) (lf 1925323) (lf 1925323)) (node (lf 8121032777) (lf 7822338317239982850094) (lf 8121032777) (lf 8121032777))) (node (node (lf 42334217707533) (lf 3473761) (lf 108856348950536) (lf 42334217707533)) (node (lf 12148170899) (lf 963875884313002048) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 1008918477186793548) (lf 14027399313) (lf 14027399313)) (node (lf 909417) (lf 9298167925027583557696) (lf 909417) (lf 909417))) (node (node (lf 46732801122323) (lf 819734301515366416) (lf 1108015258624950292) (lf 46732801122323)) (node (lf 1548467) (lf 819740903752515600) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 9371900839435329765406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440087) (lf 1130534357749841932) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274414894044026257412) (lf 783713201077731358) (lf 1153035866970128452) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 9150395787665754980368) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 8265105207707556298792) (lf 827427) (lf 827427)) (node (lf 9445881521099734106334) (lf 936838887815544859) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 140750776918086) (lf 1409359877)) (node (lf 846771849111306380) (lf 878307492130979886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 1116987276057837612) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117020815994978472) (lf 7379562419573154644020) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 112711552835717) (lf 3342703) (lf 108856349229064) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 954873085252239432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 1144050655263965304) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 85221680726024) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 1008913528579162128) (lf 936838887815708708) (lf 1286299)) (node (lf 4362575925) (lf 7379409277394614468624) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 6715398561528040243240) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 1044920335231418382) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120685952419553314) (lf 1008893184392585246) (lf 1153051260938453072) (lf 88859811120685952419553314)) (node (lf 7822338331541218279556) (lf 8265006115321614434320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 7084369473998944649260) (lf 1990851) (lf 1990851)) (node (lf 1157564759124213952) (lf 137999849816102) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 1130534363923857512) (lf 2617319431)) (node (lf 131404458745999) (lf 1144009971319988270) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027415751) (lf 900818891990171700) (lf 14027415751) (lf 14027415751)) (node (lf 7315497005) (lf 7896071254737473241142) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 1098992666072973320) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 963886874261880899) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134471) (lf 7379472335485979164702) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028021) (lf 114359611817992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12953313437) (lf 95668451639342) (lf 1062940778772758566) (lf 12953313437)) (node (lf 1564735) (lf 8264898028930557345808) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 7084369471799921393704) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283625) (lf 138002668584980) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486322021408760414342) (lf 878301994170105896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9298113855443775946768) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 9150503889449974857772) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 1130538757541249062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 1099009161364930670) (lf 9740205138888510980100)) (node (lf 385041) (lf 954870335600754742) (lf 385041) (lf 385041)) (node (lf 1071978771065127054) (lf 1144014371380248630) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523735147) (lf 9298059838636526469184) (lf 8523735147) (lf 8523735147))) (node (node (lf 1140973581) (lf 107212853870608) (lf 1153049057351761932) (lf 1140973581)) (node (lf 35737953542185) (lf 1135030262339436640) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101239497) (lf 7527082316872943042590) (lf 15101239497) (lf 15101239497)) (node (lf 69827109511223) (lf 85221546557452) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 303139) (lf 116558702215235) (lf 140750776483896) (lf 303139)) (node (lf 12819292319) (lf 6715398548333900709904) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 9371810772940340330536) (lf 17114587295) (lf 17114587295)) (node (lf 14020088513050138345532) (lf 108862053597206) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57728185999397) (lf 783720904101576748) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 819742004069449758) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 7379517380278345973806) (lf 7449927719) (lf 7449927719)) (node (lf 3326229) (lf 138005219033144) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 936857584546742342) (lf 1597573)) (node (lf 11745452171) (lf 1135001672419401772) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1116985077034582056) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751456828358694338600) (lf 8265105211006091182126) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95117487743115) (lf 3162467) (lf 936838887815544840) (lf 95117487743115)) (node (lf 16308920467) (lf 1008911876090257472) (lf 16308920467) (lf 16308920467)) (node (lf 1008921229187940496) (lf 1008922875233304660) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 893009) (lf 9372081002112122585152) (lf 893009) (lf 893009))) (node (node (lf 10182981059645083369476) (lf 878307490117713936) (lf 891803990382395414) (lf 10182981059645083369476)) (node (lf 1564851) (lf 954848892573876240) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 9371954882630858309662) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 140754333827084) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517145063557) (lf 819741998096760862) (lf 1153051260133146692) (lf 99517145063557)) (node (lf 55531042086981) (lf 7379517363785671557136) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 9298167911833444024360) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 1044925283906158628) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 1062963871671484496) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 900827139535339566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 819750800162471982) (lf 130306960662733) (lf 130306960662733)) (node (lf 109412288176133265261412394) (lf 8265006135112823734324) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046280383705464964) (lf 3277173) (lf 134148203675656) (lf 7527046280383705464964)) (node (lf 1098981675319574692) (lf 1135017070347386952) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12544308434414017740820) (lf 6641584558137745408030) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528305913909) (lf 16844488712) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14832345229) (lf 1135014318145765392) (lf 7674728330355460833316) (lf 14832345229)) (node (lf 8389107765) (lf 8264852992934283558928) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 8264925063722461151272) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077753) (lf 1071941932995690510) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100617059377319) (lf 1134993975838007326) (lf 9076861061328427384936) (lf 100617059377319)) (node (lf 1630279) (lf 7527172381168909221904) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9150404810258172526636) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1130512369261789222) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 1130538761970434152) (lf 4764852231)) (node (lf 1071961176664260750) (lf 878307492533633076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027382927) (lf 1008905283047260212) (lf 14027382927) (lf 14027382927)) (node (lf 130307900154029) (lf 9371810780636921724982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956871) (lf 3473789) (lf 1108013059601661960) (lf 9731956871)) (node (lf 104465887019174) (lf 1117009268907638868) (lf 104465887019174) (lf 104465887019174)) (node (lf 16577650887) (lf 9150359766565317345310) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461493) (lf 138004279394312) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12953313425) (lf 100066027552803) (lf 8560226090190170095654) (lf 12953313425)) (node (lf 8523358271) (lf 6641602564839673528336) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 7896026211044618059816) (lf 8523620447) (lf 8523620447)) (node (lf 1153058410315284712) (lf 138004547862548) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 31338833174565) (lf 900827139132686376) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 9298122862643030704144) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 9371900847131911159852) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 138001863180344) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205152083120300036) (lf 3359063) (lf 1130538762775740532) (lf 9740205152083120300036)) (node (lf 4362444817) (lf 1116999922186387510) (lf 4362444817) (lf 4362444817)) (node (lf 5436448841) (lf 963875883843240000) (lf 5436448841) (lf 5436448841)) (node (lf 17114718443) (lf 8265060184905422045248) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435957263) (lf 756694357259911184) (lf 7674584203072756809742) (lf 5435957263)) (node (lf 11511056563710617616424) (lf 1144037463741677664) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1745097) (lf 7084369466302363254814) (lf 1745097) (lf 1745097)) (node (lf 69826975260727) (lf 1130493675819008012) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351843) (lf 123155772080195) (lf 140751447654456) (lf 1351843)) (node (lf 17114325151) (lf 7822203192758487072784) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818524) (lf 9150485872852442087464) (lf 193520556818524) (lf 193520556818524)) (node (lf 9445872513900345131228) (lf 129752774836246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7046766601) (lf 819749701120606252) (lf 7046766601) (lf 7046766601)) (node (lf 14027399365) (lf 954849992890810398) (lf 14027399365) (lf 14027399365)) (node (lf 16040927463) (lf 9297978763947629002798) (lf 16040927463) (lf 16040927463)) (node (lf 3293463) (lf 936856485035114564) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 1130533261996294212) (lf 548869)) (node (lf 127554691580068) (lf 918828892922937388) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663051) (lf 1144001177240715294) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7896071250339426730030) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3391835) (lf 1098955282677071880) (lf 11476770955)) (node (lf 335889) (lf 900825483422752832) (lf 335889) (lf 335889)) (node (lf 6510223433) (lf 918844285615964232) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 9298113881832055013440) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 783705503086960656) (lf 1153049057485979662) (lf 9731956877)) (node (lf 499763) (lf 1144052852273938499) (lf 499763) (lf 499763)) (node (lf 2040009) (lf 7896071241543333707806) (lf 2040009) (lf 2040009)) (node (lf 113039213249465437307715638) (lf 1130512367516958732) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 29140078370853) (lf 138551552606332) (lf 140753998102584) (lf 29140078370853)) (node (lf 1597507) (lf 9371729694952907980816) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 8265060171711282511912) (lf 17248821469) (lf 17248821469)) (node (lf 2089087) (lf 747687708499165220) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3244337) (lf 1130533262130511942) (lf 1204363)) (node (lf 7315234853) (lf 810743594935025710) (lf 7315234853) (lf 7315234853)) (node (lf 100344237589254090412032012) (lf 819749700650844204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 9372062977818008420398) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743109) (lf 3457381) (lf 91263223513096) (lf 95117487743109)) (node (lf 64324987412501) (lf 1135012667535654947) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916691) (lf 1117010365802020950) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 9371900864724097204300) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 918813493921603600) (lf 140753058463766) (lf 47832447049751)) (node (lf 1466523) (lf 1144000076923781136) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 7379472340983537303592) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 1130494775464869902) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6641602578041397330052) (lf 900827138461597726) (lf 9076843028238220197958) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 9150404794865009737744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 7084333445201925619756) (lf 1925351) (lf 1925351)) (node (lf 141304358969537) (lf 1098968479434702884) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 1130537660848177232) (lf 11074117765)) (node (lf 7449468967) (lf 1008901980485607470) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 963865988238589998) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 9298077846437966217268) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17043571204107) (lf 3309943) (lf 1107993268392067080) (lf 17043571204107)) (node (lf 1499191) (lf 1008918473160097859) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 8264898036627138740254) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676543674628493180980) (lf 137999849668616) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10551816850382935736334) (lf 92369916756008) (lf 9002947946860493013028) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 6420223621556246741008) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 7084360464600666636328) (lf 16980386013) (lf 16980386013)) (node (lf 1693419988130267192) (lf 90170355646484) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 127004935774343) (lf 878296496611885096) (lf 1153055660864077932) (lf 127004935774343)) (node (lf 12027736550504384708614) (lf 7896125277042280857616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852630117) (lf 7822284272944942678060) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 1062940781927301158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 1130534364192292972) (lf 13355835527)) (node (lf 3154485265) (lf 1135006070465912884) (lf 3154485265) (lf 3154485265)) (node (lf 16040681615) (lf 900819991501799478) (lf 16040681615) (lf 16040681615)) (node (lf 1135037413930598604) (lf 9371909859828724056118) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 3408255) (lf 7674485122781442850828) (lf 11745222795)) (node (lf 1107989974220161190) (lf 1117010368419266646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711868629) (lf 7527055295275178770462) (lf 16711868629) (lf 16711868629)) (node (lf 9150688575524852891828) (lf 134150821412872) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12953297041) (lf 105563585798208) (lf 9076861025044543668262) (lf 12953297041)) (node (lf 8523341871) (lf 7822194185559232315408) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 7379562412976084877352) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 17181925396) (lf 2089211) (lf 2089211))) (node (node (lf 31338833174537) (lf 1008898681950724136) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 9298275985030361579536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 9372062976718496792620) (lf 15369543845) (lf 15369543845)) (node (lf 3162383) (lf 127553751547960) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 1130537660042870852) (lf 286739)) (node (lf 1400875) (lf 963864884029186092) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 819747501627588648) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 9371810776238875213870) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 127550328307720) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 918841539252813888) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1144024266984898632) (lf 14027432137) (lf 14027432137)) (node (lf 7449976913) (lf 9298122889031309770816) (lf 7449976913) (lf 7449976913))) (node (node (lf 114358941237388) (lf 878300893047848976) (lf 936839987327189012) (lf 114358941237388)) (node (lf 1007679) (lf 774704907478728720) (lf 1007679) (lf 1007679)) (node (lf 761931) (lf 9371810767442782191646) (lf 761931) (lf 761931)) (node (lf 140204444672231) (lf 1062934733606715404) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 88253503491431971867082756) (lf 774708756708950046) (lf 1153030369411907652) (lf 88253503491431971867082756)) (node (lf 680003) (lf 7822230214356251344912) (lf 680003) (lf 680003)) (node (lf 2105569) (lf 9150539916047970631720) (lf 2105569) (lf 2105569)) (node (lf 141304358953199) (lf 882795697320525860) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 1107994370387132486) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 864786790262095907) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 954857689472204844) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 8264961099116549947444) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552868493) (lf 3342697) (lf 1062940778772611080) (lf 112711552868493)) (node (lf 64325255864341) (lf 1144019866924638272) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1135030261869674592) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 9372063005305799114848) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238822162438) (lf 963849490866397200) (lf 8560036937906308562980) (lf 10256777044238822162438)) (node (lf 2056347) (lf 6641539514444890226704) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 9297933724652820332584) (lf 2056395) (lf 2056395)) (node (lf 9150697582724241866934) (lf 891797947900542990) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526040113556504708) (lf 954870333990141982) (lf 9076843033735778336848) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 7527136352371890192400) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 7084360466799689891884) (lf 1990891) (lf 1990891)) (node (lf 141303956119745) (lf 140748495478820) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1062977065811017832) (lf 1105927)) (node (lf 131403384971431) (lf 1135002771931029550) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 1144009973333737518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 7379562420672666271798) (lf 7315693645) (lf 7315693645))) (node (node (lf 25840603750407) (lf 3539321) (lf 1107994367903711240) (lf 25840603750407)) (node (lf 65424633258007) (lf 1135019269370642508) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856248672326) (lf 6420241643651337650206) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664576181) (lf 138001863180296) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999903581552459918) (lf 94568469520428) (lf 9076861023945032040484) (lf 999903581552459918)) (node (lf 12684992669) (lf 7527028265980833103888) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 8264952085320225423400) (lf 14832803997) (lf 14832803997)) (node (lf 141303956300009) (lf 138001863180308) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6715398561535624495238) (lf 810740296400142376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 9371864802941729341456) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 9298023798844391161900) (lf 7852564517) (lf 7852564517)) (node (lf 3449251) (lf 1098969578946330662) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133315338245) (lf 3375437) (lf 1130538762238869612) (lf 40133315338245)) (node (lf 385065) (lf 878307492667850806) (lf 385065) (lf 385065)) (node (lf 999913480043151502) (lf 1008906382558887990) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9298226494919463764140) (lf 9372062982216054931510) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6420178585566483398790) (lf 136352529055779) (lf 8560226075896518934540) (lf 6420178585566483398790)) (node (lf 35737953558569) (lf 1144031966183538774) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711868617) (lf 9297942726354516951070) (lf 16711868617) (lf 16711868617)) (node (lf 69827109511283) (lf 17181138952) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1843393) (lf 109964250284104) (lf 140750642249784) (lf 1843393)) (node (lf 12953575583) (lf 9297933711458680799248) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 8265006128515753967656) (lf 14967038111) (lf 14967038111)) (node (lf 14020088513050675347548) (lf 16844783638) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2751766537) (lf 1144006675268616232) (lf 2751766537) (lf 2751766537)) (node (lf 12101532530700077023240) (lf 774706007795662878) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274535) (lf 9150395804158429397038) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 130852286480440) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 140750642962500) (lf 1138821)) (node (lf 11745468587) (lf 1008913530458210348) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 954855490448949288) (lf 1663115) (lf 1663115)) (node (lf 8121032745) (lf 9298077843139431333934) (lf 8121032745) (lf 8121032745))) (node (node (lf 42334217674757) (lf 3490145) (lf 114354578178056) (lf 42334217674757)) (node (lf 16308936883) (lf 963875879145463872) (lf 16308936883) (lf 16308936883)) (node (lf 15101206673) (lf 1117004868243882060) (lf 15101206673) (lf 15101206673)) (node (lf 909393) (lf 9371954901322555981888) (lf 909393) (lf 909393))) (node (node (lf 46732801122309) (lf 864770297587589136) (lf 140753326931988) (lf 46732801122309)) (node (lf 1548459) (lf 864776900026302480) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 8265105202209998159902) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 1098963530625744908) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413531813) (lf 878297595452440606) (lf 9076843027138708570180) (lf 99517413531813)) (node (lf 1728707) (lf 9297969740255699828752) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 9150548923247225389096) (lf 843843) (lf 843843)) (node (lf 9445881521099734106302) (lf 936838892849070116) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 140754334302278) (lf 2483101701)) (node (lf 1062952877763674276) (lf 900815587817930787) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510062301381) (lf 1135001674567352364) (lf 121510062301381) (lf 121510062301381)) (node (lf 1925227) (lf 7527136372163099492404) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 3457393) (lf 114354578456584) (lf 112711552966797)) (node (lf 134702322573477) (lf 963880284506996808) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 1144052854287220860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329415253) (lf 137998238859272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302683) (lf 1116971880478695440) (lf 1044925280483213348) (lf 1302683)) (node (lf 4362575917) (lf 7526983229984559317008) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 7084333443002902364200) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 1130531059349127182) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88859811084653856798556166) (lf 1008913529518686238) (lf 9076897076931306881104) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 9150449830861283524624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 7527091331768779194412) (lf 1990819) (lf 1990819)) (node (lf 1157564758855778496) (lf 882796796832153638) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 1099005862830047336) (lf 4764803079)) (node (lf 855780147877691534) (lf 1144021519413788718) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040730827) (lf 918833290499686452) (lf 16040730827) (lf 16040730827)) (node (lf 68726792233005) (lf 8265006136212335362102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387275) (lf 3391869) (lf 1107999865461932040) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 963886881576763476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650899) (lf 7527046288075924013086) (lf 16577650899) (lf 16577650899)) (node (lf 136905641205941) (lf 114357464334344) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302673) (lf 95667981148206) (lf 140748628885542) (lf 1302673)) (node (lf 4362592311) (lf 9297915697060171284496) (lf 4362592311) (lf 4362592311)) (node (lf 9298167940976408625308) (lf 7379517376979811090472) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249018101) (lf 127553751547924) (lf 17249018101) (lf 17249018101))) (node (node (lf 8486322024707295297670) (lf 864783498371137576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 9371900831738748370960) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 9298077842039919706156) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 140748629696550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 1108016360619688046) (lf 79791760605864921497911300)) (node (lf 4362444841) (lf 963877534855512118) (lf 4362444841) (lf 4362444841)) (node (lf 1071978770662473870) (lf 900825489059938368) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449960495) (lf 9371846814931498893376) (lf 7449960495) (lf 7449960495))) (node (node (lf 44531361898509) (lf 711647908310794256) (lf 9076861010750892507148) (lf 44531361898509)) (node (lf 66524816023605) (lf 1135030259721961539) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711950549) (lf 8264952079822667284510) (lf 16711950549) (lf 16711950549)) (node (lf 66528440279127) (lf 137998104690700) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 319523) (lf 116561320050772) (lf 1044949469739221048) (lf 319523)) (node (lf 17114325175) (lf 7084333429808762830864) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 7527172394363048755240) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 114359611818006) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57727112224777) (lf 878297596391964716) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399367) (lf 864778000343236638) (lf 14027399367) (lf 14027399367)) (node (lf 7986798663) (lf 7527091332868290822190) (lf 7986798663) (lf 7986798663)) (node (lf 3162391) (lf 17181925432) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1130517868967493702) (lf 1138823)) (node (lf 15772016811) (lf 1135014320024813612) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 1134999475544096808) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 9150593962542034059310) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112709673787531) (lf 3195235) (lf 1044925280483049480) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 1008913531800387648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1117009266290393172) (lf 5839167571) (lf 5839167571)) (node (lf 860241) (lf 9150593976835685220424) (lf 860241) (lf 860241))) (node (node (lf 30238650327059) (lf 900799095143424016) (lf 936856480001851414) (lf 30238650327059)) (node (lf 1564843) (lf 963856091828633616) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 6420241649148895789096) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 85221680775182) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229469349) (lf 878301993499017246) (lf 1153055658179723332) (lf 125906229469349)) (node (lf 46734412128261) (lf 7527091316375616405520) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 9371954888128416448552) (lf 1925349) (lf 1925349)) (node (lf 141304359002361) (lf 1130531060825522212) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 1130533262801600592) (lf 4630618117)) (node (lf 1062952877763625100) (lf 918841538044854318) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301325) (lf 864786796436258862) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 9150449850652492824628) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980976582794) (lf 3309941) (lf 17180327944) (lf 7527046286980976582794)) (node (lf 134153036538034) (lf 1144024269602144328) (lf 134153036538034) (lf 134153036538034)) (node (lf 12544308438262509764628) (lf 7084306415907579953182) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329300533) (lf 10402054152) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14832607389) (lf 1143993478645571600) (lf 7674737337554715590692) (lf 14832607389)) (node (lf 8389107757) (lf 9150296708473952649232) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 9150368779262130241576) (lf 8389369941) (lf 8389369941)) (node (lf 1693419988264583272) (lf 1130534357884059662) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 96218610196615) (lf 1135014319085289502) (lf 1153055660595642472) (lf 96218610196615)) (node (lf 12027736550504451858498) (lf 7896107262643771342864) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315726437) (lf 9297978762848117375020) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 936839992360697894) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 140753058881640) (lf 2617434119)) (node (lf 1071961176664227982) (lf 954870335466537012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845521) (lf 1116991674104348724) (lf 16040845521) (lf 16040845521)) (node (lf 139104127590605) (lf 7896107283534492270646) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938927759) (lf 3506557) (lf 140753058463752) (lf 96217938927759)) (node (lf 1107989974220161190) (lf 1135023662652096579) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804116164807) (lf 9297933719155262193694) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 129752774836232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15100797073) (lf 100066027659318) (lf 9002947947960004640806) (lf 15100797073)) (node (lf 4228309039) (lf 6715389541134645952528) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 8264961092519480180776) (lf 6510338079) (lf 6510338079)) (node (lf 1024123) (lf 130852286480404) (lf 1024123) (lf 1024123))) (node (node (lf 22542605918217) (lf 918826688060915747) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 9371909838938003128336) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 8265105209906579554348) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 108862053597240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006739467) (lf 3424599) (lf 140754334679156) (lf 1006739467)) (node (lf 532525) (lf 1135007169977540662) (lf 532525) (lf 532525)) (node (lf 44535388905489) (lf 1008911880117026880) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485231) (lf 9150503900445091135552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 756683906732064784) (lf 936826793187803150) (lf 1140957193)) (node (lf 11511308769138242404404) (lf 1135043453861691459) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2040021) (lf 9150404802561591132190) (lf 2040021) (lf 2040021)) (node (lf 69826975162455) (lf 747682759690207244) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1368227) (lf 123158389817440) (lf 1062977062656868408) (lf 1368227)) (node (lf 1581121) (lf 7895990169053459496976) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 9298059825442386935848) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513900345131196) (lf 130852286480406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57728185999369) (lf 878301994438541356) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 963857192145567774) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 9371765740242601426990) (lf 16577798375) (lf 16577798375)) (node (lf 3326231) (lf 1130517868833275972) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 1071964473856475204) (lf 90119)) (node (lf 127554691580068) (lf 918841537910636588) (lf 127554691580068) (lf 127554691580068)) (node (lf 7181279307) (lf 774711505353801768) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 8265006131814288850990) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3440987) (lf 140746883694600) (lf 13624254603)) (node (lf 532497) (lf 900827140743299136) (lf 532497) (lf 532497)) (node (lf 53331750363153) (lf 1008916278163537992) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718383) (lf 9371900858127027437632) (lf 17114718383) (lf 17114718383))) (node (node (lf 114908697059469) (lf 878297594512916496) (lf 9076861011850404134926) (lf 114908697059469)) (node (lf 499739) (lf 1144052856904466556) (lf 499739) (lf 499739)) (node (lf 1117015867253227720) (lf 8265006123018195828766) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140204444672243) (lf 936833944040112140) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 29140078338053) (lf 139648446742595) (lf 7674737355146901635140) (lf 29140078338053)) (node (lf 565315) (lf 6715425569931664982032) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 9150503887250951602216) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529118) (lf 1130494776941264932) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335435) (lf 3309873) (lf 1071965573368102982) (lf 1335435)) (node (lf 7315234829) (lf 878300895061114926) (lf 7315234829) (lf 7315234829)) (node (lf 100344827885064449117683724) (lf 864785696924631084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835670185) (lf 9372080992216517935150) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112709673787525) (lf 3178857) (lf 891803990382395400) (lf 112709673787525)) (node (lf 33538930286613) (lf 1135012667535679552) (lf 33538930286613) (lf 33538930286613)) (node (lf 16309215443) (lf 1135024764311535702) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 9372062994310682837068) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 918841536031588368) (lf 1108015258624950294) (lf 10256632915856606773254)) (node (lf 2056371) (lf 6198817656675055681552) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 7527046293573482151976) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363734) (lf 85221681070094) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8412526040113757855906) (lf 918821190502998046) (lf 1153049061244076102) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 9297978747454954586128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 7895990184446622285868) (lf 1990887) (lf 1990887)) (node (lf 141304358772929) (lf 1130537657895387172) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 1107999867945271376) (lf 13221601413)) (node (lf 7449468943) (lf 1008913530592428078) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898132676) (lf 1008901984512376878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 9371864822732938641460) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204103) (lf 3342711) (lf 140750642249736) (lf 17043571204103)) (node (lf 31339772698647) (lf 1008918479804039244) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 9150341752166807830558) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 10402332680) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960982613777399830) (lf 92369446264872) (lf 9076734923155465437220) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 6715371526736136437776) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 7379508369780556333096) (lf 15101304989) (lf 15101304989)) (node (lf 141303956300021) (lf 137999715434516) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 100617059360903) (lf 783718705078321192) (lf 1153056760375722092) (lf 100617059360903)) (node (lf 14430052551) (lf 8265060158517142978576) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 7896071249239915102252) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 1130533259983028262) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 1099008061853302892) (lf 13356032135)) (node (lf 385069) (lf 1144013269854871604) (lf 385069) (lf 385069)) (node (lf 14966907023) (lf 918834390011314230) (lf 14966907023) (lf 14966907023)) (node (lf 1135037413930598572) (lf 9150593966940080570422) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480967) (lf 3441023) (lf 1152999579327774732) (lf 10671480967)) (node (lf 35737953558581) (lf 1135024762163740739) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761493) (lf 7895990176750040891422) (lf 1761493) (lf 1761493)) (node (lf 9298262528114529304756) (lf 138005084798984) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15101075613) (lf 107215269888064) (lf 891820483057057848) (lf 15101075613)) (node (lf 8523341855) (lf 7895981161854204739600) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 7527136365566029725736) (lf 17114603743) (lf 17114603743)) (node (lf 2056435) (lf 90170355646486) (lf 2056435) (lf 2056435))) (node (node (lf 57728185999399) (lf 1008913530189774888) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 9372062961325334003728) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 9372080991117006307372) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 138004279394360) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 1107993270875504708) (lf 548883)) (node (lf 3154485291) (lf 963877534184423468) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 864783497901375528) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 7527172397661583638574) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3408225) (lf 91262015422472) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 954868679756505152) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206733) (lf 954875281658249292) (lf 15101206733) (lf 15101206733)) (node (lf 909421) (lf 9371909865326282195008) (lf 909421) (lf 909421))) (node (node (lf 1543675923) (lf 819734300642795536) (lf 1044949469739221012) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 783712106733486096) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 9298077834343338311710) (lf 778315) (lf 778315)) (node (lf 140204444672215) (lf 1130533258238197772) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88255274378863047984037892) (lf 878296495940796446) (lf 8560226106682844512324) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 7896017190651223769104) (lf 1614019) (lf 1614019)) (node (lf 17248821457) (lf 9298113868637915480104) (lf 17248821457) (lf 17248821457)) (node (lf 141304358887647) (lf 891802896575283236) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1130538759688732742) (lf 1089541)) (node (lf 130304812884133) (lf 864786796906020910) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 963864888726962220) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 9150404814656219037748) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95118293049477) (lf 3359083) (lf 140748628738056) (lf 95118293049477)) (node (lf 64325524299797) (lf 1144021520621748288) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 1144037461124431968) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 9372081019704308629600) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777044239291965446) (lf 963877532305375248) (lf 8707610890496253411364) (lf 10256777044239291965446)) (node (lf 9224227824150015983770) (lf 6715326490739862650896) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 9371720700947792756776) (lf 1663131) (lf 1663131)) (node (lf 9372063017957162926262) (lf 1130512367651176462) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1368103) (lf 963857187447791646) (lf 1153049061915164752) (lf 1368103)) (node (lf 125907840311429) (lf 7822284257551779889168) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 7379508371979579588652) (lf 1925315) (lf 1925315)) (node (lf 1157564759124410592) (lf 140754334023716) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1130533264412213352) (lf 1006706695)) (node (lf 131404458746023) (lf 1135014320159031342) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 819754098697355316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 7527136373262611120182) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 140750776483848) (lf 81604190059559036492267526)) (node (lf 65425170161703) (lf 1144026463994478659) (lf 65425170161703) (lf 65425170161703)) (node (lf 12617996332616565440534) (lf 6715389548831227346974) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028069) (lf 108862053597192) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302685) (lf 107213927710764) (lf 936839987327336486) (lf 1302685)) (node (lf 16980091053) (lf 7822176171160722800656) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 9297969753449839362088) (lf 16980353229) (lf 16980353229)) (node (lf 17249018103) (lf 108862053597204) (lf 17249018103) (lf 17249018103))) (node (node (lf 8486322024707362447522) (lf 878300894658461736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503777927) (lf 8265096187314162008080) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 9371810775139363586092) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 1130537658029604902) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 140753327317100) (lf 40134926016521)) (node (lf 4362461201) (lf 900827140072210486) (lf 4362461201) (lf 4362461201)) (node (lf 1071971074081079438) (lf 1116992773615976502) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1135037413527748780) (lf 8265042170506912530496) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1187857) (lf 89620667826192) (lf 9076734909961325903884) (lf 1187857)) (node (lf 66524816023607) (lf 1117015860944044099) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761481) (lf 9371729702649489375262) (lf 1761481) (lf 1761481)) (node (lf 66528440377431) (lf 17181925384) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 15101075601) (lf 112160655638595) (lf 936857579513495608) (lf 15101075601)) (node (lf 17114341567) (lf 9371720687753653223440) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 9150449844055423057960) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347516) (lf 107762541953046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7046766629) (lf 1144006672785104936) (lf 7046766629) (lf 7046766629)) (node (lf 114912455614661) (lf 783713207050420254) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 9297969756748374245422) (lf 7986864231) (lf 7986864231)) (node (lf 3277077) (lf 138004682096696) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 140750642700356) (lf 1204357)) (node (lf 11611234443) (lf 1116987276527599660) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 963862689703706664) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 9371864819434403758126) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 127550328324104) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 963877535526600768) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 1135019266753396812) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315726417) (lf 9298276011418640646208) (lf 7315726417) (lf 7315726417))) (node (node (lf 1243022085866012676) (lf 864780748316999696) (lf 140753863868436) (lf 1243022085866012676)) (node (lf 1548443) (lf 900805697045331984) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 9371909846634584522782) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 1130537656284774412) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 95119098552453) (lf 810734798842003486) (lf 1153049061109858372) (lf 95119098552453)) (node (lf 1613893) (lf 9371756716550672252944) (lf 1613893) (lf 1613893)) (node (lf 843811) (lf 9371909852132142661672) (lf 843811) (lf 843811)) (node (lf 9445881521099733975230) (lf 936838890701586468) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 1044949473161969744) (lf 4630585349)) (node (lf 1062944631225090188) (lf 900815593925050414) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 1144008873822109740) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 7822284277342989189172) (lf 7449976939) (lf 7449976939))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 127550328602632) (lf 6346382602072256233604)) (node (lf 134702859460773) (lf 1008916274136809539) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544200348022960848916) (lf 6346436652957855711262) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727597867093) (lf 10402037768) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269907) (lf 1116999919636250640) (lf 1062939679261130788) (lf 1269907)) (node (lf 8389140541) (lf 7822131135164449013776) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 7379481348182792060968) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393785) (lf 1062934733740933134) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811120682653817520134) (lf 1116979577060089886) (lf 1153055658985029712) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 9298023783451228373008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 7822239236948668891180) (lf 1597603) (lf 1597603)) (node (lf 1157563659344150720) (lf 1130511269750145062) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1130537662458789992) (lf 1543626759)) (node (lf 1071961176664260774) (lf 819754092724666420) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027415695) (lf 954862087518715956) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639757) (lf 9150449851752004452406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956875) (lf 3416479) (lf 140751447654408) (lf 9731956875)) (node (lf 135801968418983) (lf 1008922871206674499) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038151) (lf 7822194193255813709854) (lf 14967038151) (lf 14967038151)) (node (lf 136905641074869) (lf 138002668584968) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1581215) (lf 107214061928494) (lf 7674728331454972461094) (lf 1581215)) (node (lf 4362592303) (lf 9371702673355143708688) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 7527091329569755938856) (lf 1826911) (lf 1826911)) (node (lf 16712114409) (lf 138004279394324) (lf 16712114409) (lf 16712114409))) (node (node (lf 1384489) (lf 878307491728326696) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 8265105194513416765456) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 9150539918246993887276) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 140754334040102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152082650513412) (lf 3424597) (lf 1130538762373087342) (lf 9740205152082650513412)) (node (lf 3020234769) (lf 1008906378532118582) (lf 3020234769) (lf 3020234769)) (node (lf 1712209) (lf 918839887569453120) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 7822338327135587500096) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973577) (lf 711647910458277904) (lf 1153051256375050252) (lf 1140973577)) (node (lf 66524279119913) (lf 1135030264486920288) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843413) (lf 9150395795362336374814) (lf 1843413) (lf 1843413)) (node (lf 66528440148023) (lf 85221546573836) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 352291) (lf 117658213859395) (lf 1062963868517138488) (lf 352291)) (node (lf 12819226783) (lf 7379481334988652527632) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 7822320299542938452008) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224653533) (lf 127553751547926) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3825541129) (lf 810742501865848876) (lf 3825541129) (lf 3825541129)) (node (lf 128107132035271) (lf 900806797362266142) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 7896026214343152943150) (lf 7986798631) (lf 7986798631)) (node (lf 3211543) (lf 891820488761327684) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1044943975603830854) (lf 1204359)) (node (lf 1417261) (lf 1144008874291871788) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 1144006674798854184) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 9298167915131978907694) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95118293049483) (lf 3228003) (lf 1062939679260966920) (lf 95118293049483)) (node (lf 1482805) (lf 1116998271643877440) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 1135023664799907924) (lf 5704933395) (lf 5704933395)) (node (lf 1657385143260479568) (lf 9372062992111659581512) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 47830836371475) (lf 900799095143686160) (lf 1044942872669356054) (lf 47830836371475)) (node (lf 1564827) (lf 1008892088102420496) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 6641602578033813061672) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 85221680791566) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99517413499013) (lf 864780749256523806) (lf 8560226107782356140102) (lf 99517413499013)) (node (lf 55530505150469) (lf 7822239221555506102288) (lf 55530505150469) (lf 55530505150469)) (node (lf 1990885) (lf 9372062974519473537064) (lf 1990885) (lf 1990885)) (node (lf 141304359002337) (lf 1062939682415673380) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 1071971070926241872) (lf 2483200005)) (node (lf 1433647) (lf 954870335063883822) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 900815593455288366) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 9298023803242437673012) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 3162487) (lf 891820483057057800) (lf 7527046286980775231620)) (node (lf 134152566751396) (lf 954875276826345539) (lf 134152566751396) (lf 134152566751396)) (node (lf 16443416787) (lf 7379454321087469649950) (lf 16443416787) (lf 16443416787)) (node (lf 68727329169461) (lf 16844505096) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990895282651873420) (lf 1144021517400522768) (lf 8560226089090658467876) (lf 990895282651873420)) (node (lf 12953559221) (lf 9297870661063897497616) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 9297942731852075089960) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466164280) (lf 1098963530759962638) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127005338443943) (lf 1144001175226966046) (lf 1153056760107286632) (lf 127005338443943)) (node (lf 12027664485213765386246) (lf 8265042144118633463824) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852597349) (lf 9371765739143089799212) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 1130517866820010022) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 140753058619496) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 1008905279020490804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 1135006072613863476) (lf 16040730767) (lf 16040730767)) (node (lf 139104127590573) (lf 9150485880549023481910) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671497359) (lf 3539325) (lf 1108015258624950280) (lf 10671497359)) (node (lf 135252682399922) (lf 1144030862041055299) (lf 135252682399922) (lf 135252682399922)) (node (lf 1108007568553951430) (lf 6715398556030482104350) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513108) (lf 138004547862536) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286289) (lf 107214598799414) (lf 9076734924254977064998) (lf 1286289)) (node (lf 4228309023) (lf 7084324422609508073488) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 9150404808059149271080) (lf 8523604055) (lf 8523604055)) (node (lf 1040507) (lf 138004682096660) (lf 1040507) (lf 1040507))) (node (node (lf 3825541159) (lf 918841537642201128) (lf 3825541159) (lf 3825541159)) (node (lf 57729259986953) (lf 9150593946049359642640) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 9150593961442522431532) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 138001997414456) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2885804043) (lf 3490135) (lf 140754334695542) (lf 2885804043)) (node (lf 368657) (lf 1135014320695902262) (lf 368657) (lf 368657)) (node (lf 6510223437) (lf 1116998271174115392) (lf 6510223437) (lf 6510223437)) (node (lf 16040943791) (lf 9298077853035035983936) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 774708755769425936) (lf 8560226076996030562318) (lf 44531361882121)) (node (lf 11511308765289750364200) (lf 1135043458626453624) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16711950537) (lf 7379562407478526738462) (lf 16711950537) (lf 16711950537)) (node (lf 69826975031351) (lf 85221546852364) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1400995) (lf 136349911810115) (lf 140753058463800) (lf 1400995)) (node (lf 1441187619047702584) (lf 8264925050528321617936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818512) (lf 9371846801737359360040) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445872513900345000124) (lf 138004682096662) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128104447402149) (lf 864785697394393132) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012101) (lf 1008893188419354654) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 7379562416274619760686) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 1044942876092203076) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p42574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222c40e53238c061e3496793218b5a1a2298fc03707454c762de861aa637186c98cc8bb2526229a98bc24503694c5633393138b5a1b7a724c7df1082218c45d48bf855a046a419c78d22911c061c483be89631ca433e85b885fb44648a382cb098e426c028817d07223e647ca8569106600bc023910b21d6043c26984f109ce13ac09687f90ffa1fec458884111161f6c463883905fa17841d8840d0a62153c33792fd05720c4416f921303ae03f403842fda2163e5c8a282bf0d461cdc1568e491c961c0c38082fd096217bc2ad835b24d520ce2b49119228e0b2c263909b07223e647ca84d309e2139c27583b3076e10342f085d70a62451489f854f0d461cdc2f481fd0e0622fc467883306020df43db9148a6231a942f085b8a60f4c14983812ca3b70e3c8ed530f806e01da986c2d125f54c2e1e983f10c36170489d5309806a00c48755307a5ea217a982c5f509960f0a981d2eb00aa22ac980c07705c7222c3ee42e185c20c6c17152ff8baa1d5c317528982e64a2297ec6df052a19ba97dc17525f5206640c87e991861fa297dc5ed00ba06da97cc175021e0b1c0db92f7825a206c97ac8b10ff10b0e0cd82bf85860c4c15f521380ce484a910c37924414bce1fe85d70c514bc638887f08dd305ec02281a48dc71034236466f8dd2167c371466b8cde167433552ef8d721aec74252ed88e611ac04580eca5d717ac30d52e98bca06b2973c63d0d114b9604180b6a5c71a9437052e186e60ddc0ea52df86e20b6a96ec5b5005945e62cd859d0d1145de8ba91790d1645da96dc8cf10b222ea114c5eb0bda45620c7c173007608a40c752d98d4a4b3a397c08301d91cae39585a70e5d4b5e0be860b03a94b561b59224907f23ac187884b107d4b4e16a92d191ce20c64658830a59f180c3c68728a59b08d411e821701714b2e04180b8a59304e409980b8a58f128c35852c582fe085c01652c38f1a1a22960c8bb254e01e2954c05525514afe16481b6a57b00842dc52bb8bf222ee1c483c08d8b17340c986c5101e22c445d52b985220cba95bc317065208ca95ac17d0c0e16e2959c1b7256321243ea4b8da5622e5435b8b8ca5631ae435d8bd2a55f01d4405c80b255b23443eb482591862092955c849114d4aa61c483c100ea4a9e42c88cf0fa94a961f383db1da14a8e10a8254a5433fc41548f6091b312d446c8877919621da94fc68701da11b294ec5b90ece1aac298529b87fe18a246ac5fb0c551f2e46a87cb2533223c2bd48c991b21d043e6c7cd11914a5e29c876ca52b0e1c1d143bd87120ef2949c8cf10b14a4628e852f08914a3e1648d54a51b05cc0c7476d8eba1db23b7c75d06761dba353c7670d4d4a2e1c385c107c20e8a353c6a70a614a2615485c3007e0642943c2ff102a233c4194089842a022407652858dba1dfa941c56d029903062b9837b0f3102f605e801501814a062a483a9089149fe3b2856b0e461e5a8f1c30d0606478a93ec6d90d9616e293dc75f0de21e1a286c33d0caa1dca215c895112e211a213c4270a1a10aa93cc5350aed49de3b1854b0da21e0a93ac36f0f3149ce2689271a41a200a3c0c54f0f0149be20987690ade19ec3cc831d0c891efe3b1877f0f021a942ed85b88f7b00443df87bca4db1d9438387970a3e1ac2935c57d0f1649a6470888ca4cf0de43cd52658bae0ec2931c5d903fe18b2930c5c3031d1fc61ba87948f8b1f143f8525f89b60f4292ec57502e1092e044824b01d9496e14c832ea4b31524226525787220fdc2ff83d0a4ab0a4416e5253a41e20d2928cc95012630ca3cdc7650f3520de4588836a4970e3c925524f871e05ec024802ca49b1284298524b877212341db52498bba11041d852478a9214c2922c8d10fd9490e19f8170917b1f1445e52419e7a3cec298523f8bca01241da523d91162152907c8d11015204e352872c8f931f24409408d827202323ffd20f0ffd48ee302860d04ad48e62a1840d091e112291bc197005948c622d9230a45748ac3ff52358ce2096a3e9c7ff0fa648ce446857ca463116412d522f8eca0754303860b0f3548b60be81d4a457238c4465229829e30f2913c0eb244b085412d5223a42215f2910c7650ade1a1c3cc521f82fa18340ea47a38f461e943ce8e92a43b21443f1c8c30fc51fbe3f7811aa43722c43f752198d4a1b7a90bc7630f014856468884ea42718340e9487b91c621ea908d1d9111d483e47188d290ff225c43f520d8f9a21f2902d2051a1a0584602520582ae4812905c85511162042904c54f089d481e1a091f0a40b053c64147958eca1e52901c84f11a222a2900c35b06ca37fa8ffc6b906761dc28fec21504ad47ee2fe8628916b08543308199046918ce2cd87288c6318c42cd86328f9f1f3c45a51f991c2234a8fbc2e523eb0c8c12f51f382fe060419751f1842a08e28f7c763069e198c3c151eda3ba0dfa8f5c195068e08ca416c8d7105947a61c983950a61479e24e84b8a3cb127426851e38ca21dca8f0c29123bf08541a3832e96c309f41438b60a3bb476442251db8bc20eda44dc8091093233c40a47d18fa221223ddc7bb113616628ecc8d711a9475e42191d591c61ffa8e9c8e9100b225c40248e191c623828e8c3470469473e47088e310851606098855d06b2051a2bfc5810a1215fa8e6c645065214c28e5c41308d5) (q (ReplayFast.packedGroup 6 0x1804885810f0fde451c26582cb260d1fbe885913326b24d1c429914511620ab425987eea6b3442c9a391450b9612cc1d253478baa1a9437286df0e5a0a441a582b8877f446484d9133227a0efc9ac9133009a4cfc9a39371a25607949b7c07725624b3a9acc04d22324dbc895860107124cfc97f8073228a1f5c3ef88d11082213c4319305228e1d4431785bb0bae44ec9ac83a4a6df07942fc933ca68f018c9a343bf83ae446484d9133009a4cfc03b87dd11162074967912b00c643ec07b83bea59f0b1c9a543bf809a44641c481d721364cfc03b87df1082218c98291470ea21f74445881d0fae23443f691332216043c967811b095a0efc0eb804d098e141c0ac816b166604945cd934b038244aa967c7510bfa0ab496741d583aa426a9b5c17d24254d7e40c80d2a6b71b04351870326be207a9a6c71705c14b3e8a285d50c513e661c783b69f2b22ec2c9c0d30fd22172221c84f11a201849674301919e1fd20ead13f06024d6c89981f7267e07542c98591088644ac02980770fba222c40e9337036d110e9a6936f03aa05f49a38f991f2a020c233846308864daa9a6c1d526de4cfc2ff83910b760fe492f83d10c5e451c88c84c703ae014416580770faa233c3fa934c90730e3c0238838a6df0a1489e81d500aa164499f932aa6db103423846c182ea1b020ead1490eb207529adc0fd21d54d3e087812c83ab0a140ea80512231075699f807703aa4d3c89e44438722175c02383f3076a0edc221802d094a14c29a3c0f721f516ae2d485ab00594d161c482d1260a4d2c992d32510c107560ea914700aa4cd442c88cf0faa4cfc9a1c05500ed4cd62fa88ba83ab07549a148b98722174c02383f3107311141da41d5a67e4cd489980f721f622e402a807702fa01541c485fd0fbe2104431883903aa09448a185f1078120e63ee888b10721f5c468884f07120b149ad934489b3175c26c48b991724d0e92f913ca68315a42985337858e446245cc8b9266b44ac029933726674cfc03b5331a5764ca69948858a65f12cc8a248b9a28222e489e80f721f611a4998525f872217f41fc925e917305f48a085fd1172074407b933321f54b062f888ba917303bc07b80fd21f643ac99f91410bfa05f499a8055058a06ec88c872f028201dc3ea88cf0fea4d040934301a27e0c049a388b8a567180431548b98b2616449979147117244ac899805305924aca924c815119e1f5403c48b98c0222e48a092c12686492489e536ba29244ec3a985cb228949261c88f991f2a0fe43ab83d1228a15a426984e50b9644ec9329249085e14c2997d32f25814da602a88baa6cb1c1c2dc48b9a582171445c52c18b764d9496053678d520cba16cc56f0f350b5e16b82d9065d4d962ff83f90c514d8e2c892a8a58344f402a859125814d0e2c8934286034d1c180536187e618b29afc841118d2316468889d0b311c162fa8389260a132c43087051116231245ec5d303ae18aa0e9c17d03a5215645e8854a6a71f5c03953498eb245229a3c1f722654b3e42d92baa57f015499b8072860344fc9a98300917345143a99148904f05d402986c18bee4afa03dc63d0cd101e603c800100f513661f9862887470e1c01b83a486030c048959133227a17e402a933d22310c0689f8301227a4cfc3a89346860344cc89f860102fa0c049a4913d00aa0e242e9933f00ea1f5c3ef87dd11a22104445884f1172218c413935f058a075494d913b074a0e8c2568419268e08fc1628f991f2a13648a286c1259e45229aec21f0cd11b062d686a10cd2199410f876b05120b9c36044d98d4a4d7439686df072a0e4c26c87790a614d7e89e8055267e01d43ee888b10721f5c468884f26920e249a29346a6bb1a949ab872d0e5212c426c83790f314d1699f85d305fe0a7c9a29145055a442a9a2c6a526894d2689e913300aa4cfc03a87df1082218c9a48055267e01d43eb88d1109e4d6e300933f0e660e242e9929b22760e941d184ad08324d6c8a38737228a45243ba9313a62619929adc601267e0e242e98733253644ec1d284ad22924d5c8a293598966442a9abc6a50eea1b7a180d13f26a60c029aac21d065d4ab6956884ea6a744640288079269f1f5446787f5269d4d460ba85f705a206da9a7c5ff07220fe41e884db228e44649a782cb22654d3e2ff839107f20f4488c8051098e4d360969341821e442a180d141227a44fc02a933f00ea1f74445881d26820b149a5912b0c020c0439987df1082218c1c49119260a451c9a185f1228645243c6934f037618ac2cf934ca69f0e2434485ad269b0efc2638726a68b1b9425684c326894d2e0ba85f9036d4d06180873300aa4cfc03a87df1082218c1c49119260a4d048a35349a57644aa419c83322850c0699f8301268f451c2fa92a8a68b0e9489d430180aa4cfc03a87dd111620e43ef884110c61d449a082c522660c041be93430be2450c8a4858d0f1a1ed29a1d33f25514d061c49149268217c48a1878d0e56131c1df534187120f0c263872b0f1a4cc299fc03322154cf60ba82c725674acc03c533b848606d2967c3890e5a4b3c26391430be20f0a99cc05500f24cde3ef884110c64aea99ac1d526670944998c68f22854cbe3a69148a5f70b1c39d82ad250e4bea996c0130046178426183b6a657392403b5329919e4c9e3ea8076a64b) (ReplayFast.packedGroup 6 0x1d743b843c587120f123b9c75d0ee51e2e3af878a8fbb1d1c3ee48079096201a439c8971129210644b88728f8f21043e347df90821f7a410c88b10411f0e44587c290c3222c43047fb91161fea2e8c8b70ba121c645b887090cf22dc433482391ae208a187c8d7061d21be46b886e8c77238c31d482991c620a2417c8e3105d102e461840a851f234414747c191a21f023f0c8d10fc11ee646787b88c7722bc31d45d1914a17422ccc8a30b3121ae450859890d3227c2cc45139112144a41ec8870a2520a6441851290472214289440b90d2102a410c86b08150c3e41e830e851f20a414742139046084a3e0c821042500463e080108f731ee400847c38f8600423e3c7c7002149d63ba85db262949ae02d92c0a4cb01849a5526382fa4b8291fc17b25d1487e3b392c6831f17240c7521380c24aea8f7c13525051e063b1878083e707cc94451e18eca49d28a4c38f24c9451e30092628497018c1254111826e0442358c7670d611e4e3b287928f2f1d943cb47998eca1e620e8c17d03a1073e0be81ce827f04cc09f41ad82f606b20d5c17b0355069e0bd81a6835305ec0d441cd82fa07321d9c38f07650ee61c783b88c8b1da4322477f8ec61dfa3bec7630ef91dee3b1877a87a30e441e8429d83020a72255c395095506960bd81a4829b04d40a647838ec61e0a1dac38f07690ec61c783b0906715bc419514586ea49fa060c7650181450e033921ea2830e3c91f513f8a9e47ba89ec439076944ee191831d05b908f63da86d10f6508de11b8315047944ce28c8470a25701f406948398bba20e288cc37123c1207e420881ea217103422647f58c061fd287dc56b24cd426e301863d0b713e5e0f387390d824aac30d4f938a4e137a465c5711183103423548b3896a22b6447887591ae21d243ec14102e1216625983a5870e0e920dbc175036d213e1a5832e8feb1e3439347e581e201d23eec5db26ad12be2f588ba8007000c03a43f1806601da1e0c0e500590bf60ba931683ab0bf427882fd0782426c8858505006644cc1c881d503f6446402883f107ca44ec25783d10c0a22ca1f8c39103aa07ec03b87dd1116207434983f1228618141e843f183aa019c032912b240643ea17ed09b03aa0fc41f2913b07a60f0442c81fb22661f9426d914722321ce41658d5f05fa0b823f2d09b03aa0fc41f2913b07a60f0442c81fb221644cc1c881d5223212bc1e886090c1a451c17087390596357a257c1d500ce4cb489592fb22890fc684d88590782442c89981d503f6452488c803303aa07ec02880770fae1f7c4688841109e22b41f891470e7223046bd43f1806607540fd805100ee1f5446787f50fca1f5c468884f021e0eec7cb8f930dd6182489e9141225643ec0be9213227e019c0e880f7058a0fc411f812d024e44ec2b083870b820e94069849d095e0204266851310fa232c44348c183aa07ec1f888c1227610641c385c1263d44f60ea85ed0fba222c40e91412279480e2f6933a810f021c298514989de136c6bd8739228d45060ea8469116544f699d90fa87830f0489e48158bd64c621e0d09b00aa07541ef85eb071220541e0513f83aa35ec39d8739228a451c8a486a50c161c9c3c688b2a1d7480c97548c183aa17a498587350d321a4c8a491452282450c2ed863d0eea1992459c693228521660ea8611041520ce3439266902b07541ef81fb10b2233c3ea93328fe7205446786798faa01c2233c4670a610efe07b8070876f017497c41d5a27e4d241df912b2266426c02983b7227e075403288c10baa451433c91470a42442a33cd13f0ba645042cf913322320efc89582c721f6079402983b70bfe136c3938785106605d42f982490c6e06dc3f9867883ab0efc8959133213644fc1db85ff072207541e983d1098e4cdc4599145118e497c8a348c783ca014c2fb873726b522ce1db81d507a644fc2ff83bf0baa080431747ed8ab649aa1dfc8b3213644fc1db806722320144899925f228e0b2c2ff81d507a60e441e8933f098e07dc46085bb0bae17542e9913b228a45041c386a30e6e00348a1846921f603dc03887d711a21fb41df910a801b17bc00648c1a27e0edc0ea83d3117f17fc3144521855a1cdc4584473881a14c21dbc8b3076d11be237852108e522ce9a4913e8d87172c25986c29163079416492870d812276069883b919e1f923fec2d109964bdc9a543b7876e44f23f9c81f108222ca1dfc5d5228a175c89d932f00820efa1dbc7f3076e426a3fcc56f23d10ede895913300c207541e9913f07b2080489d85d70c5e17f48a383b722311fce84d913f0c024dc40ea470391c620ec187400d8c6e1c0c46088c711a2210444e87fd0b32003409643b78596132c2fa81d507a644fc1ec933f03ee44ec1c785d70fe60edc023910b21d6043c07e812d00e21fe445887da8fe70b2c26188bf228a1fcc35187371082231c381537187b244ec94dc5d7253522fe25684c3221645141dfc10f117d07560ea83bf00ce019487d909b009a44ac89981e522320b1c9b844d98bfe13629b8c17501ee090c03c92b103610efe0ea83bf227d4cee0ba81e126754d663528726a65f175c2ea932f22754d1e2e9807aa60f164445d48538fbe210443187008fdf032495443bfa13644f488c83bf2266013499f83ff0a0a13bc27d913b26e24cfc8998389009a))) (q (ReplayFast.packedGroup 6 0x46ec88391c10c0e460415b81ff229a216412791bb056e07fc8a69181238f0aa488942b7a382175415b50f583fe06aa836c7570c51216686f81f7006a03dc02780710fae483c9dd91c30faa4a4c0c885910b9e466442c93c9238d216686f804f07e60f4c9e842b7a7662352127d10727024f5c86f81fb01ee01e43eb92152382181c836906b049e444c01982b7229a011442c81ab03524fa403390f50bd646a29f4c1d12232074a87ad3d721be019c95491a8856f437c9eb81fb01ee01e43eb920f03e64602127d0df01ee43d403e911321be07ec9eb80790fae483c87a93dd229a00c490a91c10c0e21649f482b706220c74127823903a2004c0d442b7a7ae437c87a803110b2470430382b7233201240d48347273208e40e7832305bd0ade9eb91c10c0e41b483585c1074a12cc8e182b7056a0cbc16f824d039d4fa690a90df006221643f081a7012f087c04b48598b7617942f1885923314f5e86f83df27ae46a29efc2e300e14e069ef938123514f9e02383b2a7cb03dc95453e381ee4f129efd0df07be17ac883804f01ee39249ef53e18e7600cc46853df83ae01e486f53d7a3824f5c86f53dd8b864e8a9edc03125514ec686f83d307b24ec431653d988b246a29ebc3e708b246c22cec5ad0b3a1b923f2c031009e1f929eac0fd00f14f4e0248f98a7a322ec8d453c388a64e4e26b84d30a61046e08d8190a71b106494a538b87de4f328e0d38d21be4e2c08191b101fa43d49e59199006e4f0c22d91a9272647042f88055274e4caa9e7d2db10114f2e2eb83fd27994e2e9e193a72382437c836906b271646a402a93cb27260f6487a91990062444c9e887d70faa483c42482fd22ca018c9e7914d044606341549180a7a3437c87a803100e14f2e8e0938b23524e9c9e5937f22c94f2e9e5919923824e2c8d485f121be4f0c9d3906d20d6018c9e7914d006a4aa29e7c04908cd4f3602388aea79747049c591a90be2437c9d393c5806e4aa29c5d3c32382116c9e2446783fe4e2a231c46308cd0bf62f982fca787441c8c090df27864f1e0199112a7874f0c87a90df01ee470402793a727821f5c3ea920f10924a4c9e591650c024f348d493c7228e471c8a693c92776470a9e6d39324d54f2e2f988a0a7770aac9dd53c98baa1d4c31453c7a3820fdc9e2c69523614f0e86f80f72382091c02793a7006201f444e93c180e2437a9dfc419277b173c94a53af8be600c407893aea77717340c853b98be24ede1ec88baa583173c96053b58be200c407f92a8881f103c322525385220b7a90dd25305fd046e90d811aa727437c9c983d9008e46629d9c753238d4ec62eb9198a75f09249d6c075256206d244ec89d0fa9216642c91c2a7570fcc1da53a98c1a0742953d2a711754e4e86f83d307ba0f649c953a5809e4e929d3d18103ee437a9d2d26b254f4a9c0395333a66645929d1c03b04464a329d0c041055206429cfc05d058e06da9cec5e303554e6e148837105bd4e661a391f0a72f02b422553958bb206a29a0c4a126814e0634e8693270246c29c9d1b12332175c45753918bf618a29c6d38d23754e3e2e7928d24160e929c6c69323814e2e30085d92713074c0e881ab223206a29c3c5e503554e1618e8238a70717940d4538188b2470290dd21b101d11462f681e90369112e225851908a14dfe2fc8061048a478a875c5c121d649ea97cd2f9081a145423551cd84a24732093c10f024d4df636385b8a6f722342bd537986d20e0a9bbc57b1046223a2c9c05b24d6091c2c9537585220ae29b9c60b03a14dc614c921ea6bf08742dc535b8d3a07529abd26326914d2e292852f08d94c6e2f585c126354d262b8814c9117077c445521d8b8e01f401e82270132487494a53458bf6174c31552758ea649d299fc40d088d4cf61ba832ea67715143bd53378d4a1d1c3fa5333a526484a997c543088d4c9631e889ea63f16fc39d861aa4f700f493d53178b960e9298ac7e701a54c4612181b480230044069481984862062985d35f03614c1e5cd812517794c162fe874926b14c0e0be802ca25b44b489a81e322514bee2c8929480231fa400852f9881a112297bc5dd22154ba62fd862ca5c315cc0a652cf88220232963cf8f1f2214c28fbc37123ed4b0620e9294a5774c1c94a528b8ba618b2944c75709894a1e02c82430bda06d2942c60507a14a0e909932524c949fe3ac862885430a84187527b883a4a2a930c05b23fd478e8f19212a45f188c3a887570d6216e2901c51f0a4e11b28ffd2130bf2090c8f1481981a620640da51e390c6207c0da512d83f2077c89651cd8c0e074246bc51511ad44f630683d09f2f17fc1e848e381961ef246bc51908d912c630184b091a30f7c98148cf83ca4cf2362c1730d89231e2f68f969163014c45847fd80c21ff2382c05f0e09230e0be922e916f1da48e648af871e44f2452c04f2405228e16488c68a43014c29048a180a64cea44fc38f2621225e0309344912b0e24982488b80c24b3a444c17324c114363ae850c910f14e48f148858ec64a12441c55f24f505160988144829304c40a4419382e6064a0c6c173031906460b9819087430e1c1d043a7870e0e9a0a5c1310295051e0988146837305d40dc41b182ea06c21e1c389078506d60ba81b4836705d40d947898ebe1e223c3c75f0f0d212e3ae91fe8ee3) (q (ReplayFast.packedGroup 6 0x117ca56c69b1e0d52ae9588074a95306a40bd85a10059529e1ac837e940b04dc09c8a05140e00b2a52d4a5083e106c78054a59e0e10847fd54a3a94607640f68ec2a9473e140f08ec0a93f0c5c1948239026e04e4a4f802d1e1a05ec7cf82230266252aa4fc317065208e4a4d8fc51e1a14bc28e838f0722113c8019023007a17e4030949f1f3e088c2e781d9140e4a3420e880920762124988845f1e6d527e7e28391204617e41c79003007a16840d481d71dba03f41ec92a8a93704dc09c817d005a0e3c1c885a129363c348019023007a527c7cf81a903ae07fc76e904d01fa0f94a50c5eb2551527ea4e81ed1db952761c790030b9e00f41c890231dba0f64a4f549b8a3a14bc1c7844f293a089450394a129361474297838f089e089450394a11e02010c1c88f030b92168430383170c9e3c6450e878327ae4f240eb83d3251a3ac440880552601528611285c90b420e441c78607062e147401d84211fee1a647ff864f202a28743c193d72792075c1e98ecb293f01549ec549d8b420e3ca4e8227140e10847c681a903fe1a647ff549d9df206a40ff949b8d323c224f9c137027227d44f9802ca933089477c549780ee0efc02a8ef108b63c0a442c54b06962212a4ac1bb0411190e3b486430a61524e0bf817d04a9524610d825aa91f0e3c1c98446a91b1b3436d85b8a917156c8e092690af552262d3859b0dc947061b091c0a90f17847cc9485816204faa41c149290348ac2bd547f91c247541b3944f029219c40618474a8fb15a47c98474a8f7156c2ae8d0ca8f30db41bd87b4a8ef1034227518fa31e43441ec919ea8eb0f8c1f090dca8e7464c86383e7232d51c60e082e0a8df0d443bf543f8aa650faa36c1bd040151ae2b483cd08e951a6343825884bb1c3c2b5879684b3097418e8258a8cf1c3c419450d8a6e488c286546583760b8272fc72305bd390e72f8e4305de38aa72fc2f505ce397aa31d13b04ad4e9e3c493a727ff0bd49ff45138fa2144aa30c6110e79517e1bc8798a8bb182c0e7545b8a72212aa2cc4a90221515e1a29216a8ab018c0e65453a6d611baa28c677289f0d9c2b1878aa89b1aec30a8744882b1054046544b867a322a9d9c5db276619a2990c5a72641512629f8772907f1d7c379828d107e1e22a23c6ab095548d60619234a88b177c0d354438e221e5aa20c5e30bbe1e0a8e0c55b238150fe1a89216a87b14fc286543b8da61dfaa1cc41501ae0232a1bc1c725bd50d63e1886aa80f157ca03543386b61e22a18c33b0d7e1dc2a06c545069e159c3cf8375242e1e5c3cc86592819508e0529422a85b08540708687285950be10a942d86f2096aa15c2912853065415c54278c0218a2a12c6770f15508e04d802ca843174c11a541f832a0802a0ec2910579506e2ee8f98a8331bac17054178ac6471aa0ac5450efd21064208422a82706bc16948039062200aa08c1cf22861a04237540f8c0e073a39fc6f30f124e9c39f540d8c061efaa05c8e10f1550262528110919b1f4446654078de21e22a02c2330bbe06aaa01c775046950060ca82baa5a34b4416953ff8d761d029fec84b18a54fee1e585b8a7f31acc15e53f780c600b28d8c59f23614fd64398576a7e702b411c53f186ce1e248e98148a7df180c39353ed8d4e1b929f5c32304694f1e29e86b70ee14ec63a093a78f9a239a43bc87709694d861b5825a897f12fc298521b8dfe1e228e3c36123831bcc3c4487f90fe23a2420c84111b946ee2f181a691b7236c4388428a36316b4332511b8dd60b7a853c1bb04a9424e2ec81a6a11f446c849806100be423a849d11b214e0174849511b80a2014c02a911aa353173c9d1518183d64e8a8b2c5d726c145369dd82ab2435444e2ea93d6877f013c1df50dfa742202c03c424fa1be4f1c88991c1049e11a48d490df08be46c41ee93b1274e4faa889d1c1049e11a48d490df08be46c41ee93b12376444c9d387d70faa483c9499213117645942c881ff229a460401a91c703214fae0818074a7d317e40da484f8dca1b7c148884ea7b34e8c07e92aea7a316440da53b1a382093c9d890dea377093c8e090df23764ec602a93d0a377093c8e093d121be4f1c86f91bb07be17ac72493a700ee437a999c03501fa4abc9ee5113849e470423493b121be444c8a680352382093c8e6916500a64e9c993933323514f5e2fd87530c554f4e2b38796a6674ccc9d8c24f2382437c23491a907be46ec8e085fb2761444e12791c121be444c1e9846923520f7c8dd85fb0bb218b2889d1c1049e444c9e8c4692351444e86f91130066470412791cd22ca014c9d39330a62f12cc98b5333a382093c8e69332a78317941fd93cca39b018c8e653b38b5a1b929c0c2c705f5470e03e81b12333033c893c11d0f79441e3ea88491149238e02281a8849f441c86f804f049e45948898033230207948cc91b101f201c489381278faa0c0442487d702ea4e7c163810f0b2a06c44718126831b0aa40c65199a226437c8c0824f22ca07940199107009e470407b80710faa212498885f927b121662f293d2856f07b42e682b100e2202c0c8424f849e46ec88391c10c0e0adc8cc918110b245341ff914690b3471c42c42b7849e46ec86f910701ee013c15b91c32302437c01b91c103ee4f043eb920f277645342ec914703fe141446a42b7849e) (ReplayFast.packedGroup 6 0x30aa6d8ca052606001c758802f297a05cc8c084591d9e0e24a4e845f1d6601f46d8549d80b64f7e22f8eb2a7af07ac76351818b9241b68c08ec69b633adc40487b9021e3af2144c5d520d9001e981800705123c0c22c94ac8513001c9818a051b623bc434c8f090bf64e8c14483d91e024a6c3ac8f18851300bc07b86991e12015403a87d70faa4854907884905124f5c0ff8efd0bf24c42144cef90b920a229ebc02f026e04e49278f011de6171c94a9317294a52ec78a53a383ee3bfa6d8c02f031e1a64784845f1e0e0f746d881d703c2473477e4db180aa01d495487d70b2217e49078efd239a07fc144d499251a3be20c7c10308be3c1a003d303140a001c1448db1031e1a6422f8f32831f015407e802f0d3237547ff80491f3607b40c793df1021375607e83d9243936c60178459203e07ec6d887d708be0efc7964db18b7a14bc09b85250a3a14ac09c9215241e063c963924f1fee10841f29294904b4f7440882e308d20efc798441f87ce11a480f43a783da4f7440882e327a90a26003869b0d3240da003c0fd2606281401782890b9207b49d1881105c60e9c6ea81ed0b924e8c40882e3101a1f8c07e8227005e01c4003804f0132107c6d843a785124c0c5028459104a07b42e493a310220b8c2fd80fd005e0e9c6eac05500e10e9e28e83170f0607b42e493a3102248f4113802f065208e481583a71ba71d6481843a78a5e147494d844f1fee10841d38dd30d6e3752412c1ed0b924e8c40882e3101a1f8c07e8227005e52740f685c9005e107c41293d707a60ff41f993d900aa406a9ebc419098645226d8cf3108d2406a412c4210b9217eca52882527924052412c1ed07a60fdc9ec80551fed0a2698185fb01fa089c502802f062e0ca411c852f026e147409c8289104a075c100924f0bb2066c2278db11f4a1084a528fd91f6a014c03887d510921b0480787491f5b10043144fa5826630aa6d8c51d0a5e113c18b81330f0630ac2108fd920163d2c156864f1b61349e9568074904b0a2407e822726060c5c1948239104a528c5a18d270baa4f5c7d64d278bf614bc18b851d0f0634b434d864f03aa349c22784970bae18b2412d303062e0ca411c852f026e147409c924f0bb2424c2278825044e3ec47ec81e1296520961138317064a07dc4124289844e4c0c5028317065208e429781370a3a0c9409c94c103ee52fc144924f0bb2424c2278825857a349c9eb842120290a262fd81d1047e074c0fb80fd044e0c5c19294b51f5a1f648898fa5104a0aec695828905ea347aa5fd4c1260617ec07e8227140a00bc00c801b064a14ac0ff94c71e4252fca62807d29861f5c3f0809908423e3491792f2a98f117c34d81d4a98b530498185fb01fa089c502802f1e4252fc03e94c30fae1f8404c84211f1a4bcc7d2867f2459530e0fb802f077d3e9639981f7058a52d43ed88371e8a0bfc1568fad0ea63e92a60d4c103fe3e22a60d30301fa04dc09c91cd1f12493c8a383d31e4e3f6490ec421243952fe18b8329047214bc28e844d021a075420f8b62a97b3b2c0248ec0a95f3c041ec94aea977100497f54b988b640faa57cf011e060f8c22d8f06a607281418b832904724c0c34794aea96f1574a4154b581fa00bc03880511ecd52c67c683d91f1d52bea4c8fa31dc252c4788802f01fa07b45a1818f101a20443f194aea967108469354af85c63c4407e94af02120efc79d54afa95e3c42a58cf11005e075c0c7880d10221f8c1718ee101fa527ca57d03f083e5272a4fc1d70a5e149428e852b077e01c4920805508b6409aa4ec099000e01c2981c317065208e429781370266147409c924f089e1a3c8038f110842089c61551ff89b60b7a502c317065208e409b813923fe28140bd94a9005a4c0ca4e8227293d52761948133063e418ca4e82571f8a09144ab549d83fe1a4c8265303862e0ca411c8a05027204dc0bd9302940b47fc18b8329047204dc18f8139295e5264502825702fa4c0e0168133129d2816a4c8137027227cca588a0520c63e7c1228fc502fa00b42d481d103ae5272502c9f3140a14bc09b85250272107c21094b5296640fc235824507224c0c7de54b58a5e04dc2928139293605f4016839108e952ce09b8139026a03b424994b5005a168c1da94b2a96b0e3ca59c68f200d52c6786949f8d1e3c42a4cd49f29323c32a57d1ff062e0ca411c852f026e0c7c28e8139089a113c1c7802d02fa095c96d949b13e6527ca598f0ca93f088c1138f9ea937526c12382431f91526e29785250a3a14ac791824524814b6e09c8135092203b28ffc317065208e42978137063e147409c949b293e4b6c12a94af296205ec927802d089e0e44a5a8efd1de23c04781805923fe0f6475854b5844e52d44f954b1863e0c5c194823929364b6c12a949f0a5e04dc28e81392966089ca5889f3005a0e3c22794b5940a10847da82431e5552ce77e8ef11df2090c11289f2a9630c5c1948239293e04cc113894aa95f526ca57822704da27caa54c137027252a2a57c1d729614b6ea4f8317065208e4a4d852f0a3a117c22692db03ae52bca58cefd03b2078c77c93951e1152be09b8139044e2814a52841f249e3ef40ec81d4a5b711a422f8137027252bc1138a05294a107c1c7924f1f7a406c01681d50bf201842d1818f076a20241e992daa95f)))) (q (q (ReplayFast.packedGroup 6 0x1474192852b0c5253d43bf874d0d6216e422f849129c62482a7ac667062e0c7c3ba86c7070616e4501827d150d52a62fd81ff295153ce2fd83170a4a0c7c28e949f091a18a43ce877f0e921e5aa73c1ed23514c2600393dd2996025c7848ed91ffe00c407e94dd26123e6c8d485cf10220b8ca6b93d90fca0154a7954d787b2539a984ced90bbe4c24a6b8055009e53ce80f94f188d23ccaa6bc5df00f61064a6e94cb1ffe01d43eb9215252a164422c92a9203d52a60bd8317064a52a40d394d38036523415e53dd800e025c19483170466177c98493dd29a6535c78454e788b2407aa6bc139026e493c7ff8459203e0e1ca6b94dd83ee3f92a6bc0fd0062015403a87d510764a4c3eb845f1e664aa4380807d01a2165c3de811f1eed534e0038317065208cc2fd94d30ea23eb2a69c5fb000e18f4292831f29a61e5c3ac8faca9a717eca4f94bf8802451aa4fc329063e1a2422f8254a7bb025c0038317065208cc2ef930927ba3b62a4ecee929ae3bb29eec5fb0bbe05ec31e831f064a14ac7d684010ea218b48a38ee91d8e0b7491794bf1d854c2609c8137249e0f4c22c880d1db217ec6e9c629114b1d64776480d87a620341ec901f0bf6374c314480d87a63ffc2fd86290eb2405204bc007065204dc18b8139012e22944069285249e08cca65528588b220941f283df2999209676783d71d95203600388a50c7a025c1e98329026e0c5c192852b02724d6c1c785dd249e08cc4128eb11d823b4c111803b03de4f741ed8101101a3b3c3f1860508d24a14759810d09b636c447f84190b720ec433686cb0d61209609c8137012e4d6c92788a503f60f9c1ef8f0726120754412901aa6b74d6c1f283e71ff54d6e76983e11d952296452809729ba0f9c9ad48a5812e0f4c0038329062e229411994dd07ca0f7ca4e8ef91e023c0c01a85dd086e0ec422d8ef30986538c7788f15009e0adaa4ec1fb062e0c9401880fd0d263e8c803822327ba177421b83b110223d7426182e320e60b04a4f93d58562347a452c09729ba04e409b924f07ca0e9e3499006831f1f5c0384097a9a607ec1d3949d031e00c407e8097114a5284a7248a5812e534c1d3949d031e07ec194831f08b648c49ea87d510920c041fa86931e76013c4528fc90c1a44f42638f3b1eba3df4452810f1f9204b4162922ca9cb1a4c8134097a9a60e9ca4e818f01fa00c409c8137249e001c2ef81fb0c7a5394a6685c108be1164796807d0fca1f5c90a87e1252a106404b8668a9cb534c1d3949d031e03f4a73418f827204dc9278f010d263c4401b818ea93b0e9ca69869329ca3be47888035031f1164781818f293953b678094cb8bba532a0c7c18f29c5539634983a729a607ec01880fd29da07ec29785250a3a14ac22c94e51f464ccc0278109248153be26183b0874f0e9c93dc69d1e0d0e9e297851d027204dc1d3924f0892001c2ef94d3006207eca77863d0cca4f543eb921524f61a747fd9049262e1dd482154ef8d3a4d6e349903e874f534c1d3935aa9db52840fd852f0a4a147429592c7266653ae0288f72a4f704dc09c924f1ea249ec7a554e9820603f478354e780625272a72c45b07ea0ca418f832504b6538c5bb949b0c1a48b48ff913ca9c703dc07e8ef0a9c30c5c099831f026a04242c5838302e1537e297852508d5534ea6994dd8d263b822c9c07d01e6164aa69d4d329b307e476354d3800e3bb4a698ecb1d625364a6854db88d20432a6cc03d08b23b3c2f594d71dd217ac31e85c108be5354759873500b63b9445d85db0eea216c33292152719535e31e86030f1a117c3448eb3047e01f4079805b1f29535622f931b00b63acaa69c007065204dc18b8139249e08cc3498ee10c7a1774334843729a31a7476954cf9dda1dd433354cd88b23fdaa65c43700f5525ea4b807927aa040c7834fd1a996181c3018fd0a99741d43058fc8a99318f495a54c7a05a40c43ee902a876b17741da54c5833e08ca96ec137027216cc96e54c38bba0fec1dac437076953060f88076a97f0b2453745e9851217a22d5c137027216aaa5ec48d0c5952ce31a87ba9f5b174c7d653df8032006c2e983250a564bce31e8629245e18b2502c3ff062e147421b92f3051219ac2f4c7590efd001e00385e91db92276061934a8bd3001c18b8329047228149ef90031e1a00bc07e889d209a17a4a59902308d252d63499062a9670f94a4ec1fb294117a60038317065208e450293df200600bc786889d209a0f940fd80fd1e6e1f943eb87d5242a212493d928720763f1434990630bd2116495490228bd317a42f5906b2046136c1fa913c913b400c07e94ad293a0f641f190232076116422d90631e6e3dec03e8247009e2274a5254ad83ee3fa2a4ed003293a3e7c2ec8f59295a1f5c3ea87db242a21249498837262e419ca5994b52046484c7e281ff0c02069c0e9829f1fd252ee16282ff0e6618aaa5ac5d90bfe1d5c1fc925f0c5e093c0ff8fc50d823fa2a59c0511ef552b607e94aca93b07b48d4881105c64f541df83d907c652729efcf0d005e0124a4c8f9f1dba3d640f680fd27be52b67bd94a580a201c2a4ecf372046116c81d53df83da1f5c907818d1fd14c0e40687e327be36c603e80f30131001e0038db123031a6c7694db1800e0c5c19482391d62089c29781330a3a36c41cb8421089e) (q (ReplayFast.packedGroup 6 0x3e2443187df00ea075c0f081f70a5e1494235846d239a3ec27c4c05500f604e409b924f006253a404b8635295e3e240fb80750fae48549a981ff25754d4e297807b0a3a112431a8b4d021a14bc2929213117616442359295239a3ed295dd21311764bec7da4f8980aa04e409b924f00623f649a99215257501ce03d8007012e18d4a57822300e653bc7c4407380e61f5494988490446087c03d8007012e18d4a5785d303ee536ca7193b529de3e8c31e934729e3199c948907324263e12839c38f0bf604dc18b851d064a14ac09c817d256a00b41d590730c5153be10f852f026e149428e8139249e1124a75d34708d5538e111821f0a5e04dc099851d02723e3c9278449268e409c17e8fb903fe304aa6dc63529b501ce31a807329b70154a754073806201eca748072a95f3c2476c9037203e53a4a6d83dd0a5e04dc099851d027252bc7cd924f0892100c64254af80aa0f7401894aea9b701541ee8031026e04e420e8fff249e3e6ca57c1ed0fb34d8c9ec463580f6025c3ec90370c6a1a54828463580f6025c3ec8ed929d240dc7848139026e0e4431a817d005a00bc003852f0a3a52bc2248fff083a4b047cd94db239a0434a6e8b4ca9b718f42ef81970cd14b061f192c129cd52be04b87d91e1204e409b807b06520c5c92782331f36088c76c94e9026611a40868b0ca9471b1c35847d987f218d48a386350fb204e409b839102fa012c01653f18ac64fc23ecc0070fb218d2a4bc31f064a228692f82de8fb30fcc89e85d30c1a528a31ac07b0c6a17fc1c8852f026e147409c88a10fb2493c22494968fb3001c31a88a10c7a01ec2e9852f06520c5c28e82330fb2112433448a1914201ec8b2ced30d2a3b82450d30900f653a431a85ff072214bc28e88a11dfa014ca579165089241b403a87d510920bf4788949787f2525aa5fc07525620bf2a57c8a100f63c1c1f191651e01228645083910c6a17fc8b283d3006201eca74852f0a3a1124a4b94af297a3ef41f18fb4a97b014c3f982fca95f40fc1f19006a92f001c2e98329026e0c5c09c863d0cd218b4119819702f600b2450c07b29d218d42ff80070ba60e442978329026e0c5c28e83250a5604e48b28449114218f43348665046605ec01685b9032e4d14839c6c70d621d343bf48a1806217fc450805300ea1f5c3ea921510920bf48038f5d262e41cc1fc8288a583482c96051658c6a04dc09c924f0fb122867de86951f911f662ff820122c918d603d8097065204dc18b81391e123b6481b8fc101fa078434a90510c6a3ffc92782331f36081411194db168518d634a905100a6078407e8031083a0f8c03a87d70faa485442492950b222284a78449788b63cca03dc097092e3b6431a832900f60c7c22d825b292e3c24799807d20a2091c02780fd0062034c3f487d9077d525e0eb81e127523f0231ac097092e3b64784807b000e04dc09c901f0c6a414480f85f11db203f40188fff07b2015495346358bba493c21b863507f653ba31acf551f36015407e8031056e415224bc63500f614bc29284970bfe11d224bc635065201ec18b84970466001c2e9949727b952a677e8fc91f72164c791549782f604dc09c839107ee00b40cb862ca4af174c18b851d0c5a18c42d287570eb21dfc332506d806200dc780463582720c5c1948497046601ec18f8135021203b4a5f8256892f001c2e9807b06520c7c31a849720da123492b80fd29c63c04788845b25b600dc781825700aa0f642f88601117618b443181d70fbe525a92bc07b000e18d424b906d091a174c194831f24ae095c12d86010c5252a4084845b228e04cca5e94af2962088c58654bd96c22eaaa54c317063e1d641c1525780f6001c836848d0ba64b6c9ee85ff24ae528e2788628a7bb14bc2928474a61307840fb8fb0a127424c138826716bd424e5ac827d16e93cfe815907324d63cfa836c401000e174c334866b0b4a53e278cc5f1255137ae78c87d7241e539c80a4a0593e63bfc7ee8fd91f1201542e793d893e707b444dc1f71f1118d62e984370cd21694502449780f63b84758800706520c7c24b866b0c6a3b0c12b85f325b63acc03e80f300b22064362c1df1d8d18d603d80070ba63ac424b866b0cce1694246862d027204dc00385d30cce16c42d7802d03fe012a24bcecb1dc2174c194831f0c6a1b1412b85d30d8a3b0c122831f064a3b1c77687751dca226c24b861f0bfa3ba416e82c90e6e37e224bcec702f63b2c18b851d0a563b943bf889b092e066c75b84c509660ab46f544978ba604dc09c802d13e616bc13e827f0cd228cc48387a9092e18a244dc317064a0af484946c5862e0c9430081ff0c56424c36982bc8c6b3b8476093d70ba63b0444d906d083219a431a85cf044605cc3b5803d070e0c5c19291a910123b1c776877526123b9415d87bb055617c43628ecf07320fdc6d753098eea3b943518ee926071d347d6489b9d82179c30085ff1d86528c767824500c246a444d81b4a0db173c83685cf007a204491e94fb252901ee003863d27ba532c98485d300f6199c20c94f3295252f40eb94f51d623b047658223235200ec98154f5800e18f42e986670bf653d4a7dc3d329f318a42f4c3170a3a17a2a7bc03500623be2a7ac0070ba601ec24694f4a97b17eca5e54f5800e18f42e9807b0cce53cc0be85fb062e) (ReplayFast.packedGroup 6 0x11dc28e852f026e493c22380ff820a4b2207ac08f01ea3cdc4458edd01fe03d479b8477011e001c02981af00ca0462445cfc500c601ca07acedd018611dc297808f0a4a03d4039885d80ce11b207acfc503c2023c07a84770a5e147422683dd07ce0f8c811904d2006175c9d58013000d03d603e80f5009e3f147bd80310fca1f54121859582ea20ec42481b50362033c2ca811d0f7120961218b789037158c0a4441f87ba107a40cd03f05fa3ef23fed1d706fd1fee03393a88fd304cc09a81708d8b0df40b846a187ba4ed208ccfc51ef6408c7f4903b0bf20f74467403b80e600ec75980631d863af476382c71d62046476e8227062e0ca411c8325063e0b6c0488b5d0212460476e4119823201cc01d8eb300ca018c7618329063e1b147708257048a1a543508ed31dda17f498146c580e600ec75980631d861b1408c807300763acc75e80631d8601947678ec7058e4a0c1e987058ba6008401183250a5617ec979411980763acc08c8ed88d433af47618ecf0a4a0c7c192852b1dd20b9426f84cb05a237da08cc6930d3a3b8422f8ed2807701cc01d8ecf00ce0c7c061832904aa3b0c12181191d7a3b0c18f83251d8e0b6c0ef82c71a65046601d8ecf03ae01cc0338ec31d6201f4048804d1d8e090c75e82c7261500ee061852f0a4a0eec236811903ae1fec3f482471dc20e24758807d012201cc0098329062e0c9401d81ff1d8e3b6435085e529860fec9968239057a06b2350c5eb07763b2c412921d1dba535439c949c807701cc75e8eb1009a3b0475b803b044605cc0eb810f0f7220240c68ec682333ac41948317026604641198ec104464f5c60341198776030c297852508da1fec3f482471dc208fca0781191db20b1430380731d7a0eec758809100461ff47658825243a3b7431e85df0d124ad43c286a10e361c14774411980e6004c0118329062e4e5408c82388ffb3ac4039801306520c5c19294c307f64cb411c8edd1d6e3b9411393831d820b049eb93d48fd301cc0488eb10ff63af43fe81c7103201343f48ebd071201f402684930922034c3f3881b10ba1ef40878eb690bb00ec01e8ec122823b2a40dc3bb0b2e05cc7ca8ec12282451c4128ed88fd30e2403e81351d6e043c01c80d30fce1fa43de885d0b2e23d44878125078920661dd889c8ffb01cc75e83891d6201f4048804d1d6e043c01c8011026625423fdc3bb018601a403941198c7a0c7c19285d3268a4ad438582de8123024407980f71d610246077807301223ac477894e900ca018c7818efd1dee078477f888b1036207441b82e31dfe013409981350b1605c41be8ef3270200cc15680771e2a0f4c1ec932d1e01024607e8eb301fa01cc0318ec302ea019476783891d7a040476980ef009a0ca418b8133063e0c9409a858b29c205c475b8ec705b60df4087803903be0b1c44587fd102e206c77492450f7a20dc04882fb0232309415684ad04721f7477241b78ff620740db826b0371016602c8818a9df0f6c1f08ff6a9d71a4c78854db872211aa31ac6351e0152be38b82dea6c714bc292851d0a563c0c11192c6a6a73ccc1218fc0a0e73e141218f20901b1e743bf47d987aa3ffa31ac2231f19025e194831f027204d4076846904ad01ee1dd94de80e701ec0398ed30c6a406c02a936329d23c1c04b94af0a5e1494235846d101a4afc7de91cd26a6075c3ec81d4901b01ec31a807320363b4c04b94af000e0ca409b831702720f4c1ec889b1ff6493c1194073800e025c03d8635295e174c2978329026e0c5c292813900e6106483994e926c611ac23693470466493c406935329b610747fb94e3a57e3ed2a6dcf03257e3bf29b1c137027253dc927906ca0e701cc20c809700f618d4a5780070a5e0ca409b83170a4a04e4758841d1d96493c11994ea80e7001c04b807b0c6a52bc2e9852f026e149428e813900e63ac476790731d82493c2248ecb007a0f54a6f863d0cca11b477687751dca172c94a884d2526484c761935383fe4732960c0e1021941ce31a807b0a5e149423583170652060c1198007012e01ec31a94af0ba618f42fd93470cce4a4483983ff1f4b0804316489b8ba63e92039c007012e01ec31a94af0ba60ca409b8317027201cc1e983dd07c63fdc92782331136409c7d2c63d0bf653e4333489b8a5e1494338846a80e701eca7480970c6a52bc0398f032746015409b813911363be4927906d1e023e2603a87d7242a4d8c94a489b80aa001c2e98329062e060c01a823300ea1f5c3ea921525264ef478086951e2218f49a3866720e6484c77e4073812e01ec31a94af000e14bc19483170a3a00c444d818303da4b04119807308923fdc9a393b5200d01ce039889b062e0ca40c182331f4a0e3c18b8329030608cc03d94e9000e025c31a94af0ba604dc09c9353005a05f42d886671f1207b40188fb92062014c3ba93d90b9a40aa9a9c3170652060c1198133075630a27c4c1ed006201543ec489b80f6025c31a94af000e14bc19483170a4a14742958f8904664b1c44d8055006253a42e993b500ea3e8c3ea863d268e4a4ca784f89806201eca748007012e18d4a57852f026e147409c924f08923e247fb935303ae07fc7dc8fdd00a6531e03a87d70faa4854424929507421b042e584ad298d4d4e0998c13257707dc7ee4f8980f600c4a74863500aa))) (q (ReplayFast.packedGroup 6 0x1cc0268091254d21560eb87d90b2a00ec42a860126112176194831f00c6096c0e7485583ae174c3ec859500e6004c0d58023007605ec194831f064a14ac16f88bd2612018c0e7825b0c7a16e436486b08b2b01142ca47d993e64f5c76046c390aa1b0a2cbd4b11d810ade15b90368b2b177c11881a8888710fc96442b78fb2407a08dc137027216bc2d8802c81eb03d481d811b056e100482642b79dba046c07a903b056e0fd481142b783f617ac02a82b7200600dc08d83d3264e015415b885d20050ade07a903b056e3c340858f14856f03d481d811b1dba0ff482681fb01ea40ec08d8edd00620fbc811805507fa41342f583d32655046e07a903b0886004c48790030b2e0adc7e285951e6e01948118edd1ef60f7c82693cb0bae4cb47868f991eb2419c4578031095a043c7cf81dd0b9a0ac408d45958b2a3dea457d3cb06520c5c1928239057a48fa2cac90f2006110c00980f52076165476e803500623e7c78685e5115d1656487900301ea40ec2ca80ef1e2a02422cac91d03ae0adc7e2890f2006110c026801301ea40ec76e8cd31e1a01f412185950cf1334e9e588af0bca081248ecedd121e400c07a903b123a03bc0788f151e19247606182b71f8a243c8018443002603d481d8329062e0c7c12a81e104862d1408582392706526468e42b78b2e243c8018443009a03d481d806300ce3cdc8118edd07be41349e585d70c024cb47868f5920ce00c4078862d03fe0adc7cf4597921e400c221801301ea40ec1948317026a3e5476e8fe900c6019c79b90231ef62474077810b04723c3401887e500fa1f5c3ea92931a4a06f42cb8ce319a6098c0b48cfe9a4b34949c194988b2f0e2402690630f7a165c9545063823e1c0248ec4431fd2019c81183891ef6018c79b8edd1f2a243c801804d01ea40ec09a8f151e1a00c407887e500fa2ccc48e8b4b0fae07043de811d17353fa676e890f2006110c07a903b20c63cdc08480651e2a3dec78680311fd1418e7bd80c31f8a3b747ca8443009a03d481d806920c603bc0858f0d048600c43f2807d0b2a1f52831cedd1f2a243c8018443009a03d481d8f151e1a4ebc22c90629f2b3b740fd904d121e400c221801301ea40ec9e581d706520c5c11c81ed272a3e7a487cedd295a110c7ca8edd006e018c79b80f700ce408c487804d00260ca418b8133027201d43eb9215241e41ac2c885eb252a413420c91471f3e08d494680bf293141ae2218f9500ce408c0318f37121e4f8c76e4f95921e110c76e80371f2a3dec7f4cfc51dba408c0f0804d26de3fa27cacfc51dba078401b890f0886013407a903b06520c7c0328f3704aa3dec12180f700ea2ddc3ea810b0b2a01f4786490f9dba0f6401b902308863dec01180131d623f140328f37009a3fa41dfc1e104860b1c1df92b10361110e00380f52076042c221904d01ea40ec487902308b252d278ac04708724b22487c443209a03d481d8f010872400c1eb80f520763c0421c90030832110c8268edd0b8217ac01b890f25293c061948317026604e405c80bd008a08d2487c055109a217694993b688873b7407a903b000e4f2c8018135006e110c42e8fc500a60784487902307b217e49098cbf2552218c077881f036a08fc064872f1e6d243e7e281e101ea40ec1948137062e0c7c19281390722116c22c85ff1e6e418c12f8249138e00b402292ff1f3e3d6483382c1056234c242ec44301ea40ec194831f0c020744918844302fa03d481d80072796400c81183d9021652b41948137062e04e45a589db005a011411a827f1a49110e07a903b000e4f2c801803703ae3d642218f9f0b9e3fa49d0880910224a4c17183bf1e6e116c22f902320c601549dc444383ae03d481d93cb200600dc09b813902f601140ff802d1f8a0e44029902307b24cc208cc443277903d642e8f371dba013c07c81191f3e00d40f68f0100ea1f5c3ea8fe9241e4a4c9dd906701ea408c954926b0e0217d483184c720d64cdc83740f582323e7c76e803503da217479b80f9009e3c0403a87d5109203d47868329121e011c1c7831f1d623f1412a8201250e090c69b83f320993c0642e8f37009e03e408c8f9f006a03d4786890f008e0f4c1f3904d0bae3e647ac84c3056e419a758c137027205f4033802c921f04647cf90030b9e243c0778edd07c63ac47ac90df1fd13ac608c81ed1f3d243e23b811901ea3c34194831711eb08d4093489d8b9e010c957928c90bb046407a8f0d08ee0ca418b8235020a049e29781330a3a04e405e80b7008e111a08cc0f51e1a11dc29781370a3a04e40bd804502323f14093885d249e00b4801844707224b2481180ef1dba00dc95f485d9dba04647e2885d2046049c08181e126712176026812702323f140328edd1e6e3dec07c885d200600dc12181e100ea1f5442481b1058e3fa242ec065024e046442e869d209921767bd8f371f8a0ca418f832507e609547f482db04860b1c6f9412782323f1407a8f0d008a0f4c42e804d1dba0f741f383e3204641348018f7b00ca4cb479b8f5901f200cc44e81d7294a049c7f4489d8bb20c5c19282bd0355217607a8f0d008a05ec09b8139249e00b41c8900307aa408a08cc4770a5e149408c806310b9222e0fe8078823303d4786804502f611dc29781370a4a04e4016839108da03d47868139008a) (q (ReplayFast.packedGroup 6 0x1f5c3ea920f25264a3493588950b9a414482c8fd11e19033e01a80ef00a601d43eb920f251a1734261905480f3026407a81330272215434e8079005e00dc01a803311163d2c05f885b1a4901e634e8855013201e422880cf07220eec7588047299a3fea228c09910aa01e41c884511d62011c1d349f388b63caa42dc5dd271501e603c869d10aa216c067c4591f7a014c3a4845908d23cc407b80ce90b701e4228c69d10aa1d2477c949b10b6013c22880f700e911463ea884908a227ca03cc69d10aa01e479b80f710b53cde23484591e3b03dc798488981ee3c7203cc8550d3a01e47a8869308b23d7203cc74910aa0e447588099008a1a7407a80790fae48549078f7b262e3cdc31e845903aa410c44485db26b93cde1c88eb1008a0ca418f8ef904b6082c3fd4ef98186216e349852f0a4a147429594b92481215604c885510b600bc01b803500661a7407a81330272222c05f82311e89216e3a480f5026604e442d869d1df203bc05c8443016e3dec10f823110ae3cdc0ea4ef98d3a216c77c8f669ef7106431a888a9ecf1d2407a81330272406c21f8443020e02fc796821f0462013c7c7807510162222790c04f1ef60414796485b81ea18f43a480131e423d9c20c80a710b6485431a869d11153c8602280130e9214bc292851d0a56087c052885b241e22249638ef901ee040c790845f03a9216e7bd87d710b601d407b8103095e3cb422f901a9ef704e409a805500a6013c7dc8f2d04a203b27b3c045008e1d2409980bd01de3d9c3eb80789ecf1d2407a920f1ece3d2c7c685c3032219a415885db20153d9e90a80f51df23d3c98b902b1eb3176c3344f378f92222242ac09910aa03bc3a480f50266040ca7280550bd61a4c81f843f088602f40178045043e3e8c784d3cf1111215604c885529ca3be63a494a09dbb087c05f4d2584620752445c43f088a3fea42ac0f5005e00dc01a869310a91f9629781330a4a14742958139258e1f947fb4855826604e48038fa30fcb11142c9c231017d034601792a8819f441c03a409980e6026403180cf13e61d24039809900c6033c07a885501a2164c3f2803129d51f96039804d01221d2403a87d5109211441228073009a17b40488f7d119e3fb22c9c073009a02447848fc120a200c4a5f40d180e6004c76e80d11a4a407a068c3df1115033e04c845f00e6026403188550122033c068901f1e123f0420fc031257d034642a8099019e02443a492490e92215404c80cf012203442f592a9006249ea068c74910aa026406780d101ea01cc0318fb91ee64c34816860313a240c2068c07300c6013411f80d1203e3ee420f845081a301cc026809101a23c247e080310bf24eb2068c073009a024434e80d0883f024492440d19e0e3ef401894ab08a1033e20f903707be406a04cc85500e6013401180910e9203d406785df0b26407c7968f0300fa00c444587e50fae1f543f0884910764a1c7dc8f7301a2034c11f8247204e18f430392b50132070431e804d0a5e1494295932108da3c5477c866509be124424693069e2b18f40108023062e1474724c8af13a21efa457c525063e0c9429586b10eea1e5a04cc0f50bbe01cc011863d256a181c010801301220c9429581ab0352073c10f80992642106438d8665291a1ac2445c3e720360f4c1f288af1fed164e039804d01221d242c983df0bd64f6c2f583df1c92222c77f46358b824a522c9cf7701ea3ccc7848073002634942c990510c7a02440268749006201d43ea883b252601f406785df10aa008401183170a3a225403490590c0e4ad431a823f13a21efc77cc63d0a5e1494344866508da123438d871909224c1c06849d18c7a4b0a31ac0f5002634940268749006201d43ea883b2255033e42a8073009a02443a480f506520c7c09a92b729ee3b7403a87d70faa483c9498f15071218d411f8255038e096c0de80cf1f363c247998f7702e64f64111807d0f7a164465b811f0785033e1c4809100e601343a494f700ea1f5441d9293256e17ac1e18f371e423be47b3807d019e047c09289d10f713cde0488073009a1d242f580f526661a749e294ed1e0d3c5680f936311123e3a31ac63501221d24a7b80f510aa3b74a508073040a0714048804d0e9253dc07a88551dba01d43ea92930fae483c0108f9b1e123ccc7bb91a927b2164c44a8fff0b9a414482c8f0da64a415276ed2b700e6004c76e83df1a4b34941ee90369dbb407c1f383e520363fdca6594e49a4b0f7c1ec94c31ffd18d642a863527b9334e790926b1f4518d642a934b01ea4adca6580910e92334c5a28d1d26c618d41ec84931a6d334e95b809119a609c413381691a45338e39184de99a7099c5a1485580e6019c104885493e73f043498fc887df0fbc457491da4461dca487d2110ee522be21b914090ab01cc032806701221d2442a9353293622bc03283c908b204345a548afa9360f9c22c8fbd04863cc242ac31f00e60194194806704aa04cc604474981ea21543a481d700763b642ca81ef1d8121563a487d983f653723a4c1d70a5e0c5c292851d0ba61f642ca8073007621542fe930900ce018c457863d268a4a2c3a687490efe199445ec48d08d922be0eb87d90b2a00ec45781f71fd922be0eb87d90b2a00ec039930900ce4aec45783d3228d22be2f881d70fb2165401d93a30062) (ReplayFast.packedGroup 6 0x40c78e4f3780aa07547c681031f113cce04c81cf01ea3ccc1dd852f0a4a042c6924f33826604e405c8663016d3c5601192bc940b17ec31e85b30b6a4b7478c8edd0bd2124c22141cf8776026407a80790ba601cc0118021140a073c31e85fb0b7217c40318f151e32527c2f44f198c7a0c5c28e88af0f1a1efa78ac0f500f202641dd8a05039e17c42e9863d0cca117c1ff92908be301cc01085d30bf6008c31e85b90a5e0ca4292831f0be20954344846d091a3c5433245f180e600842e985fb004618f42dc83250a5617c49a28f190d621b2436390f5256e199a78cc0210ba617ec011863d0b720c5c28e87070e9a17a43df848d0cc922f603e91988be314bc29281ff256e22f49a341cf80aa1d2404880750fb620dc3ea92931092026407a80790ba60ca418f8f1904b63ccc30092a90b2217c478893d919a607fc87a81cf053e52ec7f64a0580e60eec03c80f51dba01ec07a8079077601cc76e80550e92024403a87d5109202641da8f191e66180402a80750faa4a4c8a38cd30fae483c1dd8a0527760a2479f4f33877652a4a4d93e89e3302440398063257e4aa42f88fc89dbb008401185d306520c7c31e85fb0b7218b43148e490d1217a422f81bd04a93926292831f064a14ac383879727921ac22f4c52f0a4a17a43444d25820a11b24e8d29524164a32444c52f0a4a27442f4c0e908d90ff629785250b16126c085810900e61c1423a43b587fa0ed2228c2310401033e20c8edc8133004c0398045008e00bc03c874901ea026406784510bd2349472480551e66222478c80771df21f549498cd29e33401c79580f7274922260178f5d11123c62799cfed1e4e17c49f24ef98b9a4c044084e499fee3d3c7c78f2d1fba173c07b90de9a4b03d403c809908a2004c039852f0a4a11ac21f8107080234922f4c601002601cc02383d310b63eb421f85e90cd60294692c58b0935114603c80cf0c020264009807301ea14bc292845104a211b420093de819f349404c801300e60114023802f01ea01e43a4832902660c7c7da8f851f7201541ec80cf0bf639242288fbd04aa03840818075113a1f5c10f9215277e02f2067c01300e6011c7da8fb907b200bc7e480cf0be24f947914e49802601cc31e85fb293e1a1c2284d2580a606bc04c801300e600bc07a80790e9234944f98e490bf6114411f8ef91e1a40b480d85f702064eb2786c5f923c53be607a8749013201e40d78d251c92004c03980450ea208049a24e49835e00bc00980cf1c923cb49bf8f3a9c93014c07b80750faa212494982fd2426409a715c5fb27bd27ce0098073008a10fc20089f29a4b004c0398045008e0f4c42d843f13e7080492b485b90b60f641f1901a90b73fdc1ee8ffa819f0ca418f825700e604e409a94df020e03b204cc01300e601e407a852f0a4a17fc04c81af019e0fe49ef847110ab041404b449785fa06d42fb907488a3006400d85d3062e147431e85b90d12392433280b30ccd026603c801306520c7c22880992462525c8a1409988a2026403c801300e6011424b80f48b9b173c9d044978bfe004c29783170a4a0c9492f83f927be11c415c94972286038424b81031ea207548238f751fc213a615482cb1c55125e0998b1688a3026403c85ff002601cc07a852f026614940678fbd02060fe49ef8b17020a11c2067c5ff002601cc02283f7092d026603c85ff002601cc02280f507a602640678451092f0804945445180f2004c1e98f970bfe01cc022802f01ea174c3a48329063e0c9422892310c5252bc8a1445187c63d440ea85cf1eea3f84a52880b2741033e1f183d31f2e03d43a480ef08a2033c7a844518bfe0e9e2e9843f0c5213a424d40cf80d60f8c1e98f97098e075492f85cf208e3dd40878fe127420b2c4048301025902660098073008e026408180f713e63fea04cc01300e6011c7a5807907a600bc3a48f97098e497c8078f6f00a2529408787d5060204b41658fd880f303d404c807907a620e406783e526b64a141d340cf80f2026407a83d310721d247ff83e3206e033c068c10b0885033e1f1903707b2407c01b83d306520c7c009849729ae3d54828845b1e66096c0278071297a1f547e08301227a450c26382c5269e3dda03cc74906520c7c09c813500f2216c7e080cf203e114400980d101de040c07b90371e66117c12b80ec81a317e4068445180f2216c7e08053013203d42e68f9b04121652067c07910b63f040298099019e3ffc01b874901ea04cc09c88550026019422885cd1e6601d47cd87d70faa08c490a8849017e4c4420c92fa90ab0e4403c8099026e04e442a8f9b112b05ec022802c90ab026403c8749019e3ffc24b85cf10aa3d5242dc0790132225442d8497820603dc24b903690b701e404c80cf1ffe22541c88eb1008a3e6c2e7885b1ea922560678fff006e1d2407a81330272407c02a88951f3608c402280bf08a210647c4489580aa033c7ff80370e9203d409985cf1eaa2254077810301ee40dc799843f08be02f4828821f0be24f3c94648958b9e216e3a48855a1be3f922e6c0cf1ffe173c01b874901ea04cc09c845100ea22743eb821f242a4e3405f445181de040c2219036819f1d2407a8137026604e41c785dd008e11141dc80bf2592087c11880ef1f3600d40678fc102fa3ac4016901f009a018c03a8f331eee))))) (q (q (q (ReplayFast.packedGroup 6 0x3ada067c389009e3ba42fa804f07fe3b2c07a803b11163b0402185cf0c0205f41e985d30e923b1c45280cf1dda1dd406888570f92173475b40d18086173c9de83a5083212b498940cf9d8e3ba47608173062e0c9429582bb1dca1ac439b86a305564eec5318809296616e203dc0f50ba6013c03d86011ba501ee07a85d301a201ec009804d009e1d2407a8133027200ec7708ec310720bf47658079102e10fc90780bf043e08c476080998086173c946407b8e92013c07a8073107201ec4f9807880f703d403988390ba6013c3a4811b0b5653e4332843f00f33b3c7698ee11d963b0c1ea937e809f03d404c804f00f601e4067860107a6174c3a48317063e451c316862929f21d641c180ff009a018c0de8107012253dc95b9093021a0ed42cb8deb00e1041e1e9883910b610fc1fe40ff87a601cc08d8665107210fc42d40cf81ea01e4027807b07a6174c06780d18bf63b7444d862d08a201ca067c07b29be013c03d80f500f202641da80ff019e1d2408c80d107b252f47dc40ff81de110c04840d1a97a3ed2067d02707b20f7480394c3207d01ee04c807901ea14bc1948525063e0e44758807b00e6019412a83c908e20e4404c8eb101ea01e42ff804f07a6174c31480cf0eb23f52067c74900f2013c1c880991d6201ec039806501ea0c7c1948255079204642e985ff07a618a4a4d8073009a02443a887f3092d01ee1c880991d6201ec032885480f7013c1e980f50722026475880790bfe174c1948525063e095403d863d07921a24314875924be1e5a03dc52f0a4a11c407a809901a1013e04c80f500f21d241948137063e04e407f8119009e0e4475883f708b6095422c949b146e00b402680d1063e0ca412a949b146a28e4192809100ea1f5c3ea8849107601ec17e8efd1e463da445e82db1be501ee29785250a3a14ac7888fc92482470c7be404f81ea01e404c80ff02320ed403d87491fee013c0398091009a01d43ea8849019e018c7dc82fd08be409a067c52500f61474297852b01ea01e404c80ff076a3fdc0278f03023202443a48073009a01d43eb920f29ce4b1c3ed88370faa21242e98593204e0bf47dc860103fe43d442e862b053e0b1439982ff1fb9013e3a480f5026604e421f8443020e02fc0778f2d0462013c0678f8e81ff14bc29281b108d606c403d80f500f2073c07f888b1f1e18040be80990ba61d2431e81b51fee0e3c22285b9140a19920dad01b0206033c0268f2081ff01ec0d8901b0206073c04c80f50e9204cc09c8fb900a603fc0c182310fca02fc01b8fdd0832531a07fc1b100f63ee4029901b0206073c04c80f50e923e3c0678ff7088a03fc9a540cf806a01d43eb9215026604e444e80cf277906c60e7809907223ac41d088550722026475881b100a6013c79141b1863e0e4404c8eb10652095478e8139026e0e84016817b25ba073c03c80f511721d241f981b11e563ed47c68243006a28dc4e38075078e189c3ea901510921fd498885f7201d06c60bd807901ea22e41c880991d621d2401b80750fae1f5490a8849077e06c420c93bd252a41cc9e841b18e9202641c88eb100f203d445c817b077e00dc03a87d510920c7c19482550bfe174c0998139017e087c7d2889d078e41cc4e381b50362189c2fb82c50e5a3ea21dfc13302723e141df80cf11390e860e7807901ea22e41c880991d621d241948133063e04e402680651e3a09541e4949b07e608c405f84190be200dc03a87d70faa485442483a1252a17a4256859124ea06d47ea45f19ede3ed48038fd90be6233a2f4c037252a16442e581b51f990f2601085ff0722174c31e86890b720f24724862887e73c741f986951ff6206401b94aa87e704cc09c8fa3200e00d444e8075043e1f5c05f9215277d0efe7c28fb5006a349c9de41cf877e1d2404c807b00e602441f981cf009a008401180f500f2174c781803100ea1f54424934b00c63ee417e90270c7a17ec33285b91e3217a22c9c0730be23b721dfc749013201ec039809107e6073c026802301ea01e42e98329063e3ac403293ab04aa043483680750fae164c77e8ef71de20efc77f4593864a0c7c16d81350b263ed47b48f23070e107403e8923166a449c5ce45939112164c7b788251e3d22267ec8f27104b10744124593863e0c9416383bf05b63cac20e8b9c87e70134011901b1e0e3ac403280311f7a3dd479883bf1fc1073e94880730042008c048809901ea01e42e98329063e0fcc0e785ff1d62019412a810d16ee526c31e86890b72392426c41cf80e601ec03c80f51dba073a1f9d29100e60134048807b013201e43a480f507e63c0c01880750faa21240e785fb0be2018c7dc8f73206222249a8902c839f1a54813407b80f600c40198ef301ea01e404c807b023200d401b83bb0a5e14940e78f8d088a349496441cf81ea01e404c807b006e1d2409981390462222c05f80b7088a3ed493081051e55046601a8037026604e41da906d1f1a10fc2c9407b80aa026403c874901ea04cc09c81cf023201ec1da843f0886041c05f80ef043e08c403a87d52526334c44e8f2b24d6401a03dc11900f5222e0ff85948233073c1dd80f500f2174c3a485250c7a3ccc3328667083210fc222821f046202b479b86e31e763cfc0818fbd0232222a79fc055113a538a79dc139026a094403180ec9e3b) (q (ReplayFast.packedGroup 6 0x20cc297860b04ad3fde0cd82b89fdb0de434182570c163c1a7f4c775057d3bce77988ea9fcb0f1c2374fe18732109a3fac31b06461fd27eed1d3028d3f6688d87889fab145c293844e9bc309ec6f04fd183023d127dec35b1f793f36a27923510353f2642a81709ebb1a1c7ae4fc58ed208641974fc1868e068436a82ba9e47158c7914fbd91a6237c7dcc85b1de53ed63888f6e9e7702d479d4fad8d920af27d4c1a10daa0afa7bac0e71ee93e9607781709f4709fc6e44f9f9dee1f927cdc36302910f0607483c09f2f04dc14991de9f2b067c15f4f8fa2c2448c163917a9f1b03241b18ef09f135154a084f8584d6381a7bec0af00593dee36f82bc89bb04cc2b7840d0aa213742354f778646095a1d4c54907513dd6071802c9ee7230c03183a69edf15bc3cb4f69852a1ac2361c6c3146d28465088a150b713d9e14a86c924d93d761bc92269eab0d1c2a6813f1ea308c415f4f4f8e1e43ea7a5c4130c893d16149802c9e7f0d1c8ef91f3052a16e279dc551027d3cde2ca82c09dff1c8477f46ab8a4e11aa297c2571e5a096a26ec76524ce14c430486ab09ba1cb2093c51d0a5e049c2264f33a3e64d7c1974f31808a4b92796c06303a53cae1358d6c9e4f0a541974f23819205220a2c12502893c862cf859b0e593c7e75e82c09e3b0cbc8f982190b713c661c994da9e23068411b4f0d808e0ee2784c2731c0d0ea61d484469e0f15cc1bd879a9e071a0c2dc4eff8e3616e277ec219081d3bde38888329de71f441bf4ef18ac20522776c35902913b9624692809dc312348854edd869a02d411c4ed38cfa103a767c34d016a47c2765c1250ac2051a763c347016a04fa761c64f28913b062dc8eb703920b7275ec32304753ade38587150b713ace0ca820a9d6315a42384e5f842a08d239fc3610e7d1fb63af87ec81a31d540684e498a6a12e2715c3db21d537ce1eb931a9bd71b5ca0e485d8bc221726e9c365284920662068818856f15648f24107820e0ada692c055276d334e1ba8e5e8ec30d2415e418d868e500201fc03f031918ee3b0863a851f05e4147421382ee084a3e0c1770f81102e1c5840a90430e2c41047898ac61e22445c3611115164e1a58592888315bc22043fd8a860ff2531c06127d128e629e9430946f010498b4a3583c64a1a42ac57110a92816024938293e7154ca3749d180ce44f2491c049247d233e1b791e121361e5a45ec3790d0606fc8fe48b98a6e11fc2be48a58b1e126a44ec247289d1e261b3878891370d2c36e82bc912b06ec96f488b8abe486a444c56706ea1e5a42ec3b10aa2521a42dc56323aa23840a382cb0f1121561bb80eb029920ee30484dd07a120962ad857a90334bdc22447f5852613a23f9d4670fcb1edc91047dda4e6051a3e4c55d0ebe15f43f6888d0ce2475496a80c302911d26206854f227e198c904844d046e1784024924b0dba06aa382c57b0be349a43c445e986e2429a2e6c57306f61e5a2c9c6d30ef916461918313032a08d2274c25704b6020c9fb4497868e4fac15d4451868e06549f5940088870cdc9e344418d021c343c943fd881a123c22643f780c64b5a1dfc3bf08e10fd6331878087e719ec2dc43c98fa605221dfc72f00ca11aa1dac70d26c90e9e1bd92e0874310bc2208530839f176ca6441b5806a170c46841b18a9210349a0411b826e04e444a41198bb64c4a068c775013316243d74097891a1b8a03dc6d10efd01e621b8664809f173c04c403b80f2013c01d83f507f23b4c34e8ed88077013c01d80f5026604e403d8ed9012e3b040228231017e226c21f9164812f013c04b803b020a034207fc2df2285034602780f500f2025c03d8ed901a200ec29785251d6603fc44d847081ff3af402b80f510723b2c02185cf07221d2410f80a5251a3ac44048ec310924c4417e85f71dc23ba4382925e812f025c027803b01ea20e403c80ff1db204649ad40ff80760e442e985ff02363ac407f8fa4823717fc01d8013008a3e5c1d3925f1dd23b0475b8ebd062e0c947698ec7292e0ae416582a9170e121c2758e2c812f013c01d807901ea0c5c192807b1db23af408d8065020a497c04b8ee911163b1ca4b8ec11d6e0ae4274411b807604642978525023638ac238411b9d6600ec08c83910a5e0ca409b8525063e04e47588ec304aa090c51b802d0e0a11c203dc04f01ea00ec08c94d080f3013c07a807b007601e408cc43f0b16042c24d4079809e534403c4107a9de406c1eb8ffa80f301e40278ed881ff04cc09c8231016d033e0308f0c8133010c4e8407b87a601e4027874901ea00ec7678ed90132100c03d8047088a3b0c9649261019d02662f5804f00760f4c1fd8ecb0132013c068c10b007502662e080f5087e1d240998443017a00bc022821f1d6e3b0404c938f1022483c259923d11523b9430d85db0e663bb43ba80d0819f0414759407b9db23b3c2f5817d07a61d2407a8137026604e4201838f008e111401680bf009a087c1188eb71d8200fc7844079809e01ec1ff84010e92033c03c934b0bf603d431e804f07fe3b2c01d83d30e9204cc09c810701fe08c40228105016d041e01d85d30eae18ac1008231299d033e027807b07fe3b2c2008ecf00760f4c07a87490a5e149444588a5019e03fc23586a51dda1fd427187dc81ff3b1c76080431dca4eec408923d262e) (ReplayFast.packedGroup 6 0x4d52342c67f0d0a16e2166c8e11ada1d7c1af813123aa238440d82cd01861c0c106825a86bb0d74941c2871f454a061488894859b0d842b18789059a051a793c7671e4d49ee02282bea4eb0d74939c27f186149ae6558c6d0de632ba92fc25b04aa181c0e9480d86961b4c406524d8a9249327f6c553026650fc7f6863d0181495e369879d13e5493e2a88349290918ce35286330dbd492643f84cca48312a4298523f86923fda91ac5692261489e238846f08264fea1b9c373295d238e90588e30571487646987729fb323847ec521b86ea510a905c2b90bc60af28f2c6eb09bd478e21285110969475e4708788a3a71c4416f51518a92111a268c6f7093a049426850f58c161ca2833c29119a50d761ae90670f47065415f435d86ba0d1c833819522a2397c3ba86630cb21d8c87a813322321b6c36686d30f460a1c0778a9d15323a4473d8e550b72120c45e81bf1d2a080c37986210bfa126c8dc51a98ae647a288dc5fb223545463d1913d850e3c2287ad067032a43d415f50fb8dee12743eec5610fb943d607787a302e20a1c1ae8a99153a419c0ca90f50cb252341398e07037e0ddc8fe85fb040543d68338195068e0ae42c890669e5b19ec796506d8da60afa835c72f00264b2a833c7a31b270a1c6c94fff86460ad411a4fed8ec6173406085730c063ffa662cfe904691e8e1ae87a3068e33141c18d9d832a3fa40ca83470b220ae2662c195068e419a579c347033e410a3d1c35d068e1e8c1b583830f421d8c7cb821502ae3fb414289e713c6367466290510782096c303867f291a0af415f832503422bca7f6c347033e500c7ca4f858c0e1a223d1c15706ba0d1c3d1836f1efb1e841c14f4f8ade1e643cb867b1dfd3cb6340948c8f471e8c674826b19891e8e142913d1a750d763d1831b068e50a414387a306ba0dac6c94f2b83ee07ec0f091509adb19c4a27435d8f460c6c1a39429050e1e8c1ae836f1ada0a1c3d1835d06de3e121aec28706ba381c3d1831b068e0ae40ca8f2a86bb1e8c18d834728521e8c1b68369050a0d7276cc2731c41364e1428d6c8f473b641438d9315322a7487a8fed0eca1e8c0e3906a8f4743d47f68687050e1e8c87a8d931db23fb410a825b1e5a341c72a835f1e9e3a242b0906c9e5b1d9454c8a9d026a3cb48ef81bd1efa31f27f6cd93050e3a547f68d070ac60d9c76c8a9d21ea08543d1834701de1fa4836825b0c0e19fc579859f034208d40e782bea0db341c54c8a9d0186018c07281491002476463e8fad1cf614fc327876d0d6643ea7f6c85521e93d3e7a7856b0f6e517a76cc2871b2643d48fe906d1a0e1a1c76c4fad868e3cea76cd0511d29387e86e81ef2145364e8e990f51b260d1c0df8383037605f470f8347070605844be8215032a08d4323803b23d61ebc3b2868710663e5c8ef84e9052a3e5410585db0dbe46a43144d93a3a643d47d681c71b260d1c1c1817d0f5e1d94835828513cd1f663ec94d91db13eb68e990f51b260d1c1c182150f5e3ade34388330c1614ba579caf32569364e87a91d302fa05846c981c71d6e1da42d7906a9d6f0a4416f897d1d6d364e87a816123a608546c9825b0c0e074c077821523c60d1c33f8f15052a3eb26c9c34707061e940ab80c309e20a146ce8cc51aba364c37f93f09e5b04d410a87651fda446479683a6a1930f5c86451d3a83e0d1c87a838320da47f48e991d6a3c7004c00e8347034208d411986610171475e34387aea0a30d9c82851d3868e0e0c88487a523a60a146ce51d3850a33146ae835f20a1442614882daa0db43d410a906ca1c7442407b90e29efb0c8c1498f7ca3873bbc07b8f42a333234c470888aa1eb0a1c87a8f08a24f3dd49a450f5868e449c87a819526ea06541a38383057206541058601245a46640118323052a16448f585d3299202d415f8753279204643d782d92353138c3965199832a0d1c07782b90026007419182950b2247ac2e980b90cb63c528c0cec903f23b6a8b2c5150a3211d289ed06f1b3944c62068474a25714b423a5127a83e43d288dc5fd0f35441e044872f047143ee1a382bf057a067c7a250f584e60a1469d50eb878e437e2b4846a9d8f15347634eb785223ada853cff520c207f4777509b8c5623542fe8794a0e717f439443f38ade11041f987989fbb15841b3888b024a3f72837c36320a90d7669d8d5d198a36741ae90549f83455485781f122613ade7e08eb6a0db03ac12a506b81de44647cb813900760244016864701663c02828c21504aa47f4061867120a2206a3d1c7a3050a366a831c1a1092d1e8e83587a30f5e387e0ca906295e71d9c79f47a3a0d606541438e9315ee2bcc1a3876506de1e8c100820b0c02387c10a8f97046a47ac32385d3007618a480d8f3f09d2196c7ca84fb02313df68f5809f1ef9387e1398e1ea0d706541438e93068e0e0c833c31b0571418e1058753057d415633b8f2320a3474ca27501b86f2406a826c55f1ba5410e0578232a07f153409f502b85223f0488c876720553dce2b9837b1ee540ee19b8770a06f1c8c3cd502d866a30c2815c29122320dc43b48ec0a04f281415f4ebd868e3af415c5023832a08da80fc79d2441406e341867d1e7d403e36a900b833a0afa803c40d089e3b8442c5003843a3d2a322c4130cf6191268cc14f1a313ffe8f487be9ff7))) (q (ReplayFast.packedGroup 6 0xf22a74c55d0a19539e1aa82d2a9cb099459854e38ffa0522a70c363296d537e4d4898f287a26f266dcccf05de336aa6cd4d91a45383e24384811c1d53766de8db7088636eaa6dc4811ae909de5ba8d3504ee3692a6cc26104ca2d22751c5390a6e14d475154838aba0d64a4154d78a4e11d2a6ac2bd0d4a3dee9058f7aa9a721cc2bf54cda99a2d6413a8b449a3b09ec13782811a3953462ac84cca99f35c419e8d22a99b098c1348b42a99716cc2d4872ca98f09ac1308b5ea97f35bc6b493c71ae152f647091d5042a0dc47e65259881a02b42489258a97716cc2d086e4a70f11042b793870cae49ba9c3c781270e0c443cb54b9940a5114374844aa96b152c93e877ea9670d141c154b190620b4aa57c1bb01c209528fcd1f90ee544f60e382e08963174c2ed875a825704ac2589221227a0d0ca56c36f070552ae1b78f6ea9531a0c3964ef9806e3be2a4dc24b05ad202e03b880b251949ce939949b0b7152860dd913b0bd1410e0cb9042a93f0dec099876506a247cc7f6509b8bb2426aa4ec025003e03b2a4dcf15005203b2a4cc29d065d525e32f86cf0ef9521e2b5945ea8df066c10054678d5a0a72a29c28d05ab0d7c16a4f3b8dae0af26c9c34d1e7512c62588d9302c204ae142812a9e470d94791531786e24c5aa24d1bb288a1df2a21c1c905c150c61a28369275550961a2807a8963075c2585413826606c29f4c3cd00d112c614384b0a53b0cdc3b952838a9a4d02871c4a902220c9c2984e918c124a72703c49d073212d254cc35f06ce39aa107c20f06720c3a258c12b06ba504c4f9943f0bb650949f48e951c762a7454c8d0706ce50c4748906f1c0e4a0c9ec8e5527160a3437993f10f12030c473883105a6438c0d786a509620962a18ca99153a50fc4f985db0d8e3c2494186590b72187c0df8208a85f030c23752f78ad24bdc7585425829e04aaa09c12b06ba053c9f48e951c763a4c683906f0ac6381c94193d91caa3f74744941311a623848e384f11d21504e1a6833b1d863cec73d51f7818647da9f4c16102550fd61a783f4825704ac07793e902e14f760cb93dca8230d3c363877ea81319c49eb5403869e0cbaa00c45f22154fee2ef8664a4e7009c01080ec90570dd42b793df0cf61e6a0c1c6f70e8104be32c865f1dfd04ae095812f25ba49cc097812b27d230641b7834106ba4e349fb8c5b195632b46368bff0d720a34175835f27f60cec41588d30566060c3b753fb905e20cc34386eb282647f29fbc68727ad4fa6939812f1eba04aa9f2c7a127c70d041c153df8ade16e477f86810f354f760598232a71b0dbc3d28382825704ac65746af8d5e12a414e412b82563062935c2e72621475e1a78663261244fa7d2c6f323ad04ae935812b1f494e2e9c58e3b271a38b29c5d3dd271a4e2a9eece9105d639529edc29905b94f660dd837120a144ce28a9132a7af06ec1b891fc9de70d6c77953d5a7a204040819086a207440c07b90d6a7a343c407e90d6a79f0a1c54e53cb850e2a62095c85502554ebe3b3829b065d4b460128017017149ae095927306ba0dac0ab93af18b62ffc655935f06ce4144636926b035e0a3417592d10f114f168ea88e11f994ebe1a0836b06ba4eac62d8bff195a4d7c19d8c6d059a234c51c84fd1935487e192921e8307191c0c18e5e9db319c43c3412b9db24ebc0958c46a77f0ccc9d1412f84e6311a095d06f17fd0026097800902554ef6368913ea7730cec76153b7832e082a9dac17b02fa080a9a4c45f26914ec628289d0a75f055c89e407b8a9601ea9d5c7a907054ea60cb80b3046d4e9614b82dea7470d6c9d0c2f506fd4e3e42188e1280d0836379820ca71b0b9c1778e4aa7170bd4733483fa3aa238440d944f018620fa9c3c3b526fb153c9be51f78dd619c48fb483f8ce2097a106c36105d60a3409885630f124fc441f88e701860834418941304a94e0e0d89488a6fb1974367877aa06f0dd481b47818a9e1e043bf86570cba4df2467c6cb0ade233a9c0c5ff0b714dbe2fe82e0a6cb06ec8fb53638c4e08229afc37103764d7c40288e90f12513c375867128c54d7e40d80c326bb4d4c2f4535b86ea1c449aac7a50f2d3ddea3288950f1a3dda7dac3751f694d4e1918894a6a30a5c44a534f8dd6504a9a3c7a524414b4e1b086ff25a6222a99cc1c704a94cce14b832ea66308548f88235265701142ec81aaa64f0a5ca04532581864c6e343942ea62f47544708fd906463f32989c5d9046d4c461aa837e9f9b0d9c7e64ecb86be3b2a401c049270d0b56092856105aa200c0a3530d8baa1b82985c36b07054c2611c8235008a4e72981c027003202e2896d12d26064c1e0f781ed216d4c0e0f5912ca603011415c51d7a3ae210a781c67d1e054bee37993b0a5ef11d4979c3c709351fd634287f48c7f18fc23a52e586960af2970c34b29a54b763d09220a5af00a400d80b6a58f158c1b38146a5870d2c36e854b0f05216e1b3885a90370d9c40d52bf8a92113c29384c489bb1a1c26e52bd83ce42ba95dc21b01424b3a95bc5d90baa0afa958c67101860962957d45304b116b62d685a50e5949d62ed866686bb49d41ae52a98c161cb2779cef30f154a9e0bf817d04ad49d60b09274a51715ac3cd52878692238c81f41a98572482c0d452858bbe199a36ac2910daa1b247604d6d8ed2) (q (ReplayFast.packedGroup 6 0xc9c19082db112e29bc54195c32b8b3bac81783d92021570e3b28a7b05920b447b64a839d8a3eec1ec8fb6912f0e44193832105b6075c1e988971fa63f5c29185290722137c3b2907f059229ee5418a750de229ea7e9c7631f031d942c687ae912f3ecc7b68fdf112e3fca537c5230a520e4426f832706420b6c3b28a6f156a2af437f8ff31fa60b1c7c055c18ece1d942fe87510e5156fe34c9004ab7b09146fb55bb9fea1ce483f55b78d26410251bc7690ece05ecad985b92002178c51b9056ab671da43b3817b071e17942dc4e918ed20cac19087651d221a4c7f7869d0c0a1a249188fe29d230e443b4852d0ece0cb4291851b02f656cc74885b90bce1814adb95b98d264022adbc5c10d26186c39c9076ab6b1a4c83255b38bbe178cad985ed0d323f1aad9c699263e41a2ad8d02120020f6476d55af8b8216fc80655ad88fe193c48e55ab8bf6181c10255a98bda186aad3c05f09960f12361c2ad0d854c46412842b2621552e1ad85392a95569633b87ecab43122c06495a0ab470cf4328891ca0371d9480d55a18aba14e41e4559f8aba2472a82c3712a0956761779310a6ab0dbc9aa5247881a491a405c22503da202aacdc287170556661438b72a1470c9418f82da9f830a1c5ad41db9f8207940ed90a2ab2f02ac225419380a6078403a40438086064a8a9c549089d44de2ad93f5286544be188831313a20b6a85cc55d0afa49a43c450ada25e427c85c81db215944be89b81f103ca44ba89bd13703ba454a2f8c55b0be12eee242848b1775563e0ea91b7055645eaaa5c337104a4294447889923b21f4481d873706fd2326464903a8feb0a543fa48cf8da6556a284c509162a233c42a954384e22c3a467c509162a552caa188cf227e565a9c3c79d270d233e2848b1516120d64ac785351636552c36e86d116222c8419982f52b320dfa284c535163623bc479954b2a8614cc1a2958d0a122c943d09457119e1dfa284c5351636139caa58535163650945908b1d0de21424acd8dd30f122c3c42a8b08ab37563cac95599a9a6211aacbc27d161950963d494248f2b0de43ca54b9a97206140ea5595a89e564e934857eab231a042b7846aab1f14d458d84fb090a2c5a207c657081d563632e86d90f05562e1b39406ab130ccc9d055878ab215ea7f6c365214913461a88fec83eb158426841b583ea06d2a4bc34f292d05161af8144a5b31d1c96c4ed3843a3b4a6f5c3491bd5400e33f9002a54f0ca401d8647062e08e23e4c3670f9113a695384e8a8ff158ca3f522f8c3e48ba48ec53912394e9e1ad93a6a75f04dc9d7540b8ab6502c2bd558598e2522c65a5583867a1dc2ac0c539130955fe2ad855d199555f6a1e8c26aaf733ec4458d0caaf32ad45378abd1fba2692abbc50509e20f42abacdcf291636caab9c8e123811aae2fe86aa9a2f156c2ae85591a2d55c6291846caadf130c15e54e181925382ab6c55b0aba2d02382c55d06ce1c12ab5cdf11c1a3f7470255698ad211d27cdc0c91f35420e07b80f301f6420a840c10302024202a6bc51f29ad48ae915857caacf18342dc55659b663f746e35563820203ec08190809e1b111478655618a6e14d46c050b3a1620f5c859555f83f607dc8b8d16b07b245c278fcf1f076555762cd83d0aab70d2c3c153f5a7ea23a22f8c5f10af9502ea05888caab3156ca195557804a005c05d553f82f654faaaac5530f05554e1ad87ecaaa349ec965554f8a4614b4235554d8a7214dc6c4554b8a722c8aaa4c323052214baaa3c349207d55161b38d40aa8714dc58c5181a30207dc0fd8fe6aa831ca426f553f82fe08d2a9ec5370a6a39daa9dc5370a6a384aa9ccb3329062eaaa9bc0551be554d6323803aaa3312a4a8c55338a6e14d45e1553186ce52daa6dc5370a6a0a046c046ab8d56137a5a6cb4d29b62d2aa97d1410762178415f552d8baa176415d552b8a6a522aa94c5390a6a3a12745c6f30dfe3a2aa93c36906d6450aa92c5370a6a323a78fc0491e3d548e3798c6a9fff0d1c7ff55218a6e14d4560551f86460ae2a8ed48b162553de1a5948d0f0542ae28a94f6a14b156c3824f2b9e5642ac0f181f9214942ae79590ab03be42da160c31b058154460bd9510814f029c016551b85220dd416d551985260442a8bc5390a6e325a7c4c0631f11545629c85371795005600a801301d912fe26084be84d75454a8b828104d637faa8bcbab04d22ddaa8acb4b1a6e09bc6b24f1d868e3c72a67c5390a6a327aa5fd4cf297d544e72c8ecb1d1954460be8200aa1f098c5f64f898ade3e249b983750f3517762ee83b09e1b1774786550d86ea1c6c9ed550b8aba488aa84c335066e30d2a83c125290148ae9158146a9031574a408146aa0b3bfc3cd533d8eca0a4499e4b4d890e11e45a64f1f868e011c78f4d1da9da347224bc1a10baa125aa81c3d10b4e12aaa80c5df057d53fe03191089a1f14e429b8d0ea9fb14e481d54fb9d962e62a72c5390a6e39fa7a2c349026647cc7a2832ea9b315742be54c7850234fa68eccd129ca338213bcd1d04ee531ca6c54cd86361e6a68ecd1d299953e62d3859b0dbd53de28c846aa9eb18643a254f386be37c2a78d4f329e209bc1408cb8a9e72cac5988269164d53c6670826b197953be221833723d953b6a768ccd04de2ca2a76c26304f62caaa75c55d06b2) (ReplayFast.packedGroup 6 0xeec01885d925d244aa2f6c0310bda100431845ed8eb23bba03bc3d30bda1cc48a080771d7e29bc4514f358ed21d8c3324ebf9d7e0f741ec8ffc9d7f3b5c1ea8ecc80ef0f4c398914100ee17b47688ff907c64074732d03514df162453747318bda01dc1e9873110b223442c595a714df1d8c3b288b091a300c4296851b0892165422348b18eb21eba398c5ed07a600c431885ed0062146c294873110064a22398c319064e3cea2f6c73100ee0f4c0188319064e17b4ad8473180ee0f4c0188691100621643488319064e55ba348ca6f1da20f5c7664599a54a3b5c1ef901c82eb40041ea903880ef05d403b80ff0b3240042f9c0ff0062571c502459980ee0f4c1f3803106320c9c2cc85ed9ee2200a2ccc5f31ff90346ad7900501a240621f7c2c91abd05d603b8ecd2b66181477183d301fe3b6c3488ed7006228142f2832b06320fbc9e6823880ef05ec3b38769072205d42dc860500ee0f943498ee280f33b8c762832b0642095c0f1807882eb01dc1f083e507a63b5c2f185df0b820e1c190832708b61cc402680671d7e3b1476f8ee71d6a17b422c8ee30c6e09240ba8eeb05b601d20bac1750d460b442cc8897903e06e2398c59b07a2131c22c845b0bc6177c2e083871dbe3b9c75a8ee309b63afc77580570e6a1a8c00682cb1d9101de07f80771db503fe0bd85d9270101de1f1803700ee40e203cc2451a6501de1e98fe700621d9c19087630eca0c9c7bc805100b23f0c16d81e5058e358c03a905b104e207417180711ed601dc39987370de2415c6ad85e309ce1b7a03bc1e50ec600c46b08d5f116213f414f8d59273a1afc82b40758ece1d94304873080b34dac8ff89d080630cac1908327112e07fc03a83d3006218344e895b300ee01e476d83e300b240e203cc3d313a20cac190832707ca0f8402c8ed680ef0f4c4e8832b06420c9c766900107ce3ff402cd23109b603fa018c0750062225c0ff8ed120420f9c1f2901d00b23fe203ac07700f200c403a901d112e07fc81087690ece1d8c34c8693204a40a42ef866529921244246892080ef01e40188075203a225c0ff902100ee1da43b180fd1e0a1a6481285df087e199203ac07900ee225c0ff817b10a6177c4688074946f014454148d191a203dc34c8e6491a340e407b8f3880eb05ec44b88530bbe01e40ff8f7f1e6a075c44b81ff00ee23443068391006e3de402880750fae485451b8f569eff40e434c903c9e6b1a6479a48d191a200c444b81ff02f63fe480088530bbe56fa468c031112e07fc3b4876702f60e3c2f292b510a640a434990209177415c800905b1eae218635186c290a71da43b383912acd01e634d869d0062225c0ff87672042413c34a83910bbe532482940778062225c0ff87690ece05ec76d8ed1072218342dc85df0d323b7a018c077112e07fc0188edb0bd63b240eb876500f23b5c429886111561a6498f8edf1dce0344777485380623afc03b889703fe00c476d805f095d01e644b81ff00621a7476d405986320c9c1fd805880ef225c0ff80311db60eec18c832707a60f5c9528ecd1dae016602c885880630eec44b81ff06320c9c03c803107a60f74ad888592072016626182bd00b100c644b81ff00f201543b4876710a60e3c2f292b520a622ec43187df00ee00c478593c12b8922ee42995b30bce4da2429c89703fe01e402a9001006e01dc3ea88532526015445d85f52b7a416a03bc1d700ed214e02a87d52526214c99a905a90a7015497584c70e012056429807680f3225c0eb87690ece17ac1ef88d1071e1794ad992b50c163dfc40a931f00f21ce4987907a80f31da43b1931d0d3a1a4c820807920c93dfe44b88d10ed21d9c2f2838f256a1a4c7f748d19efe075c98c95c30b8200dc46887331fa641f2ae1c5c1006e01540eb87670ec6178c54188d10fae1ccc90a86df095a498298cc3df0bd601540eb88bb10c61f7c03b80331e993dfe0eb83df0bd6015498c8f7ea5d71d9c3b295b89eff16fc2f592eb263e1ccc7bf55b98c161c9aa61c7690ec61a7434c8ed700f23b7a930c5c107ca0e8a79ac4592b6917ce22c95b880b3248c024832b0632530a001c05324c2408422c845b20a63cd42f982fd01ee207402c82e3000549869bf92612b86414aa61d3c1298608e2ae3d5b30c0a414cae38f0b04621a3c82755c7ab661814829832b0632023c11c83ef2b8b1a5481c55c388be3cd2adec74f20c139c67218e4d1c660bac73855a7914640d29c0c7690ece0e449c0481587be015440a530f8bca1d9c3b184c30dbe1d5483f508f8bfe08227bfcfd31fe93dc6ab788589ed7011478580f11e73116c79a4e65a07a116c79c4a8387ca4c3a398c4db0e6129be1ef83e51ff1225e193832105b6075c29185290412570444b85e70c3e17ec2ff84df14de3f4c83f4a6fa11e0c8419382db14de2a0c195832104ae1d947dd902905923dc2541c32b0642095c3b28f7f1ed63f2c16584cb150619dc7324f7f8eca1b04164881d10c2569c7bf8f71848a2a0e6fc8df70de237f2537c32b0642095c19382db1f663db47ef8fef05a2132cade48a3a0320f64777489782f60c9c19082db04121764ae087690ece148c29495b30b720e4426f88970eae1d643138a6f1506571481a95c307b23dc47ed900d0996228aae1cec91d7e0b242658a74912f148c294839109be)))) (q (q (ReplayFast.packedGroup 6 0x1dc01887690ece05ec1c880ff09c2400482785950bbe3c2c42985b9007a3f0c2f3860520a6091476d81e101fa014c9d644e188b200c4195832109c2093c28dc1e30a35138603b817b09c256d42ef88531d211386453884902f61a4c83285df10a63f2c51a845b1e790e9601883a386560c84127d2310ff501063b4876311a2093c000901d01fe17b2000c0010776553c1d1800100820eec018852d0a4611b48e68fbf03be3f8a1d1c3a30082000446883bb00621da429687670a461d940bd83a509c217642fd85b900364e5479a868908da473407585c71f8e077c7f545c786421d9420d8ad120a226a2270c00111a20f0c27085bd8d36413a270c001074a0eec02d804100624734270851b83f63b12270c1e300810e8e1d183a587760004aa743a3874600c48e68fb70082078476643a380020eec02dc52d2ae1010602d804100020e8a02dc041000223443b487630bb2016c332900487473ff434e900081334734236405b8002010434d8ffc80830004468838900ee00c43b487670ec61d940bd805b008202642e383a30bb20e9420d8d751b12277c4ee8d8b252a16e442685e70c3a17ec2fe8d870d1a192483b86ed0f750e961d185d90132171c02d80410002234403b803102f6138428d84ad074a215c3ef93431dad146e3b387630eae1b7a270c7690ece146c3b18529098a41142fa84b30c36193c6c743a38132016c00088d10062146c3b185290746178c26284e10d2e411425985bc89c340e482b841b096636021d1c0990b8e016c020800111a20e2403b80310ed21d9c3b1876502f60e8c81c841b1b12277c4ee8d8b252a19242dc884d0d1a179c42490530f764ad43018fc320b61bec93243a38d32026600088d10ed21d8c04c824fa7f640f2068c6df0eaa412a04cc05b0002234412784e10d3a02641d185cb09660f0c068904e813300c420e8d810966026482b44e18ece1d8c2f186df0e661d543ab90611c5641c401885951e35093e00088d100ee00c428d8529098a1a742708815049e35d427c8d86849f148c29683bb08d6148c296803100ee0eec270881508da473412784f909ea2142127c03106421d94193824f1b2a367c37586ff05ba357a270c4e309c235d4428c47f1af120562f183bb00621da429687670a460c843b28327049e1bac40a89e11b2e1bcc6ad82dd256a11aa40ac6eb0ed21d9c1908765064e1bc437b89f11ac60b743f1d2b52a9d093e2f187690ec619943b2904f260a093a350c69d209d0e8e01890690b2a3c5a068c077006203442ca8edf00aa00dc1d181031a4d186e6c489df1b0216e435b861d1b0d17d63b18d771afa1adc6bd8759209517b634c90388b7b363c3278d8087871da43b193fa81a317643b487630cca3c3a04ccff10062277c3b4876706420c9c0bd85d90b7218042fe82dd1f9e41ec1648d5680b7016c0008f530786234403b80310a3614a426285e301a202647ab43c38062106c20e8f5b0b2a3bd2068c7570eca35d46c38d8b09c6360c98286f11ec502663b487630d2e19947ad405b800223447a9805b0ece1d8c04c86df0eaa3d9204cc0011ea60eec03b80310ed21d9c18c8763064e05ec7b082bd0bea06ac00d80450b723aec2018ef50d4217ec7af405b80620c6428d8763064e14a42ef85e324163d6c7b084c5083636046c486bf1a91000604c800100ee016c0688eef1fea17ac98f88a725260f0c80c40d180b617b4853405b8132016c2c483f10e661d3c80880d12a6e3baa1f8c7630eca1eba068cff303fa3baa04cc05b0bda416cade805b0bda416c80087670eca02642cd8727098e3de476d805f00ee00dc8c088148133016c2f6905b00023f9c80086b300621da43b383190a360c9c294817b057a13147ab81ab055a12cc00d8d4b0b723b6c30581e51f85000600085ed1d7e415a000c765000217042de80d08003026445488a71156485494982e30002403477383c38bd63492000d29300b601dc1e180011e9a3b3402a83f08003178c03b87670ec6186c36f84ad074a0004257461b8eaa1d2c83f40998bd601dc3b387630fc6178c1e1861b0e66026436f84ad20323d9402083a510ae1f7c777805515050f0e2f185eb00b601dc3b3876310a23fcc7ed8f490e96010436f84ad074a213494988bb25d63db4263805f078522ee7d981e91d9121460fe81e71d8a178c3b387631dd61d2c36f84e725d51f8e03b8ff103f2186c399809920f917d66be8d770d7e351a02dc8bb0fc602643998b4b1e7217d42f68077006256bc463805b20123b347ed91cd03fa186c453929310a1016e0188df3239a016a6f9cee31fde01540fe8df2918f1f8c5a595af01321ccc79c85ed00ee3ad47b58fef118e3f2a7b5c45f00b7016c8c08df29d6b3edc7ed88c780c2231a428c077095e016e02a805b1d691f8e79c85ed20c241e480c87e30d3241c23f1c5c100ee00c43b487630b2a177c33292851e36106410f803d252a21443f18db108be3d0a79cc69311771bac2f6807720c202645a5873311763f9a75fd06116971d5404cc7630eca02622f6c4010bd9209e0f288268e6324ec32789268bdb1cc42f680310bb24ba403b832b06421d948a3825716963afc1428b769d7f1d9433b828517812d2e6bf86771a6d17b639880310bb24ba42f6807700620cac190914704ae3f2c0f08b4b04e634da398c1090a46) (q (ReplayFast.packedGroup 6 0x362454e84f102d2257c5748a970f3a09c49108a4292bf141454e8d8902d2257c55d901f1b15257e54e815512861564515897d1b1212142bc888d23aa3b2c4af89851b1f1e747da4d8b950e09c451d4d8994562a742788d8b02d2259c4bc8971066e36226c5c15f153936262ac95ac91a314e42ae87cb0b5e16843b586650a720cdc3b98ec304e2200c51e834d11a128ae54e815f02aa14145158bbb890a25b2515c4fd19c62a742788391072615bc248846b08da1a1c0618bbb0ab215e444691d512863b2c0a4836306b228ac9ad8a32977726c4521855d06c60f2254ec50509fa13c43b285750ade2bec54e8d27093626d467189790ab22eec2bc4ce38a6a25d25ddc7650ade26d444691d519c63b2c5dd88f29a4f15bc1c88023072600a494f846a99c71d944da8942977722348ea856f17763e344ce935b04de268a5ddcbbb0e9e1c449108a2a977715bc4199355050e28ca54ec50515f60e9c54e8bbb08be053c5784bbb81821d3c7834afb891612144904af788fe2eea578c96d14f30e441c78a79231e0f5c563c3df21812a763ac87510b9929e61c8838f230e19048cf4a478af221c64388892942b15bc4da442b88560dfa508c7650c8e00ec3fc49e78ad60e441ca8ce2917704d445d49db8a7214dc56649b5826615448f4497d8a6e25c2499c6d30f5227ca468c0a923e122ee3b291a88fab1aec8f3476f8eca1fe220fcd2722e242da0d5c0ab089103764be80dd02c22a7206ec97d01ba0ccc45d40dd81ba057c4be40dd9266037413f8a1481bb24cc095841f053e25f409985a10056006c2d9834d01ba1dbc3d287a915f62bdc0a98381136a41bc5238215278a234c7618ac7016a08cc00081ab065e4f6414e476fa79e24ca06ec41f15e21dbc4ed8a9d05ea03723b7caf11266107c4be8393071e210c42291d511c247644f38a9d14222bdc35c884b0ede14cc32388d10fa928464be89330256296c3d0855715f6374c523821506d63f340a989b493cf04ac4be837d0f6e29842b78a5a81bb16bc2d485a10b6609c4ace837f294e291c53c8353136a0a1c141827d1266279c50880dd03764a8a6c1c2911a9535e68ee94a69aef1544055813e95070d6c5414d7586a204fa6a5c6d325c93526148837523a5349e85983df07ca459a564c38f072a1b74560c54b09892a0e199938f274529863da812a94bb0e4c1c78663015a482252dc7630266154c8f448dda33612cc88a466d925628fc1378a90883b25c44c285af0b42006c1c78029017e19b44a7943d0caa23748cd90f710e610742bf4a3585220da416d4a078916249a4f8c3652815277e1ad90a493bb122c2be49db82c225f2486c33f2959234605a844e918f223c8ec8a389177057c20f48ab890215f2454c8f9289e24fa453cab10b5e16841c983951576199432780f520e214c242bc02300364b2403945478266151c1e1485195a250f4511484d821601ca40ac54712d9202e3278ac89007193c3288a068fc70dac95147e186d647f23efc56b0a611f56563864f15ed1eee25982b114b91bee0b4849a82f30e441c781788bcb1214245896d0bca23ca34ec55d06be48aa34bcac10d6e2b22346c543291d1a2e2b28f188c9319241c88393072a17b42c685830b0e0f5481890350a6119261c7858d0b06161c80c901523d119061f290c88c6b06541a3951f23d518761f390be8c370a441a3942882f345cc8b683d722fd05de0bb8179061d17d61b195a08be72434513826f14b517b62c5858d0b06161c824904b23d1179624980de8b97223c2bf45c9a9a623722e3c8710845037e1c883930ae2037c23644e189f62b0220fc93306ba29821fdc47f15610f0e3b2856723d10e962e4880a849f18f4320825a848b166c2d286688327014401a94c081ff3c3409f40d18dba507204cc33d0ca214e43b940798c2e184c66340778e764532018c0311b32185c74e40318c2a184c6bc400386ba2d4a000c0310002200c18c832700060fec7b84003800601e403b904480f3000c00085e50ece1d8c26180d080ef000401888030632010619393f8807b3bac16480788007000c00095b30d3a17cc81085fb0d2a40a2001c3bb08ee1da4000838f0ece17943f180012b66179400194c30d2a3b6c2fd8ee280071a6c03b803102061a7434a804120ca3f2c0018595083e00f2020c0012b6601dc01885fb209e3f0c2ca841f1e1500f69bf8f12800707847e5400180021a6c0014001807a000407f8041209d00060c9800308ee2344000807700623fe412290210806026481285951e0a10740fd8d74813300047fc82452042000c23b81930806234403b80310a5a148c20d8d7503d23eec04c868b2051091600080030062176401e90250d1a40a446a87592069064e000819301fe000c23b88d10d360f0c81241939db6010634e8002807b000c23b88d10785000e000803d00063b6c07f8ed0800700f40208001000640840008e64800703fc01e804100ee00c419583210326093c0018fc2832703fc0f083a51f8500f60208699000209147fc90251da200c42ca8f05007a138481085df00ee1d9c0fd80fd0d2640a41e185c708323eec31a92ad0325171ea64848d13b5138601885951e0a177c03b87690ec63cd420c9285043e3b442708fbb091a451a270c0fd03c2014c0c987d70faa1f844248db105fa3cbc22f9028848b) (ReplayFast.packedGroup 6 0x23a4439850509fa2bec93c892a82eb15c42d485a107220e3c114893f11f224dca27856311ce23a49068873049a03742b2854309d613dc280892f125618a449086f1093a041c30984cd02ea47a2126c57f0af62bec29a84fb125508a62b8839107260e3c07088d708da11242b280ab01ba26244a18367289e502c4748ce310e613ec5dd857e80b716a42d78689027a0e441c9845d00b6159423680e10452140428183bd0b5e1684332824d124e24dc398847b0c2646aa1decab11242120c2f6424d891229e2114c5a90b4208a41e985030c5108a62c6822909fe205445342298b4216a42808628837329ec37986f715d90186000823480b7117409e85a90b5e1a24338885100b622c406e89db0ae216a41c885b300c2281c8d1857f111a3a448ea88e103662af4501850509de1c9c4e441b386d64f8a030c57107220e4c070846d0aae15a406e81b30371016e22e80dd13b616a42d78689027a15c433883910726016c50380e108da155c2b48061037205940f3c9431312078e1b3940a837303744ed857b14de223437588e10f0e2abc583898911a227020d9c36b070605941a0841c80c304f41c983910b5e16a434480e108da155c292852308ba03744ed85a10cca15c4338802b0046006c2d987b30f5e1d3c1b58061049a1b0c2bd406193b61f8c748857a80b7214422e85af0b4219942d48689027a08fc1c881b90e660ef43d9874f0eaa016c0d9915b235a467c8ba85f900c2484c164889710c506ce11f8391071e08a40f19187234245bc8ac85c10592079cad492ab0365016e2d485af0d120dac22e80dd13b61684332813d0ae219c41c8802b0046006c1c985b304a20934236805b0a4a155c2bb86c39d220d0411a832f27120654a50829c83c7078c1c7915f229e455c8ae86a30d8644321ded1af0d3246ca0f1c23f03c506e6428845d0b5e168433285a90d1204f41c887af234646bc8d985eb101606e456091b883c7078c06741b98722468c11f85a9072616cc3938729098e15a416283bd08da448c431825100be207c0dc916095831ce48bd480b90162bfa428c0dd090a214409e8a7890a30f4c09e85a90b420e441c786290eb2464c8d183d921ad11762d485af0d1204f433888510aae15a42b2845d15823ad406e84850ae229e43ab87510eb229bc4f9897c9d6b16a44288565158211741e9813d0b420e3c3da862914f22b46a3a9472958311741e985af0b5221442b280dd027a1a242d08ad10f5218a40b48a0714f111762d785a910a2159406e85690aae1454344813d0ae219c4560816102d21172560c0dd15821ed475a815f0a0a281c558853715793ad606e897d0a0a0fec55e4ac18b5e16845688ac11d6a0d3c1a8866912fa1dec3a58a6e9d6b1dfc03d874b2a4229ba568c36b29652b062d485b30e4e29bc29b853509c22ac2537c3910af622348ea88e114062b444e4847f2345280ea05944f1dc527265578ad113822bb42c0847f099646e242bc34b287521463b185a90b5e1a2409e85710ce20e441c9846d14b6038442b91e90a8a037422eca0701ba21440b8413d8b163b5c22e8a03027a0f4c24d89b501ba11dc3388391072615fc44688e11312156ca3f878b06a64d244a1413d94063b5c22e813d093626d44b6413d940616bc2d4845d0d1219c424689c9027912fe1c9838f072a12fc56049c9891a037423b85af0b4215fc446888f11c247644e4866514de04cc0a9834323d23a4409d91f094df26242ad878b12e226141818ec29393037452d885182ae27244c4413d9406037476b845d08ee16a42d786890ce215fc446888f11c2476409e8a5b02e20ddc9a4413d81ba2a7423b85af0b4219947668ebb026647a409d813d23e22144401855b0f160c0c3b94a0381ba3b5c22e84770b5216bc34486710b421d8c18c832b000229bc3d98ee71d9a280c54e86651d7d29be06e8391071e3bd4537869101ba3bd45378eb50936280c4b64eb5800211dc246918104163ad44a44ef58ec616bc2d081611dce25b4246866515761072773c391206a0e3c4514eb58ec616bc2d086651d691a4634895b09daf11743388ed69dc70d6c4d14abd957a554c5434edf89be141a76bc491092a11dc0b480dd1dae2a7654e876313b53b5e06e857f111e476476b8aaf15a23b7c6cb8b069dbf296c4c44ed781ba15fc446839107261fb4a3f835b02aa268a768c287127d3b364b684931f913afe8388ebb046a200a75dcaa92aa62c1a75ac9db02a62aec748857d1d3b156c2ae89c09d23223444788e123b2537ca278851160d2aee000832b063208d2501ca5b08ee12344da8abb157a0c6419580010ab6568c50180b50465293e5748f8d149d399606e895f0f1e296c3db4e2b868a3df26f9c393071e154405a84489b17364c0b8457187220e4c2b880eb08d9275e2a78666939325f43f68367128506ae2a881aa83a316a401189c9245a50ac0e849c992be16a42d0941f0c563cac4eb82711391274e1c8838f0926100a3ddc391072a137a0bcc5af0b4219a4015895f29761d942d9838f053a0cbc10a822d02f2464c88891b70f7607520bcc0230b5248b44af85a1092618a46c582051e5605e44f489d705de274a6d8c49b14f1366651e864f149d281e23f8a069b2f0cdc7614d9586c628ca6c4c99504e2268a54ec53312fa04cc8f44a2b88ee349a4afca9d02be))) (q (q (ReplayFast.packedGroup 6 0xa405c83c301da08a41fdc7c9127d0f0e0bc80dd05b2249c29b8a0702de001c1c8839325aa11d4483856f06c60fea1b0c7a907e90b660ab816102de05e406e82d912be0f0c1b5821509e61ea4ac0848b06c10f0e0b0895702f203740b082d912be0f0a16cc98102c20b622b8c56f08e900ae003816f0fc2085496a836b02660d042d4802b004616cc3b28d270ade20cc19791e914b6526c14e85710b22074a2b8c5af0b4210ec33244f586d2494a223c55b1ba50b66399816f000e13d437582d91066111c9eb815b0a8f15a43dd42d989ea1bac00385af0b5216841c883930b66055c93982d904e6295437895691485150624584ff86ca569216cc00706de0b6227ac4f50e6605bc1a08179000e0dac96a82150186111c9eb93e309fe20cc3d787630a820cbc01d868f20e91506015801b0b660a748f585910cc64b2a27fc1570e6605e406e85a90b661ca4a6587a1145656044a1855d0afa223444784e723aa47644ba814906060d7c9e38a7e89eb09cc4ab40a9815208ca279c1b302dd13862ad88aa89a34fd48e044bf8f42478224cc7a90b2512562b484de88db1bc485c445d8a72560a223c285129110765708ad5111629ca1fdd5a5127d0f5e1a293aa8787250c837898886c3250c4c4855d278a48ca0b7c16102d205ba128c15b2149093629c953083a312141fd41b98f961dca030c32b00c106ae1ed861c82f3001c2c5868a82b706e453d8b030dfe2b9209ed44f0f16157c4d84109a252078484c41078a6e14d427040df86c21fb205fd0c702f2433a02dd1f9289d001e06f813d01ba001c02d8765017e15cc08340bf80b6037c0038477145603d405f894281bf016c09e800701ba15bc5038393072211dc23680c3153a037c0b4847f1352520c5464107936a179207ac393071e06aa05fc05b027a037400384770eca0e442b786870dc626d4061895706c652dc29991e92a6a523a055c10500e5001e003815b0156016c00d8393071e00a40838547021203d405b80bf09324cba084c545049a0c5c90b4107820e02ac0e8810700b6001c0ad80ab0eca285408441e783ce09448df873722fd094639a873b2309079e8c191c90e7246f2084d43f026603743b281090ff250fc4af85a10b660e3c2a686df238a2374548827d1415001e0ad81070156016c3c780070b0a39940e8c96704fa253a003c7650046006c01491e90266074405f800683a304cc011801b07260e3c014844f088e213405b415b80b602ac0ad8a1082f30f5c86e410782d2041a0adc5af0b42275c334410780b602ac0b0810702b605d61b78e2a82b74b5c07a80dd12be338c4ba857f1302223c8ec89850d6e560c4a740f58eca159c2c385af0b42199c1c9838f23d2113c08480f4820f058402d80ab0eca16bc2d0802307260e3c0ba81070f4e1e84333817902b607448f480f50212213422341d181ba15244a7894312e253a44c24179815605be4a7827f11e504264018a1d0ca62b32083c17500b61d9408384bf0a9654d4a2b410782ea0584055805b0b5e16a42d08391071e199c08492d702de107406e854109ea13cc45383c30c52162c083416f87260e3c8a94109815616bc2d0866702c204242a08549083a0372084c10902de0372084c0ab02ea016c3b291e902c2008c1c9838f109a454408441758ade016a084c5af0b4219a4a2b841c815702ac0b0805b0156151c06e895f02661d942d085b31cca04240ba856f0d0e26d48f48a5b0a9a1b7c0af849b0afe19b4446888f23aa47642778179147217cc3b082910636532c3cb4179937a293c49d417580b6042e22f83a68213016c05585471cca04241c791931be6151c06e895f02661d942d785a10b6615bc69391e914b602a42a686df0cca43c48db91b308421a5c566410980b602ac2a380dd12be39941c791930b6e16842d988bb09a2153436f91b70212037c33684b322210426343805a8157094408480df00b61a1c084805b015603744af82510ce216a42d0810b0c522bc2085c0dd0ade042c2bf856f07260e4423689d311261f3c44691d501860e3c308869f0c8e4e5c4a1836f0aba05241b18e2b1b31042e1c9839108da030c06e857f111a47546c4855d02920d646ca410984a2124c128816904a2042c084805b015603744af85a90b4218a40ba867107220e3c2bf88930f9e05e43db898112da184c8d39105232e43cc86e8dd50d3d05e605580dd00b6257c128876507220e5452e834f0ade1a1c25f81e703a2141ca5d84df13ce1e340bc877c8157094402d85670722008c1c98495015611b2128c05b0d0e09421dec7a104a70dbc9f1425192ae09cc479424d8a8a0f0a114c21506f216bc2d08341047238ac33241e780b603744af876507220e5418f8791097e3b7a0bac023109904f602d858b027a161c45d413d8ace0e4c1c8846d0046349c055c1050b0e01cc1e1405b80b616a42d78689027a15c42d08391072602ac2b285430d1a11b4323825304a200ec8f487630cce37cc4a19051131102ae055805b0b5216bc344813d0ae219c406e8175131237cc13f8a2282eb122c0f3959502e9079e2bf888d11c2513c4a141759be609fc4c740ab80b616a42d78689027a15c4338839107260e3c0ba822901c2235c23684490aca02ac06e84fd19c6079a114c6710b5e16a4344813d00b605d42b8893f11f2158c28180dd1152) (ReplayFast.packedGroup 6 0x40d207ccfd71fea00047d78eef03e217e407c881d02e503e67eb85f9009a41fc7fa80011f5e3bbc0f88035247a03e483e93bb101221240b9d39f1f0503e63b187650e9618cc9968391095a40649309060809b3fd40008faf1dde07c401a8fd7009a1b0440b920f277641f440e82e305923e0c0c9807102e640d41e680f882e74cb445140f99f063f5c02680011f5e00d40b9832b0a460c840328f43029a03e4825845920f2097c1248a2919be37dc08f80c50f850e4e000876706321d8c1938392872b00047d787670ec60a7c155907d0eae4c321c9c2b926190e463b3876520e50e3e15c92e2870b00047d782a91ec9094619083270dd60b749474229800e08e411a8083246d074606e823482f3001c1b88215052244647cb8139254e4c0401694ff2671056e1b7928a82770f2ca3e410786460c5415c40a7800e027405340f5800e177ca6440dd800e046c0394023800e54347814007889e001c09d894302be0a1c47c400782f20374003844f02760d642ae80f5145615fc44691d50046052207ac15f02f2037409d827d129e008ca41897d14ba5602011c0c30046001a014c30506fd006e1ac9480800f006c00386eb0a8d001e014800709e500ae19982e7262100a600d813b09e60d6c0bc80dd089e0e441ca84e7135a14d485286eb0929006e00d802b09e605e406e844f027600a44dc89b11506552c4cc89bd1592141a014c4f30052001e9f880c309e605e406e813b089e3a74a1988e910e6001c1c8857f08ee11ba014c5a90b6600ac393801b027613cc0bc80dd000e0e441c9815b01ea2ad4572954b15d21d8c083892f090e15fc446947f23aa149440d8f230ae6030c0148a0f26ca44644f082f907f5041e2b880f58056056c2d485b30e4e13cc37880f5126e057c4c040f5803600ac55c813b09e605e406e8007090e15fc44691d510363c8c0618a4926ca0a044f4401b820e2014474801b01ea05e406e8535005613cc2278e9d0276001c1c9848d21d613ec56a842115b5041e00d810701ea13cc00383911036030c246846e820f05e406e8535089e13ec4d640f582f2041c06e401b827605e406e84f3089e3a7407a84770afa22344709559111e4764aa9801b00561ed400385a107220e4c2d984fb09de100412881d12906030c1148ad515ca110c13e867708ea45945748a0f1486148c292834f06e20854427877e845304ec0bc80dd09e6520c1ad948100ae04c4aac85ef003600ac3da875f089e3a741c88385071e108437c811f09961324476918d234e433c9bb86730b8200dc040943483a300ac279844f03a103d6015813b09e60d6c0bc80dd089e13bc85280f5290607464dc86f1136103d60038391285d00ae28280f5111a00ac0bc80dd089e3a7427e8ab3027b14d42bd40f5827605e406e84f311c203d4278835b089e3a743c5802b0a0a55e433b9317147503d6015844f0a0a2692015c02b09fa13c4279817901ba08a407a857f111a07442c2813b09e60d6c227817901ba3a742bf888d23aa052406188e12ab204f42c0889310ce001c1c886770b5e132c2f294bd083a11bc24885b714e1179633b817901ba15fc4498867000e0e4451f846f092228f42dbc3990d260fa22d7ca43297a29d22c2c13b09e605e406e88e12ab21bfc2b8c15f12f1074609d817901ba13cc27e802b09e208a407a857f111a2384aac85850dfe09f450740f587a605e406e813b000e0e4423b81d101ea338c2b84585827609f409d817901ba13cc2bf888d11c2556437584fd06b6282c4fe85352b4a0b844fa81bb05062712114c13b06b605e406e844f000e26b44d88535090a569485289950dfe26741b8827d01c248944c7402b89e20f4c0bc80dd09e6113c74e80070b52168457d857f111a238411489b111f2222c2b9802b133a263c9eb85af0c5a36c2114c585045116be0bc844f0036362a2c2c287027515ce13d813a845304ec279835b02f203741e98afb0afe22348ea844f1d3a052406184fd000e0e44495853508de08a413e849b1276240c1fa8755227d15c623780c3290513ce2798ed1027513ce0af8988851f0a3c381444f829e055409d828711e5094609d835b04a110863789432827704ec0af8570827704ec27884f301ba006c2b8813b09fa2a4429a814f1346257c55783670aba246c54b857b1fba223453694b701924c5c519413b803615c40a789a309e6037448d8aa302762abc1b3844f152213ec2738a87152e121cac99406827715c4099813b0a9a1dba09dc4f301ba15c40a78a2b0eca006c55181330b4216cc1c78a910afe223c8ec856f14b626d48f48aa90dbe1edc546813b0d6e4a5c8ce842121f1113e1b384f301ba14d400d8007072252dc85280c30dd61bc422745718036259a279c01b0a021924543444fa8fa2a5a1fdc35b000e223444c88e10fa247041bf827b04de0a0419989f9144e29649eb89ce87871ed444242d9891615fa114c359066e502c34a868f2b3d05be1ba8798803705a400d402b9382374c4ca40298ad2290a011c00707220e4c2b8401b85b2006c0a988f280370b64479801b05b223e40b7817901ba0e4c1c781330aa202d46f9876f089e11dc49f866306ce24ec29c87c92b4a241a00dc01b02f2037416c89270a6e281c47c816f004600a41e180ed00560fea00dc17901ba0b644938537140e23e40b780230036)) (q (ReplayFast.packedGroup 6 0x15ce2b587928ae3154ca1f89f30a463d622a2c5670a8a1e5c02687988a8f1ae417a88c8845f1a0433d803c845b08b4117832e8a5b1dfc28a851d0f2e47cc0f941ef8b4a0a442d3859b03dd148e1a79411292e485c32c803c809b180c90b863d00990eae1d580b1089113ce19387630632000415c86e689d3157491544ad8ade104c33d84708773011c78683b90bc21e0a003c0070fe912560039504889f001c78e441d800e53da1fdc0071fa10fce0038f4487df001ca5a43c1800e4e1a097c007025d0ed600393de874b001c41543a3800e1e021cac0070da90e4e00386848723001c781438f800e3cb21c2c007244d0cae00383f285fb001c89342e3800e3d3a167c00707810b260038f74858f001c80d4251800e3cfa126c0071e650926003902a8487001c77f4223800e13a20f9c0070769046e003811a83e3001ca6441cf800e073a0f7c0071d810766003948c839b001ca1141cb800e50320c9c007258903e600392b480b3001c93e404d800e1efa01ec0070b7100b6003802c806b00d4026874f032500d60e680f9006a01640e581d90b3211a401e83e72b6d00f6000861104060c9c19082dd007a3b220e5c059006a03e40e681cb1d8a0f7c22d8fba8397013402c803501f20734193832105ba07bc0e58ec907be116c7ef41ef806a03e477583df08b640ba0e5c58900021844101851b0e720b246af8755039507667df83e71d8907360c980f9006a016428d8611009a0004195831906421d8c3b283270e9e1d5416e82bb040609540e681ef03b23ca42c682431a8234fc69d8d311a6634d429c833b26210766000832706320aec0ec80751a8507be195832104aa0004193831905761d8c3b28fb31f0e3f3c79282ab0b1a35146a78d511a6235341ad82470a72502a0e6c32b06420954000861104060c9c18c82bb05ba146c3d681cb03de3ecc7c38fcf0556353424281cc83df0004193831905761d8c3b281d91fe63ca416782431a8234fc69d85390d26502a0ecc00105923eac83d8f410556090c69841cb80020c9c18c82bb0ec61d946a18d611ac6357419d8699037314e42ad81b881f300d430880590002081c28d804d06320c9c15c8d4700ea1d547e94059806a1844000820b01f201643b4852d0a460c843b283270396018c7c28474839b1d8c3b28d311a9e35446a683650a72569207cc04d1fa6073401a805903b219c4026858d00020c9c18c8755057600d430887630eca46040f78d471a9e35446a692a50d22156c29c857b01f21fb44478d1f23b2221a0f7c75500e9076601a8611009a1d542c6832b0642096c8c080c3039a0004193831905761d8c3b280eb00ea353c6a88cbb049a35320e6c0350c22000410540598c2200041908327041601620e5d37305be07320dac58f208900d601a804d0eb23f4a0c9c7631f0201320c8c753261901d600080751f163e9c1568f4680eb4a8415582b11e91014e0f581d91f6500d602680011f3a3f9c0f58319064e3b6c105803503260aec82b82ab2776351c404884900a601d4800869107c60e8c81c407580023e7407c8d1f044a088c0c840539db600047ce8fe703d61da43b28fc300a61b0417e905b20a606d4301902100ea298a0c9c00104163b6c7ce8fe703d6064c5a59039039607bc7e181b504a2416a0f7c9d910a6176c2de419380023e7476d8fe703d640840f780550326400477c8f5683df064c34841cb87c6064c80041b59f8600047ce80351fce07c43b383210eca0c9c3048f7905b60b1c39487330e8e453482b419380021d9c18c8763064e178415c87550dc106467858839209d05ce0f781d91f8501de000817300ee3e820b9c22504463c3a07cc00106560c64119883900c101de1138efa80eb08fc344404d9dde01dc07c817320c2013403a8001036a3eba026c0011f5e05cc830807701f23bbc0c8804d036a40d20c8c17320fe41847fa80011f5e3bbc7eb8827102e483c0f98f64809b41fc0c8804d0c1a55da0c8c17320c201dc07c8eef00023ebc0da90350322082c9b5419181f23fd40008faf1dde07c47eb820707dd05ce03b81732b8241fa0b9c00700ee01347fa80011f5e3bbc0f880350ed20c9c29481730eae41f49dd88091092209c7eb817d0c0248bc0e941739fea0e5403b80f900020c641938393057638bc1658f8281f33fd439980f9072241fc39b839320f903e63998ff500021d9c18c87630eca0c9c830873b2b7641f4394859b071d01de777819120c203e40be8173206a214c0008faf1fea00d40f882c500ee41f42f0901907ca176c8388f8300a20e920c8c173206a01341908327114105ce00380f902fa3fd40008faf0ed20cac3b38319064e05cc83086010b7217542eb85d32a5a41f44519071046a0aac1128dae82e73fd40008faf1dde07c401a83df0b863e0c0c987d7241e0e140c840f986420c9c16d404d86420c9c02682db009a3fd40008faf1dde07c401a87690ece148c19080630382019c0e581c71e86053481a8f1501f241841ef85eb1a6e1fbc65f40f99fea00047d78eef03e20c6419385d50bae54b483e88a30556351a026cff500023ebc77781f10ed21d9c2918529009a019c81a8f8301f241fc26f82cb0996356c72e81c511460f7c78a85d720c103e603390351dde00047d787670eca182c39487510e6606d4830404d809a41fc07c807580ea) (ReplayFast.packedGroup 6 0x35bc13e8d2a8633301c13e8c0e82ff14e40bf8b552a9a30740b08d711b2609ec696425d86de1e9412e41b589c606d20bfc53902be30720bec42b0af505ee14b92de819f1e7c2a24053869e198c9f9404f809e014c0b0895302d209cc4774053809e033c02941098ec6500a067c271050654444e34053809e28bc136951113a9013e3488319009e014c0bd817f0152258a029c053019e54fa029c917004e16c42d1817f02f619940298233019f0d344b14053816a258a027c23f0d2216c42d1817d02fe05ec3f0805306821f8c3b18abb006a08cc1e9866508321114234804f0a0a0422027c17d02f61b040678f87009e3eda360cf91009e3fe218cc69105061b540bd817f01520c62350c379065d02a61a680a88d2300844ff95110506270a313c89d103516d63a5879286ef0f44237405386d61ca2013c02701de1d8c398834f00a647cc39487e880a703bc02983810c4e0584361405380a60ddc35041818a9e4bda029c0270b6a0dc49e5802703021cc407781710d22122c1438a891556267c53585371fba42e4549805309e22a7a2dac35301de060414385b483031cc41de8731069e009c077876302fe06043f4832f06f21a861438273145d1a461a7817f02f6198c05a823a8acf223c45c402782c603bc01386c30d210b962b3879880a705f40c086eb0de60b94535402781de1eac00c80270d22014c37380b885cb0dc4172469182fe05ec31386c100a5189e0bf817b068a08cc01045b5945e245c4cf9055155504261a081d702fa1f841b5953f0e524d14084451b8a720cdc17a8d7910950db629c94fd064f4844ac34319aa222512174c55d02790b7609290fa84c3206c958944e844f14e42bd420f81860432101c55b0f1506d601a81b083231d940d841738aa635d205bc37f119a1d0a029c053050e09f447f4053922e09fc4ff402180a60084188822680ef0cf432884851239014e010836d00a60dac4c8898d04c254444c5405380420dac1b7807700a6287a03bc169016e00841b4816102e601dc4fd8265122105ce4fb8265121101de0b4875f026200841a9828d02e62004791807711fd05ce0108353041e252a05bc02106d605844a94077851a04c43af820f10023c8c0b488ee80a7099c52840218042014c0b481610b461d8c2d88019004e02dc333807680a705cc2d185b500421d8c02986e10b621a4483e81910cce41a434d81b4832305cc2d185b500421d8c02986e10d221d943d7907c80a705cc281802106321d8c3b285b10b460e0c333805302124ed410189eb13da278c2ad86510d42568a029c763006a05f42da818103221d3431382dd00a609e403a89ca80a705f40bd89f7138627ec17480531f15089e0c0817b057105ce1938020821305f40bd851b02e63e72010c17f030204241a28020840705f40bd820282131cd43a895110212270c0b4828511fd0426a8883430032009c3a98227021205a405b410982fa05ec112810903be43a23a9c65113d51d460bf818100430cbc0b480208e6b1cc439a817b02fa16c42d1866721591cd60be817b040205a447d4731aa220a1413f89c2804300640108027026602dc039472982fe06041a0953f2a6a0cba373c663069e54fa36ac2870506544447d46c38032009c05b83f526051b061a782328d2f1ed490b4691942e27dc35c8a188d1b1c8c419468b85ce514a342c2430fe1149638f857281eb0dc410a825b02660d341978297053203d404f80af005909460cb8200820b420c840908901fa4392033c105254e0c9c1b58f97042a0cfc192930104460e0c15e82b9032a444c08d806702f605e43ec868725b204cc292852b026a0942324c5250a56137a128cc1f17d630347ee84df182d0416193836b042a0cfc8f991df0c9209441b5833f0706192411882bf0eea085479385db064e477c08285750d0a3e5c11180b30d161b7c33285a52a923acc27d93c88d17176c1b5833f07061dd43a986651d661694aa4468584620afc2ed8775058e1d543d7424f84b607c412a41058c920dac19f8383020a093c1188fe8849f0dac19f81050c920c9c88c91df042a47442c88fff0f06011489f855302d2093a082c64906d60c9c8ef833f23e608540828251a3a206840228006849f4b2c00e925e820b19241b58215067e3c9c1938f97070608c415f85db020a02b4059865b044609440f885fb2b5644b42c68002820b192411882bf0bb60dac19382151f2e199431e824f04460414057868502da0d72342c16d163d1926193911906d6477c10a833f23d608cc0cf864907f6039492f466d8cc61eba324c33f042a08cc1b583272732177c79391f307264b5403187e080cf019403382548c6718cc32481f903ee4272324c633226a07ec84c463383d64c1a193c33f064e000415c4203840644b44e14061852205e43b3800100c2073c15d401d803a004c05c40978ad20f1c04b462d8ffa051a30ec6631db917ce3ae853d1045103e10e840e8bdb124488545e58dba3d5496145c3890e15fa2e0c68725a916f602687968b73156409e45b78e3e1c6401e45b38aba3e6a2d7c3510aa652122d4c40d06a2154c331913f016a3b8442e92088b43198c76745998ab614d43e58a388b1f1c3c363822f0ae512e624e8579115a12e207ac21501e9162610a922501eb09548f880f50465105610a809f01ca10522c2c4cb07d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29048338a2490cb1b7489f485382d6214a055c1b1075a036c05548538a060a1c49a4849870e0e3451c86bf11b1209e1ab835913251e7e49a8929100e24e21d9c3b30762004caae451382620e341c5853f0a26207a3a5c79f0e9614ec28184f709d62b644298ad28e971e7c3af838b071a21242b18131105221b43a588e5104e513a3cfc1630f3d21061c3838b1081202e0b5891e8f3f212420c81310a020e1c1c68389071625ac4c3847b09ee13ac281897312ee25fc29d85611016184c4c183e90f3e2194414905f2292405a424c1591091225e0b58924819f0de40674887850e2492420c3370a7e210243bc3370a7e2142429c35b071a0e242af86f12492501a428c3870716120c420c64f10823b0a426d067133521260b18940907b191c12a482b850e2a2a413c38707161a3c34a8422903f0cdca53481d850e24b2403c387071a1adc29e88d90885133e1c68389024a133c44088071d951f7637b835f024a1f7240bc16302da259240ac28711e1202e29e8387071a0e2c3ae86b710ee20f225ec33f257112ee25d850b097920268ec94fc90070d745d947fdaa8e0d24943822b057102ee11580ba8ff30d745f04627a5861b7479b41e5a2fe43740f291628b5f16bc8cb83d9234d16be1f283df231902a60548bf0894b47544708626879f10341a885cf0b5e04cc2a587630a620cc41c9840f094a00f416792bb22620f3c016474b87160e3441145bf8b7e1d2a21bc4370bb91fd61b4889528ca06ec19186eb1db2095a3f8c53709c112fe1b783450a9e12fa3a6c31b23e918feaa9868f1239123e2b2848f118118f631e863e8b1317f43a68628804300842c4478b80421e2a03ac02100e912fe01084be8633008418c45b1804216c2360c0210d8111160108444875b00841d6422f804208ba2dbc0210b6d0136010804c8a4700842914571804215c22c7c0210b1d033e01080ce81eb008407a41ef804207ba0bcc02102f108a60108228814f008405340238042008a003c021000d12560108494883b008420e43ef80420fba1e0c021078104be010812e876b00841da43a580420e921d1c02107450e560108394872700841c9439180420e421c7c021071d0e1601083848657008419542fd80420bf2171c02105c50b3e01082ce85930084164424980420922121c021048507ce01081f283b300840ec41cd804207320e5c02103951fbe010889e80b3008402c403d804200f2016c0210059013e9b3877e8043008413c804e8043544401089d50fde09f44e1402180421fbe10f804e8fd314dc34e41dda8e62b448d783e521ad076e0ed91552272077485e47bf8ab61ee23ddc55d0f73122cad147a78a72488c51c47938ce243aa172c37905c91e4647094190f111e3e0cc8e5e8ed306f407482588b131ea41a283a28aaf503ca2e879280fb043c02b87b88023015c03e801089471c2c14c82de8663128c923425586a255520e7c5d50ba61dea0aec10f059604b2054cc0314722fea03ac137039a4a9a030c15506e2524c10a8255038e162403a8061254e0cbc1a080f50bd2303c1b89493042a4894338878b0bd202a40ae942d1b420d640e7816b1b35073e0bf940a82bb50b41b89493042a09540e3858900ea0184953832f066203d491286710f1617a460f8fd911a605740b58c1882bb05fcaa9869b0ee502a61b89493042a09540e3807501ea17a45f5406186e2524c10a8255038e162403a81cd026e0cbc1a08331015a03d491280610f1617a40548beb02ba05342ab8c1d182656b460c40a9983a303c1b88c1318163b0c46988df262e1f4460f94a705ea474c60d407595761da41b89225042a09543b380f90ba646041b887671576489410a8255039e0004054949300c217a403a8c0a8b130dc41898297053207342c4478b86e2085412a81c70ec60d3c3c581cd026e4cca3c5c34f0ec60dc410a92a724b61622030c34700c11e062b5870f0f3a0de43cb476f85ea05f23aac80123aa47644468753a53a1a6c2be47518ce216f23a5c1fd27c113ce3b384f2845b000411643ab8aa20eaa16ec35f05b910862ad84208e6b07f451b464187c21902398c371295d119e000846681a30d2c06845cf8a9e5632021c5cf00851ca632d8efc8e2b0d24471439586e20e521c2c56907091b9e1bc8eb68dc3177478f46d5863655221dac3750769006600c92e0892f174c24b46c381ce4fa2171c37505c50eb624881b1269604e409b83cd014e00b41d692908d8315ac933840f0b6d16f620684911d6116c62b58319868a0dbc25f4027804e0c6460b8161050e35aa18cc4e7063112fe3d085bd097d15163b19412863314d460a83190a6a05fcab08c1504f616a4694431982c235a2013c537004e304c0b082871acd009e0bf80270a6a0c6460a83510a8a36441b38fdd1ab21a446c685b107461c5482a94431a711a46378868501f64fc22d8c7a90b5216c2342c57f24d2562a2d8cd2904fa35a22d1d317108515160bf8535182a15143d082871ad115160b08d6904de488469c431989fa05fc013853306320d140b0958d1836122c2bf888d23aa23842d98ecb18123034ac58c1f0f421dfc90b86cb0cae0e4434243198632364c215c287181d0c6627e817f0a660c641a8958d0916009c215857f111a475447085b31d960a1c6a98d35088a562c6b9444590661a1c20782428857) (q (ReplayFast.packedGroup 6 0x59609984d915f21d940b2881715ae108c0d888ee88471364577816515360cdc21189b306b2057c498835d14be0bd48f6884a884713640b2889d09b22bbc54d876b06ba297c2a386eb0f6e17320b2c765026613640b2853d0b1e23ba0b2c4d90eca04cc0b2893106ba297c424874b15ae06c4562407b81d60c2426c807b0846205443c84cf15c6097454d44cf8eba14e42678a950abe225a267c25d0a721d741c6838b0e1e133c4d0470f8e1e09740a888331016246243ccae704ba2a9a40ac81515ce1c3c41982711499205626c8287102a057c4984877a85a291240ac815108311fc42048159056172c3878815106609c44c948159192054413e8d931201172e4d781511259171e41589af05b2223c8ec809904de28347ae8a408b1f06c456b4423861203ac03d84231609157e1c6838b099f04c42ae93768847136457c8153905603fe0a789be80f703fc03d879d08462b3c1a88152875b06c456f4153850e35dc49e407b81fe0d4426c8387071a27cc03d86b3075a2be45678adf0a6a0fd425a8a2110ea223c13e8aad02ca24f4245815329b226fa1d6c0ff099e0eb456183f504fa2832267c35100f603fc26c85cb099e14d429d8ae30b8e2a6a267c9f3287e176c2c789f30d660e341c3835100f6172c25a8875111e527c26c8ae30abe133a1d6c9f3075a50fa2e5cabf15a62a3c2e3c56b097d157e4f9943f0bb6122c2c78a9502ca24b2267d4d9135d108e3d4879d155903fe1a884d9070e0e2c07f879d15f214dc23f855f15be49dc32384cf0845157e29b8387071a0e2c26784230c8e095435984b5115a15fa267c86f0b9503fe20c83510aa61364a1f89f300f6191c35980ff0a76133ca4f83ad135e2b8c2ae88d0899f106429d84d9070e0e341c58af915be12d423f85c710f10eb62ed858e81d70c244bb84d912f603ac29a84e712e50e2607083ac81d70e244b284d912f603ac2ad875f071a0e2c9bb81310abd0e2640a84d912f603ac2ad88a311e503ae184897709b225ec1c683890716261c2b580eb128204c42ae84cf12ca0dbc43b888113061e843cb937709b640ca440c987061225dc2b584cf12ca21dc26c897b01d625042ae88ec90ef13644bd85330a720c644c1482b8aba2372267c987102a09f44a6942d04e22552075c87702ae2594184897706f603ac137895486f70dec8f743099056133c4b283090abf055c4a0430990560c2426c897b0ab204c444089870abe4dea440c1311056133c4b2830909b225ec2ac838d07120e2c2bd9377111a1d7443d898329a21e84375882b099e52ac4b244cf905613644bd85591102133c4ae83091146261c1ba88ed13060e341c4830b0af60c1c446887b29a21bac92982e112b20bd4179897f128e1e740e081c32aee40ca451c75f06152206415894110560a1c43bc15511e10c2641588d911e213644bd838d07120c24a6888810fa223cc41588e511462592184c82b11ca259426c897b0a72260c29a89730a6e25bc43b882b11ca259446c88f109b225ec29c89830a6a25cc37b895d01a2256417a830911e705544a0430989b220ac4bd88e512ca14dc29a897312de14e44c18309294e211c439857f090a13ec4b548e5905623640b488f091b320ac26c897b050e2594245838d07122364a68920d112215fa46cc4d912f614d44b98539130650944bf85330de222ec4c348a3905613644bd853512e614dc4b7853913060c242ac84cf06b225740688959274221de4bf86d1227e09f44a6482b89b2057c415893102c20a1c54d482b91b2057c451887702c220aa43bc8d902be228c2ac88770902227e29b83870716227a451c55910ee0e1c1c589250a6e11fc44fc89f02e521de45188ef02c221dc2ac88f311da2392479c55911de1d741438a8b09020e341c5814f0af226844468131105121de0b088a309b224c456288771535228e49c8acb09b22bd429b855909020e1c1c68389071623cc2bc888d111e21ec43794d1084a1bac0498a1b069a04fc2a6814f15ba228c4dd48f389b22bd429b855909020e1c1c5889e91df136429c853f158914ee26c88ef15ae14ec56248ef8a6a14dc55f48ed8eba0c2a46cc15f11b123960a788f691bf053c4dd48a38a6a04c42ac88a30ebe2c142bd888d23aa16cc4198a4c914714d445148dd82620e2c1c6875d0a72208c4478226909314f442448d982c2236448c8d9304fe280246ccd93050e09f448048a38ab2228a185c38d071604c49bb430986660cd44ac886512990c1e1c6838b0af60c2c4468309060e20a2193c539064e212a468c387071a0e2c80b901326ed0c2e1c6838b02fa0c2c18693769193054449248c18a960c6245fc56f097d22ee2b783189163173c22248a98f6604aa453c3510aa60ee40b948a3871a0e2c9bb48a182a6059447b489f811e291c212489d82a224c240bc4d91536201c57744d989b2205a2afc38d07161d7c2af8828912f054c4d748538c261cf2428c3870712184c1f4480b84e628c23a5c33b10a1136628084d9050e202a26cc8530c261ccc3a5858b0b1a2274244889710a61ccc309858b0b1a2274244889f09ee136244fc3870712123c8d3918d0bf64a6a26cc40d0b1a162c2c38501070e136499f91970ba622fa26cc58d0b0e140401a84d910b241749c989d102d644b410388fc913b0e1c1c491a3232613648d7486d9452) (ReplayFast.packedGroup 6 0x1c1c195416787ea08f489f4121a78e484409e407f80fe2ce40908bb110aa0f5a067c7cb013101fe1d48bd702ce01fc0d880cf02f61e845d8831916fa16845e2853708fe4c94a7543a982c6033a18cc1b1019e01fc2a9856f06320eb2067c3a91762059c0d8834f00fe0eac06783d784e22df21dcc4410a450eae43e83a982ce01fc1b793e5036306c42ae83a8836306c41d4cbd702c62c721a1c1a1057506c65ed8167163a05845d883372b5a364c5e2417b80fe05ec0b3807f04e2094c5d8416782ce0ee20bdd22116f9059e58e807f03622c740b38bd70aba0ea45be8b6717b6194419e8b1d068604cc03f8765028256b448e8bc508ee12145de856f10664884343840d07561e9423884dd293605ec16743b987de2ec21d8c70305163f621d6c27117610ea61338b6680ff01fc5be8271176204860b08b1c80ff2f7403f8121171e0eb45b3833904fa09e45d883a916a10eb60908b8f163a108c1dc83ac82432c7409083d716cd048658e806717620a0c0908b5080ff2f7458e8bdb00fe2d9c19e83b1171e09f413c8bb116a20d0c1b5935f174208341668bd911a64c2c04c87ad17ad0f5e13e816117610ec658e856302c22ec413a8b5107622f6421c928117410ec60b08bb106920cf49408ba11f7a50f40b18bc517ae403c2a8924f29fa04fc35980070ec101fe5ed8bdd163a0f5c5c7833b07622ec4218807f05ce2e821d8c21506d64f144698ec3178a0ec40b3853917ad10c610a836706e24f649e28b5110860bcc1bf43d78ac6019c5d8843117b210e45d093d907ad10e619b91c7239e5672218c06717620cdc58e821515e60d34099824917423ef40b18bd71f5214e4a7e87730d66191c3b0800723e1108e5d8807f05060b9c5a893d917410fbe13e8b6687af0a0c5a843a986d64d7c1eb83a887730dac2b182150c3a4f145e2888d11710ec61b582151dba4f14323921c87532f641068ba080ff2c7413e8b6705062d4411f93d9174201fc5c78121869a065472f821515e647ac15f82b906360a4c14a85db20a207c4111407f8ac61d7c1ac813106660a3477994a70c5a19cc421812123aa1c0c40d807f07510eb60b38bd6874f3c1c23483a687531f0498a438d869e0fd41d885dd0bc21df21c5c56f11810e1e14c94a2861b12449b6430b8d665072184c40d1dc90c1e2538f688323197c3c141538826196445b41518f6e04aa09dc48d0751003e1a8885d001e05ca075c7630266154c206853109520f340b980a1814202c4016404d8f1a013203dc5d50ba60952002c13b000a01ec07583090ebe04cc0b0814f152a26842af85370a6a2a2c0da8a8e827701ec002875f01d60c240a7815f027605444d7892d0abe14dc5618d9304f628320a8c4e70ebe26ac2af89290a76364c13d8a088277156c3af853506160a1c47b407b800a03ac18484d915c613640af893106ba297c03d878502c2053c54d8a6113660b9c179906f14ee2794522871728c901ee3af84d9029e26cc2b18161153601ec57a881f066e144c4218ef3158a4754338881b018613643c288a90b7a24c203dc07b0a9a13640b08a9b029e26cc2b1878502661d8c1a880ff14be0ccca538ef3108619c48ea88e1103650cc9a080c30dd6104c09d84e50f6a0fba07fc4a10a9a138c36e92c32a8e20e4262407b89b2053c4d9816115362b5c07f807b15e903fe2b18131071a0e2c40f85f3108901ee26c8ad702c22a6c0a789b30ac60e1c0af893106ba297c27884ef02e62bbc55b807b274e42c413786eb0de601bc5228a7728ca279203dc4d906ba297c19983510aa6158c78683b904aa10c421c885d0f263bca007cf0d04a9002e23184de800b03ac18484d900f6054c0028af515c62be426c85530b622a6c26c827d14260a1c13888771261001618480eb00f6054c211800515fa2c042a985b115420a1c0af8934800b108c18480eb00f6054c00285330a6e14d4005800f01fe2a3c143815f125103fe0758423000a14cc29b853500f60c240a9800b001e03fc545815f110d03fe21180eb000a01ec18481530a8a002a007c763026616c41d68ace801714d429b8133160a2b2c0c88adc800b108c18480eb00f6054c0028b0502c22a9c00583070aba237a005c2ef05ea29f48338a64800b03ac0b0842301d60014005815f1231002e1c6838b029e2684098855d26ee15ec1868893296e219c061848b10a22a1444f80971515001621180eb02a203fc00283070aba0a1c0a7815f11ed001607582ef02be00148338912800b0a7c075814f109a0c24007800b000a0e341c581310aba0d64a41948126ee04b43fb924501ee045c75c40ff81fe0bbc17c8a8113de0a440a7815f137e24f444a94830192294a07fc3070aba03fa0a8c42301d60c2426783070aba03fc183855d01d60544199853d050e23dc2a3959d06fe266c34688268a8f0d4442388730afe11fc6bb89a68a7b053c0754151932e0544143890a899f0bbc17c82f514ae2734533872328ca09c44364423861203ac03d815315d62b9c2118a9502be2072211c0eb0363154c45d415389b2054c57181b1152a20ac44b41b189b22b8c41585cb15d613642e38ae282cb0d540be415382ca054c0b2882b0eca05943b581330846133c0a888a112321e7c0d888411249133e45089b71342201c4d58765026621040d889a688470a1c0a781611341))) (q (ReplayFast.packedGroup 6 0x1094a8c86a3029e15d47d684e109e60d642ae888d113247543e88149018601a43d884152a321a8c2ba84ef03fa2d3424382f91d3d1056140881f1b4107f6a8c86a309de54bc24d863121ae45ec0ee91af03fa35fa034c4152a3204cc3b1887102e61b3436d9119015e0e4c01683cd28fa43d403444f39a1a212468695190d460a0466544e1884a3eb427084e72a7a10947d684e10a6e14d4279826f1c2513ce2128fad09c2546435194da89c3139c2788425050e13841b3855b0af652dc852940b111a030c06486eb0ce2475447084f31c124704a3e8df105221e442c787fa89e75464351886c89c3053c7d68d0109e21384447887510de2234470814f1a060d340998d09238233ec148941d2416163c35984f3223233847f686eb0ad2144417085170ff6137a436d39b28fa4dac13046a3842a47ac4358af30d4521ae0ca946c884b139c21284f1029e15d4435855d050e3a647208e870d7604f4446888f112247548ec87cd0b6628e47068e9b110e396c17587450c2613bc73a486b850e3432423c33324d500ae67b802b19f916a644c87d12b11109614384e7084a364ca9e44259b2613c42d483670ab615eca5b90a52816224c06180c90dd619c4433947d07760f1c2128e371c7a38d44368de91c6612049ec83991a8a18641f444258ab613c42d4857b111e47641b394b7019242942ba84251c063a0c379884b1ca2221c742442589e216a41b390a5296e03242ad857b111e1baca058671018651f41e383cd0776224c433887510de16644238425082a05cc057887c884b38246ff8e011c1e1aec1cc83eb096a03c4212484790d6211c73f8e7327b212041cc83eb00de35c209fc13f04bf027c12f45a989ce053c6788d090ab60d34681813d0d7616644478d0b10de21d42a985110b523402288c535029e12042778cff027e0e6404791e2884b14442124887869a04cc10a837100fa1ed44f9943f0cbe1b92440ca390916488a43ec02d0952044418d9224909b14d44264879852e0422351c09f0059171629c85371d510036470878923aa1604a7e929d103e1a8c2e2885b0019211e7518e0b1bd2380c4238e0090ef39fc73b8a391c6921c63da89f290db38f471b952b1c5121ae74b8ea310d3522c72c485186365162426c5371d4921261378cee908f28e490884e0908b503ca2e815a908313bc24d48178e4613d23d5c4ef15ed1d2e23f8bc88b1f0d34a14453b904e0fbc1d483f5031201fc2c7874b036615d429d474b83120fbc129458f82ae06221f7c58f104e0fbc03f458f875206243d5882700fe0e043a581571946019c3d487a10b1e205a41cd337227a08a22c7c2150f422ff4654858f27b2475c3e1481797fa32946358ca90abe31641af91c105d60a3482888e7035e52c23a5c18907521e84413807f02ae1d2c654453b902e1f0c29d482b820e3312413c161031120762fd82088e0f154c38348179d56386c8378d148f2b06ec9ed474b988a41bc5fe470f8d761d120c4c07f050e1d2c0c445c7803e0f420f9d49703e516f643884268a7b07cc3ca418980fe06241438e8884bf02bc016418980fe0a1c0c48c7a84b70b3c12d418980fe097c3874187830e062426c425f80fe0a1c12f853d029e345c1d485a1042a01fc2458e8f1a0a39e41b3853711721fb485c888d082a19c48ea88e10292030c2de85c7278a09843b4831b037e05cc057802d022255dca6b45bd9d1e3a2c72993d90b7920562a986d3119e3d440b9425f80fe0a1c12f8c7a8e0f201c1bc835102661d8c92b879d0e0e27cca1f86c70d9e09141c8824d25e20a74aab81728e0f0d443ce89f326fa0e8c36387068fa71f4c9b6480b8376546a12fc25f050e01fa403c79d292e148ca08870787221c343ca425f8752053c682855d0aa60d44099876300fe1c1c2e3870f042a168445e8e79117222348ea880704be0d7c9fb8e52900f1e7429147d3a262123441d425f86f20cbc0a480c310661a1c3cf825e87731e741dc47c7845e0efa3e1c53719211eb632f865900790ea61d487ad02c2329a3dec35f02911eb61d4807f050e3a323c9ce8f1d16394a387c27f0e1d0ea61d4816d075201fc143874b82c631ea2e3c2870b7b0a146b5453d8e0e01fa1d4c53d00fe0ea413f8ddc8a7b1d2c1d481610b8d0ea63c98ca30f261d2c03f853d02ae019c2de848b075114f63c9874b00fe055c29e479382c21d2e3a5879302e11e7e16b86ad25511e4e03f828700fe09fc387874b1d12341429c8285091615746b5857d111e47646c98e790c9e56b43b6833b0d661e8c71c474b80fe2154383470f850e371a383c273050e381236fc5b323aa22342ae85371155187633086de8b8f01fc0ab85c70aba2ff22f9c765081a172e419856f288e14c21d4c53917fa542c1d444d9886213622e3c7b9185d16f629c81b302ae05843d2858f97fa0eac654455f994a548c654454d8c2a0bdc3a2454783fa4af229dc53b1951151619e81208a8315743e985b28a7b31142fa8bfc8a77328c2a08c4480fb1d9c92d4005800a01f2008c0050021144e00287c6801b001400644dd800a21a226cc00510d5133e00288c4886300143e14423800a1ef21f7c27f185d0f5e3388ef287530ea465243ad867656b21d5c48b0f910ea64258c58865706ec7bb4319853208b211ed317111905ee2b7817a83631e74a4b817b8f2e) (q (ReplayFast.packedGroup 6 0xefa0dbc5170cb602cc1df8fd5280206da1f4c859046d0f2616480fe877f06448f743018cb602cc22d8469089606de39483af007906461889384827f04dc920405d869e1b3c0c8400980ba17dc16881b7001103fe3c880a3005900162738004813f086411c406b8eca0854350404391462e3481d4033869a04fa002c4ef000a15ac2ba80431f5a126c04f87190e3e00cc2a9806b0f5a22f420e83cd239500ce00285750fe600ca04fc575000a053c7d6849b0ad620cc019855300d605cc45e83bf079a3e4a019c575000a3eb457b849b09e21edc019917a808715d40218d930935010e02184f1000a053c1a685751b2654cc57b809f0afe223c8ec82690aa6229c036804d0b6e01ec26d846f01860f2204fc0051066010c278814f0ad615d4a998af70afe223c8ec82690aa6229c0368173013e02bc07f8301005a0f3426f852724065644061927300f60f263849538860315ac09984a921c6137ca2c8461299909a63db866f236e2e3446041fda16a07848a7412d8c9e4a72021c4f10085045e2ae83c881e3480c26f4069a1de435407891008087139c002804302e602bc04f85530ad61d940998069022e0f349c98461005a21443cd4117800a15ac021857502e6027c057806901fe20cc6c984ef15ee126c45384df0a4e12a490190df2b22097c11787ad00c601ec12a870904d6178c10240ff894e137c1e6802d05365162034c0050086364c2778af70aea126c034806d114e053c2a9834d0e321c7c02685b709b61eb403d846f04aa178c11a8709042a092c102826a80d300140a780430aa6546483388bd1f5a004c3d5806b079a01a406182cf00c615fc44691d5283e53c42ae85b302920d64a79406d8cb2167412a406b8aa60d341c7868104aa1eb4026830680d315aca3e84750e321c7c20987ad0839010e273848b0aea001403487b71b261fcc07f91450afe22348ea80430cde15d426384ef0936390c89190d7222246dc036806b021e0ab408b87eb060204a409685b305de37b2021c575000a01a43db8d93008503fe2ba87b71b26122c07f866f001a21048db40ff8aea001403487b71b26122c021c7f300670a7c8a2856b043e131c277849b0dc2448c86b91112326043c0288033022e1fac92287c506021f5c408812d0e6a010c7c791af03aa07fc2ab4069850e01a43378575001a1edc8c140699f5a15d43db848b108245ea006c00d1c7a3a5c35f8e82801b4bbc71f86b71c6d001603484e503fa00145dc800d00d2364c5e6857510e22f9c07f8b9705ea0ccc29b82692ada2d041ac817c84d303fc5cb82f50d6612842a98763026615b4298841300b20f2c42a84df170a1bac1ab8741119a5622034c1fd000a364c5e68bb9001a01a41f4847f0afe22643e8814f168220545cb83330506529c1388b5705ce2e14a328ba880d307f40028bd51b262f3429b8bb9001a15d45f3814f2ada2d0409e8359296e226406187d12b122e5c20a806916ae09a45c2400589ce00121f4c5530e2616bc291400589e20012015c29d0b4e074a002c1fd1b2654cc002800d0aea209444688990fa2053c1f5802b07d2221c4368479094a2cf223cd533104a22643e8888d277e1294596402b93be209416286f300562e4c199889c87d700141ad81fd1b2654cca058671001a154c2ba88bd0ad20f34270852709de126c23543e9974a4efc5c3400589ce13c40fe814f16620d9c44f8b89175e364c5d68537122a156c006857510e22ed4359948b027a52dca40940b214a2e6444788930186015c33886eb110e21d44338b7528fa032c1dd83c7175611e41cc84bb07d20fac08a80050c3219e244fc00d102a07f40a78b31175e364c5d685370ab600343b18133176a522c09e8b99111a4464470945116e922761ad888d1f722262006c4f10019225e5d78bb714722e22006c4e7113e15d43d881fd1b265454263814f2ada22742bd888d111e22648ea88e123b21f4444b88b70f12513c96386eb0ce2015c00688ab118a2e34337911721c2460c087803302ba1fdc97a92450fb6045c17b94a4801b2384a278bb5001a2f92462d39b05220b842c787fb28f923064518be4917b0d34a8c813e916f2ee45f48be708862f52455d48b1732552c5d348a3972628e45e848a197ca1afc5c9489f818607f46c9951509ce053c44ed56d0af6223444791d523b2225ca41881b1771225e59b8b31167a110c59f487d86ce277c598465b8cc2196c01e47918f2200b2436cb71277e2e02424c5390a6a2f4a2a3c54703c9207e369913e90133deca6a84a709bd1d1e1488725089d1b861a6885d0dc11c268c78641158e461a2d7c7090e8e144205fc5af017d1e460c992ce884b085421245118f5a0952279c4a70d61138626f86eb13bd10961a6904283fb10947d684e103fa14e429b884d01fe3aa20fec4e709e2109427081fd029e15d47d684f30aba3a04240857d111a47542d98e0d111e47647438e990a223a6c35b864f0ed9144609987632232396c1af8149018601a20fec14f084a3eb427084f303fa1444404884929d603243c84809902a1e8c359848b0aba53ac2be80c9111e2024713451183fa10942708511103d2126240826f1c2d207e137879185023502288c575032a163c3d1841525fa4adc1054415832a1e8c3da943f0cb2082c0ec8601283d07f62788425029e1384279855d0af6) (ReplayFast.packedGroup 6 0x8ae08293e7006a05841c08341276e082c759870925920664118822b00fa213c1808c8b11ae1e0a180d1d90a45021e0028105004a13bc1c084f10682136c29483cb05be0c8c0438629228e5082043c005020a00941c084db05be0a6427784d309ae2bdc2bf888d23aa00d40b0952502ae15d49db820b010e06643d083850ce20c0413981e317dd0096277800509e215d40b0801d006a0e0429585a7079617342fe85fb0c0219240ad82510402507c3d780b904560424012829c8b9b05841c08341276e082c75992c9017208ac01294988b7f15a423792032646137a2d7c3c711ad151e89f87ae8a5748b40ae4529a11e0576104815d0401149610482010bb24e42291d3fd191114860c98228840b137c25386af078a3f1412582050c1e066493944a9989213fc65941fd8952064c1e240878aaa02e49648086829b481c0a6823480e301c426f41df83fa07dc0ef44f38ece196c55d41e98a5601c20f2c1e50a8e42f40f4915489cb018c10444e1842a0d04a02920689774ebc01e44b382ae0012250c3eb0a82551408b4479a99e112c67780df19bd050e2a081430fda3132234c2370466196c19184f28897533c27f92048877450ca2a940f28ba51f221bc4370a82330c65d8a39199110de69c8d3f147234c2079c0f3211603f487340f381ee03cc84341df83be42a220bc219005a105c17e44358c861a2220ac1df215d0fae66584ff19710f2611c85df04650f1629486af065d0bf6016825f0119041e3a784de80e3129c3578fc5007900fe19d8c80806f1a04292400589ce0012004c6b718fd001601b8005162a13c4083803f000a15d40b880710011067e23f84fe825315d47e4410f8e7a0b2c3a2410789e215d40028107007d039e09f82ce81c70c7419482190e8e03e489d405186aa0d5c5b9403780a200dc2ba8005007e139c0b884f10f6a01c61fa95190ada0d1c07191ef0636202415c83cd033e0f22028c575000a05c401f803709ce13c4073403789ce15d442084f10aea00140b88141050e00fc26384ef15ee54bc08390d722f64444891919300a200dc087812925ea1f6c39a8071235e075c318410782e21edc3da94792a320bf40cf8f95020e1b6c1c787751e9616dc78343bf84e22e12144c78d05110ebe340822f06f7196c78840e786f6038e07180e7068e5464016819f01663e5415c8ebd052a198c30e43a7989216cc6004301980a16cc626429b8a9e1072144c7290b6d09ae1c886c084d3130ca3b423b8a7232020f3c53518f106de175874082bb1764314415384de312a0a6c0452595010e5c68042826b12042a0403f89ce00fa088d3710f59017e1a7854b094215a438c871f0f1a1eb40a980590f05010e4508bd0807f13bc002857502e20444278803f000a142402f83f5162e010c44784850afd010e8ec889700862c8a02fc8550282001401f84f1022214242ba8af70936017c2bf83cb09b6223c2e691d9222203040858269071a464c0ee84b3051246da088c0050aea05c42ba84f10f6e00d42b4811100960532088c4f10aea1ed43db803f000a2bdc24d857f162e04d43758110826b0d3c2b48f07074e1a0426f8517094e08bc3d6878327921784384411191221f3458d8b1516224ffc590410b97aa13fc5bd40c196ee13fc5e0403f800a15d401f8170809702cc206834f0cc644fc2a79209200e0ebc11d86e506521a9a01fc4f1001215d42778035009605341fa866f000a00fc42a8135081a15a40ae86eb09aa122c2988111087a10ec21a80c1082a02fc2fe93130c51030608580c082231b8c46591b722f6444486b91a30592180c2df8111235e0a5c94d8e7107b2464a0aec3f5299e15a426f85cd09520b2417e83c922621b8c1a986c30ce245e423b924b0fda181c31480bf1919053620685690f6e51e42a7813f05f9012e27784f1029a1bac09a80350ad2002420684d50a62153c2ba87b7016600fc42a800502ba10ec21a83bf0096117c0cb80c10c6202fc20a415d81664f520a6c57509e200242b4803f09be129c0db9489227e1edc28b80b310aa13bc0a6815d0096065c31881e7017e38441368d7a82bb216421b8236829b166c206844d119607c40ae403f90aa04d4004840d09de00d427885690aea0f3426984db27260e9c2a787b50cde00fc1e4866f0aea0e9c3da811106360a5c0a6914308b6057624591b722f645848dc91110a42435a01fc4ef09b60e9c2068135006a4e4c26983cb10aa13c405983010b3e1ac4990862906260c8c14c83eb2286116c0f3823310b2065c0ee8f2b1af5002627780050aea2bdc0b884ef093613c42b481410012017c3da87b7007e0dec1a792cb059212a4088829b09be0c8c38f878d0f5a42ac8e587830476178c01e405f89de126c27884c72246468c02f911121ae043c09492f510be0f1438085e70bd60f648d7929b232500fe009885509e213bc2b487b50f6e0d3c01f878d0e461c6438f90ab239648b43d6803d0f06068c14487ef040e1c24135403f869e215427785691e0e137c33d86810a2e129c01e87ad0f060a242f08709276e09aa004c855028213bc24d84f1043e131c1e583cd09b60e9c3da91232372002488890d722f64584028815d22864d5c93187fb0fee0b7c07181d7241e0a5c016803f032e075220ad4cf191a480485243eb81660efc21d9132860302cc1e5865b0602)))) (q (q (ReplayFast.packedGroup 6 0x40e002816102ae0094081906b09de15d424d82328863013c3d6423395ee4f42044c0890e5e08ca081c0250aea210407240fb86d201f2072d103020603ec8454091818e031421840258aea00142788025012202e4033836b0682039421bc7e10e5208542b480f723ae1ebc81b86e681ef085445a93dd037e12ec16740e58aea00142788025012202e40338215068203943d787630a9e475c9ee80e78ad2119407340e58d0e009205cd2d50fc6181c2798067042a15a42e0840d09ce1ebc025854f23ae04fc0de80fe81230014012836b042a13c41a08575012202e40b0807d01da03940a687ad0d1a1eba072c025000a02e410a85e90fc603b4048834106d601f40b0806709e215d42e087af0ec61eb416b9331261213bc4528af701ee148c29084371835037e2b5878d09bd02e6002802502c2037c0a680b901220dac10a84f10aea1ebc3b181090eee00ae0b0834100ce08541b583c50ad2118c29884650fc200ac965801728ce002a015c0e90ad2019c1b58215068208cc01582cf09c24ebc0df954081bf0014012836b042a02442ba84f101721ebc08492d50fc6181c1a08067078a039442080de81cb15a43b187770f5a14c4356846109bd037e012800506d608540b080910682019c1e2857509e202e43d7856901ca007492f92d50cfe04243f186070ce2055c11a878f008a119c01e86a90d5a1e0c29985af15ee148c290857f111a10dc65993c501bd10de39c873b2369037e65980df19f903963b192d5240e1ddc2988455020902e60028025086e02441a0806b0ad60584033821510661a1c072946709de005c45280b90792136c8e585b6886f00142e0802481eb1f8c0e380f481db0724076402b802e065c015414d842a0d040a64091807602441dbc6471e010ebe3b1854b26810c063b287de859314dc29a8ea085131eb411c40fd8ba64c4a071c56b206d00962778005004a038c061803509e215d42b480fd08ee115c14487a10c62126c6c987490a9e020c059813f059200b40318f2b075d0a2627885750f5e001407180fd08be11dc2b4802509e240dc0ad8631114a10ec37587190e3e0a24795865b02fe055c27284d300f215fc447889123b21f3439e86b309ce418c21b40fd804a0edc07e8af70cc61d2489f854f267e02cc27391da81fb0094071856909660c0400280fd0186077c0b083af875e12821dbc57509e203f43d743018ff6473403192ec81fb00143d0848b004a038c18084f1000a18c4263815703be05fc272807922ea43448ad80fd21da4484887872f076e01942fc919e860347347c440f78a46077c0fc85210c0218bc2ec81eb03a9038e00283810ad200d401284f10aea18c407b87af060211dc452840d1b261d2489f854f096602cc273813f0b7603fc21d946b0ce24c848bc86e501c612f492987d90dd655fc2bf888d11c21e1c60f4301891613c407b80250c6200142908523096607e40b08301075f009c5f5430187d6134c2a087392172350207bc02509e218c400287a101ee11dc45284b302c2139c1d794cf1e5610ec833857f111e4764054854106010ebe2b484e708ee0d040bf857f111e476421b88172a3210ec2dd84592262202414a83ae8b7702cc9f480fe81ef122c01284f10c62148429181f9000a148c01284f10c6214843d0817f0966134c39c857f111e47642738437102e16fc26d90d501ee4402291d0fd01ee42d2290d0d101ee43fa272cd370a8232fa22cc4db08b2056a269cd3d0a82331a03cc0790a82184c69e42058a72312a076c72505c1009627380248117196c2904025804a00141c084f1068215d4045815709de081407683a7a20e1cbc33184d30f5d081607884a9040a192496d83f7074e1392102c4a908be03c401a8569040a135c031815d283e446ca44854689af5274295872f0112169c8f59498840b15a41048eb307ee0812045c4ef004a00141c084f1068215d40b0815720d60244835849b0952134c3d7808b01db018c272936f02b9022e01a80ed0112441c045807d07921ddc9c990df03e21492269c569206e334c33d832305320f241da44a98ad203c4254806309ca1494355815c895303c429592ed0c0e14921d3c5fd02b90c061808c48804b139c01242c58026065c295820b0c0208020ffd11b02b900960ff8097004a07fc00284f1068215d40ebc2c5006a15a420687af227e153c33181d7027e4ea4a4480ff03820572162ccd3058a0c8c9ee402583fe025c0ff802508ee00141c084f1068203c42b49131264647bc26f8161094e0e9c3d0913f03ae45e437243a789e24c8c2bf888f23b222348ea856909be129c00285750f5e533c1178071092e0e9c05485410603312c4258c3885f70c8c10c82df0e3a00f20ffc4ef114a00962788575004a13bc08280b303fe0b1417d422b85c208ac16f42fb8f5e44fc2a7866323b64cfa162c56b206e334c292822b852e070407f41ff89e213bc07885be83af065441540718ad60e041a0820b04123acc0cc88c305120714324807081e3450c294408785c20b7c0ff93ea804b00140828025058a0584a9284ef0702075c278834106fa087c2ba8af70afe223c44887cd010e08ac30880f10f5e0c04375871d0e4a16243d685bb03324b340ea802f251a203c41b84a90e7a1d0c15582fa86030b8416f8601228e0c8c14c87ad046903c62b5872301e1) (q (ReplayFast.packedGroup 6 0x30ec4238c3881cf55f464040b9839a47aa05ac55b09a10226139827f1b49012e13f8dc2805706b40228172804b15a41d793ec802b446c0a14005800a0d0400a836b0706001400a802b01da00942798067042a15d42b4868d09ce13c43d780b90a9e475c02580e727ad00960158005002a0dac1a0821501be01f407880ed02c215d427887af0f5a05342738015042a17a4002802502ae55b40b0850900ce13bc044888d11221f3405a9317161102d65f38b9716ae0bdc05a40f1802a1a34015c02b01e2001400a8067042a0d042ba8569081a13c43d7866d01721d8c2a791d701d204fc114402b800a0584078801502ae15d427887af0056009428480fb164900ae3b1816106d608540a686470eee00ec015810881f70054012800525aa19c40f1808a81e3001412e801500ce15d407880b904ba0dac1a08687086d03c600280150f4205842ba80f081f30f1418040f18ad6019c10a834126361a1c419814d0e32191c01d806b053a4b4427783c90936199426d91ca81bf00ec1db92a6816b2f9c5ea8b97289a2d5a045cb3d29162cba038c1610a1100562738025002a01c404580df09e21fec00281610a120d042b4843b09de02d407882911011022e0458071004a00140b0850902ae005427880fb09de18c40f240c1818245540f090bc818307dc20a408b80e200140b0800506de097400a802503b62c2a038c4ef004a0054002815702c2142407c84f101fa03ecab685750f5e1fec2b486310af62234319885901160304206866d0a9e51fc99f847700e103062ba8af70936030207ec01501f210ec27887fb000a058401287a1102e2c2c277866f162e18c4319861710b2557c20f826d211a43641568b7081f72d145ab8097164d03e6277800509e2058400a80250c623cac58540f18a122c9458b8485021613fc5c1859916e1037e2b591450aad030638480c0816b0fd42ba838d15ee126c8c991a321ae0f6406040b38a6e067a04fc67713e1025e33b81e2811709b45c2408995ee15e200ac005002a05840ab93e306de0d4c01285090112030c04584ef296e1214599408b822e01c2044c4ef000a0d0400a9379011213c40788005002a0d041c1836f06a6058405a408989e200141a0801526f215d41c1831f06de03c424d85690466235c9019179264210d432180f91039021ea9994252a2901c659584ff168100562778071002a00142ba809702ae02241a0808700c60e9a043c529010d02261a0836901164d3403181c3220e1cbc044865b254e0c62045c71706e60b842518323052e018c0e193dd0115025e01a8071002a00141a08575070213c407882c5010e018c1fb852b0b56180426b8eb30ada07f426f4087870200d40438201041205743d781950bfa44fc324938280e3005404b8015000a15d404f807106820da40e180b30e2e139c0eb40b3845602cc0cb820b279211a205ac0250a1215a4371923508ee19c43f68b2480e3027c00a857500e202d43ac86012792151a05ac071013e450c00a857504163acc0cc80b5246a1ebc89f8f8509ce167205ac00507020d048a185692262181c0f4810680e300141c0809f22860054012825d0ad61e847b988c300e20714314849701fa139c05a8b09162e15742428b1116461e9c58d40878ad6021a04fc0150ad2082404f83cb0bf644c204fc2090eb20572043c20904ba07fa00ac005068215d425980df06d2021c0f680150386018c12591070e5e022406e83c900fa07c43d680e309da1eba00ac22d002a08041049363000206640ca862101f600f43d78413013e41ac964928300d907b62598087000a0d0406f83690aea00d40f681c300c6092c883872f011203741e4807d05ae07c43d6815b09e21eba0f6c0df040208240cc81ec845b1c749ed40fb8ad240dca86822e810f13bc2ba849b01be08b40e18005068203ec9e4808724fe188c2e991790f5e44cc3c1408786820da412e87230c52174c04340fb806a2bdc2ba849b01be08b40e081c3000a0d041b484b3004a082c0cc819701ba0bec07d832f05ae00f41c283a5052e19c4ab684170a1215f444688e11612513c592422d81be08041048199045a07b204fc2530e3a00f43d6809e84a74f6c89d8288845b08243108201033210041e385690b5e3f94901934b086a1e34a8683a483db162417040df896600141a080df293a07b4031824b220e1cbc044922d01ba47ac2d3829d070208b20f6c20909de12cc06f857509361d64254414380f618a206fc4ef0aea126c2b4814322864d2c46b920308de190c06f8f84828708243ac85250465040e23f8bcc81e707ec0f6914a80f31d8ca1f8553086100960028079004a06ca03cc4ef096603cc08184e709e2050c0028341004a4de40b083f5091618c4a2a856903ca533c31884e504a601e41b7879908be46ba079c143004a040c002834101e603948e1842d087a4de42b4843b027e16ea0edd145108a079484d81da84a7533c1f585411811050e0818025000a10341a08383063e15a4190924d06de0d4c0b081570286030c9bc83f509e20df424594cf022e112c22a41438206025c2068569000a0d04012937909e2050c0788474828712cc0818005004a094c1a0937907ea0df4273816107060d4c0728477299e19c43f684790a82045c0a1869d1bf911562bf8117111a33ac677957319bd08ce24d80f108dd) (ReplayFast.packedGroup 6 0x16fe1438b0e8b77310c16e8c3a817706242ba8e0916ea122c342857f1c1a22348ea8ecb1be216ec0b8808585220d2c0998173267a0ae49808085017516ee2ba81710b6b3eb404445af82be2fba2d5c15f1895168e2d1815f0b560a0c29e8c09283e3acc2778497892e509a2d5c5a30b4b057c61e45a3800a02222cecce1050e2fbc0af8b2a8b1322341b482911fb231322b9c68f037115b670585390f9615b22b8ce0b04fa36aa2b6c0991b49145e28b8df08aaf049434e40d783c6035ca5b45478a7214d470c4541866e048229ec27d1841145e13e8da286f7145c1bd8157245114ee6268c210f7e312a297c54f07ed14b662f87b9184514ae32881b88a53367444245259902309c63c8c7b013248442dc4523855a3092290cb491a461ee46b8451782aa145a20bc4170f2514760f480888a2f0dec0ab814f09c309cc58a43cd96460264586437b82aa0f32162c6f105890b5e17782d6807b0dec01e44a78a9e198c135444d8a72317a224c6f12149103e29a8c9c856f1bfc445887f056d0f360a782872a850ee6143827117050e1e19b8386860f0dd438893a480eb1d8c3c5911901b201d212ac65f0db20952180c0ad0cc6153c2f642c181aa524214dcf210b5a19a2014c169005109ae1a588cf0d2d016614892e506960de436d805881b71bac9cd40d781861d42053c0a70cae197413585b70d9a0c1a053c54f2ab63b4c14d86db0d061b02024c34b0ad6153c3b1840d09220c0409f80d701b6029c016910b0892206432b8049077216dc2b9879b0eea0b02180c56b0a9e1d8c206849126da1b8c09f84ad079a029c2268819045e16dc25388af0601016636684d90722495420781c903b101362e7856f0a9e4db42568681009a08bc02c921f03d913662a7804d081e090a0fac56f01c207d21d1c3790f3a4df426c83a3062613841c8840f007913863ce86c724d913662d286830a79135e3bf92170bb60b8a186c3790ad60c343cd86830cfa0a6c0ec865d060e09aa186c3510aa61c6438f804d04d6103c32e829a83eb1a1c1864011802212ea015c3510aa65104015414583ea49c40a244b1863610de1918295049d0f5e2d1837e83631ed4258402982be31f427084d709b206c4014843702be05545ff8c6d1fba13c465140b9aa3202e2014c43702be05545ff8cab18da158c01486f305de19c4a198ef311ce0c14199883129ce316c0d7941e8363055428e83d70a2e09f40d88fdd09e237721ebc15507ae147613e8cd887af057c816856304fa377c28b8db900520bbc1eb4517a6a61cc226cc15f09b1143e0cc820a83e71e740f944f3869e085411a91f106f21d947cb81a104461a0c33e82c70a3a10720d1c79d03450d0e148834f0e42090c0ec8342876b152c3c183b50433086432241e58f3a079205cc215017113b61ba9252897711ec7f0418f8846063a258d43f276627ca220c79d088212ec33d857085ab0a2c16a41d7869e075c369831b057907ce1bc88070a2a517c3cb867d03e502e643580b883cb486c38892f10a3e1454341867d03ca00f436784b10ef5137e17a94e289af135c0af8c7c89af057c26b84df195d13963ff8eca877319ec1c7822f0b6e0c1a10bc21728710a667fb802c836309f46dc419383820a640c941a3a92e0d3c22081b107720c6c272926f03461df2272c5170cb21eb43bc81f30d61084620386750c96084431d44e182be0a0c60c44dfa85a13661388c4689af31f413e8c3089a7562c37888e70f9a214a0a1c60102851346386852e8053158c1ac86f305de4fc4a1980c311ce23ac12c88310fa206bc01482d285f30be4a7744cd8dfe1a2a25ecfa5277d12ee4f9856f0b6912e67ff930889670d3c32f878e895308541b88878894704cc1a6806a884b078421282ce8943122c5bc44798a724a721dac6cb0db20ed2044c089212511d613e8ccc88d301141114467815e05ca1ddc3bb099911967658db288c756b46e6445986de0cac985445781c206eca3441d7868e1d943ce86d30b26525c32c81d688ab56b462544518cbe1dd432c812f26e20ed2225c21b074d10f635994fc862b0c8c18a82bc88771b4c3d14437842a1cc221ad1d9066e53f43b986b30c8e11446064431811e05ca216c647121d105e74586f11cad10564458bf282f30924196817887ef1ea442b43eb866a0ccc5ad43cb866e56b21e2c68725ed0ede3439267269e09621d7c1bb040d0e9e1b892b88737035404ac0d90059004604a8010870f0cd46f3437384fa3092198c27d18450c861418c068633211c5f942fda6d6094a17dc0e10f150b5e97d91c0858b156c9fa8786852f0a5ca8b42ad8916172404c4297a84a5492078c53701e107361e3825283471b1c01e4193839a1eb411c82370432064c0d1803c8513184c123869e84a723842b4947f0f12149c8f24233890a3212116c19305f908ae28f87d28453122c3a541ff8696189a0e2c55903890226143808883e71e740f941fd86e21e520d8c56f036107c619187fc83df1cdc43041ed8ece0cc201fc333007d07a6002853a83cb1c2c1c341e1842a17a20edc37103dd075e3ce852c838b14d425c41c386b218b20bcc34702f1067e1ab835b06b233ba0cbc00516c5057629c833702f9053619b8c968217157494c41078a6e310207ec39d0736136207dcdfb1a9237ba078c50d287a195428788da81db))) (q (ReplayFast.packedGroup 6 0x47641e644bf806e03ec1bd849902d20014584826517d912d61338bec8933058401b449780ee32d20cbcb23092e2c6a0c6c03702d2063401b80fb02c212640cb84e72a49065ea708267032d126601b818d01f6058424c84e7096a14d4284906f194112d6a708005013e12861338b6e8933001407d825d0ad612fc27394cf08f21264a708b1a89331574a708497961a15145904479a9c22c8a23ac3630aba0524a5b88050a6a23a4a288ca0831b00dc07d837b031911c604f8c04831b05a4238816109ce063404f4471800a11c459a826519a911c60b08c050ad612fc0b0800518062fb422ac2ad161102ae3b280aa88a70264664432d96be15145d742ff84de212213ac5391805063629a8bfa806f00dc07d82710319088629c8ca6831b31ec0af8188809314e429a8d10806f13c407d851d02be00dc1388c7a806f03ec0c6851d02be0124138803683c706d419680aa806f03ec2ba87b706c615746408c7f0a7252dc2bd809f1126320c3e7803709de31d4309848503c631dc327828883c712448d792b70c510126024809784e203ea024c0fb031a14740af804901f6139c0f383630aba31fc63b847f1172045c44987cf09de31d41448653184e09b4607941f092e3aca024c57500920f0c64181e7012d06361bd80fb0a3a057c1388bf4830309c41338cd081f7006c07d815f187103ee00d80fb1bd2058461c40fb80360a1c5b8401b80360dec07d81e302d2041c110818d0a7206040f48fdd06ce429437584f502c230ea110c18d030233bc0b081690aba14e40f48b85091615f4446858923aa3b2c6fe418d830209d4110818d05fe05a40f4418d82c2063217fc53506ce3f7485286eb09ea37ec4998c3a84eb389c4998c4c830309d40c082fe889f11fc25042ff84ea3334677855b0f7205a45954275844205842ba8c4b189a063424c83f70a5e0d9c29a82450a2a146462092e708fe045c06184710a0a1bea110cced12662fba107c48b0aad078e07d801b033f1e94486418d98965094621412d8d2a1a6c02d40fb81f60dec00d81e3044204b413a819f041e063427e82fe831b0634107c15f0aba0cdc29c876b08aa1d546208149015a1244107428f913a3ef43a9418d83d2113c2dc8291111e4764a7e86b3031a1d846048281161d09d6110837b003603ec0f1812d19de16bc19b81b929e22fbc32385910b1d04b6670947b025a16947068367026228b429c875d16ea07a400285b9093a55ac852940b290252dc447937705221be437e86390246047c0628875187a364c3b08e010d6603f425a4221803603ec1bd81e3051e088413a8d4908a60cdc2ae95ad1bea0a0c05686351a65114e13a815f06b214e427895071889113e0f483590a7216e4a40888f024a47645b994fd05021acc3d18d3284eb07a429c827485ff0a1c5bd427586b252040928d492b3108862d2828f03d209d45ba853909161a74110428f99c20cdc2788ce70ab256b46728fad17dd09d609282219a9237c20f1c0fb06f6078a0aec359066e157409885390eba16e40ae9481111a223c13a8125023e476417f94fd08f220d435a8221051d078e0f1808902be114a096c4fd1c0503ee00d837b01f604b42d581d702be113c2788c451b0611d2227c6d319c20a0c3d18cb8825b006c27e837b003604b40f1844f0ae111d66268fdd1875113e61e844f09e21732227c0bb06b2360ca4081250a2d078e23a8ce0825b057c07dc37b0aea022407d817100361b5c3d188151c16531c5c140fb86f6497404481e90ab20d1c00d837b102a364c5258ced1c162e0c70c85471c2a04c41ac849d090215e4274888d111e049408f812323aa238443a8dfb01f60524a0e8e27018a1acc3af8789281612d441485ef0df218e407e401b825a006c0d0c1611891006e096816906f6006c0968107089e058419f81e90a72561c44691d51d9622443e6888f23b200140f18c3b283a4dd43598195252e302432386150341113e1bd801b025a041c0c0c55d02c2113a096c01b06f604b40c0815f189106061bd801b030216742ae85390af6223c44c91d90fa2114c1a38c3d066e53f4141959d0d66507421a44538aba113e29c857b111e476404c8c208303057c096c57502e216742ae85390af6223c8ec83490ed604b4a0e86b329fa4a5c2b6864f1f5a3802096c55d0a7215ec44791d9013222348ea876b03023eb40f48ecb1be204b46fa41818aba15b41438b5880370dec00d810703020f1e0b08c4a83430a4427686eb0e7a1acc15d82190342090a0c0c16102d231240ba818102c2078e6228b0f0d2231320c0c16109ce02ec3b1855d0aea15ec44691d502ea113c71281e306ce429440d92c70ce21bac061825309ea0f1c8a18df91c22216c1688485229e3ec49e1845302d20602227c16109ce02ec62683672916429437584f51875041e0b08bee817714d4621401b86f6168c2ce801b1896382c143815f1705006e05d815f0b6a113c083801b0bca3114092815f050630ec30d8c08889f057c2f28663015a408c622844f050634f2227c0ad227e1b3436d88650aea129c0af87630b760a441ba92a724a61c8422745e582be14f22e6c27d1b4d16d62d280bb86f602ec2da85cc8bc30a1c5c045cd8b7e15d404485e10bca54ec2e645e182e6154c1a59375010a08c413545cd8312006c09295988b9311fc2ab45b58b6a) (q (ReplayFast.packedGroup 6 0x54041c84245811639420f7cb15019f1e842b84009819e002442a8bec801309140f7855d019e0024a678b0d186e05a461395090506301c940828f1849092e2328dc6848b07bc2ae80cf00122c340b48c272a1256b40fa8c2a83df30d4067c00910aa033c0f7422198fe048463c40cfa99e15742bd888f23b2002406783cd02d209f464040cfa99e157406741ef961205a40cdc27d17e905fe0cd802c801308840f7855d299e15ec44691d501de00240bf8c3706ce429496386eb2736309409284f1075105fe2ae857b111a4754077885502fe0ea47658ef70a450886156857882ff15d412e81708013533c00c800906d607bc2ae857b111a0914110817f196632c4940833d059a31ba0bfc019001207bc12282210aba533c2bd888d11c2223c1b5824b2b0a16440bf86b7282e3282125c1bb221108862ae94cf0af622348ea836b067e1164156852303ee0d7ca8c8220848b533c0f7855d0af6223c8ec888d23aa0064004833f186a30b461986b70eda4f1c3238303296e030c801935d184a164476588330d0e0ea42db9361033a547a110d4b701861a1c3b4936129220c8c14c41fb88aa300a0f7c85517da0ab46014009a99e07bc2ae857b111e47640fd827b001232020fdc55d184e542461a8c2d024230ca0f7c85503de156c0f8c547180907be5fd8c01180615045fa41df8b7230b20eec5391869070e27383a8835336cc6e594171b9d0246048821282ff08846344009984e560c0048c7882b7340c66885451a1104161438b128183394472d8535082e1c12045c35f024a1f742859480810704940e14019818209342ba808b02c205cc2a9871506360c8c14a81050f6a09ac4f986db049e020c12781330ec603a41c983f3048a0062082cffb0d0619f41c881d92a021072045c0c1049a21542ba817106d6022c27388850a2e4b0c36e854b09f6226c21b872b07de0afc18a84c50c620c9414a85df0a3e149c1c98019247611ac23b857f111a224c8ea88e110ce04142c2828517363b2c59941058b3a306c13f815a811715d442a8171020a022c3088631256e10041fc83ff09de4acc46a824d018205d442a8d1706d60d2c1c181df04ae0fbc191831511c61acc97c9525045215ec44887cd0e8a1cf417886f118e5022e2ba817f0a0e0934060885502e204140ba8f2b26d606a4ab685090af622342b68253011506a6142810482ff0934060857510aa05c4082817506d60d2c277857502e20e0c2c483ef08ee15fc44691d511c20a14584856d1d96562c5d24105849a2154082957f182a04f444688e1183630348e08c1e82b734bc8e08d2080ab01549948d2480330d2c36a81a91ada0062082c57510aa05c496e80c190aa15d426180c106d604143d78382820b1d94060816106d615d442a84c3049a056c27384fb075218c40bf87d91e564dac0f8843709f615d415e88e3065e35b493a84c1049609a424d8af70e12041458b417f8ab205fc2bd888d111e47548ec81dc82b72154060857506d6130c0fd81ef02b60ad434386d4856b535441941fba56e18ac95985a70b463dea0f7c855049a03040b083a9299e15642bd888d23aa223c8ec81dd0aea130c79581ef03e30c8c37341ef835210e415e41dd88a63b2c60640c1849a21542ba81710a8e030494381f109ce13ec21b863103b903062ba81710f6e130c26e84ef0c62179429080c103f603cc9b585e7017e07bc15a85ec8a4355fc290827d0b9b0a1c5a144dd8aea1edc26e85cd01824adc959424d90aa15d4148943706e2130c126939a889704e42254585aabe107c0fc90db0b0a425a2f6c1a9087353e400981d283bb1cac18d85750f62077421c80f303f60ad40f741dd817e48c40ee45e7a9aa0a5487a4439aafe35546be8d7b1aca10e46bf45e590ba409a2e6c5750f620ea439584dd1e5607ec9b581f90b5513761d48d1702fe15ec446888f11c247642ce94bf04f634a46958d2105ba32da126d2df039250749ba920b0d4a000406e824c89870d2492144378986409a196cbb5065a2eda0fdd0bd03f645fa210c5391961104644584211749036629a85b9093a22ca046c76506f23e5c1a380ad011a4a9c035408d868e0854056808d0ace08e41e480d90059102ea0590a523ee52da040c1310af622348ea888f06ce502c852881b258e05dc31b85ef0df2132426e93770102102a110c6b718dd078e0f18220813b32847ee8c68811b086c06a8411013a023206cc0d9086d07de6538ecb18e1056e341871f02b504ee206813a83df07e40fb90c321b242340f790da88a7114c65b45bb8de2358a15dc291074e000415d45938f3a164a2dac5390f964a5a2d7c6c904990e566b683948b5746fc8d384cb224903ce0798e1e8a47148c63843f3a49e0fca2d2d1230996468a2d1c323052a0e4412b459d968e222c5ab4591a3b21284ac18c251866522c61b45899e5618cc9b58a05080515e613f8c348ae30cfc985456d84f22dba2b3c215068e53122a3c5750fc914762ac848b27ea413228cc60b26b111ce3b2856f08e500f6390871b0079145e3d08884806f03ec01b818d02d209cc03f44ed9bc6522c6de44bf984a522c61944a1ab0a32c224ccb211fda522c37584f51625063607d84bf006e063424c84a102d20012250c1690a6e04d405984a0893303ec0c68537097e04d42ae803702ea12640b480050ace) (ReplayFast.packedGroup 6 0xb0404a425b89ce001a0d4c55d111a47542c0814706be318a0bfc00709fa006412d800702fe070c0d482b504fa0af2181c28717c90af6003825b003205fc0e181a909ce209cac385391bc6022c6de42b582c2157415a84e7104e0af4ac3853905e3022c72c42bd976a1ee474b42b59b9a2d7c29c89dc835322340d4827d111a06a4003801902fe058412d84e7057a209a0d4c8e123aa001c00c817f038606a427388271d9609120d4c01902fe070c0b0825b0351070e1a482b500024dd20d4c547035105fe0e1801904b6001c2ba82f107e21edc19f84e707520c0c9ba844b05224d44a1b817e8607561c29c8421011631c2178c8550aea0c0a0e1c8550aea1b1400c92810385094e2ba87af0ae2094a0e1c2f1111a4754447825b000e0c1476581c2860b476404c8c70860715c40b842f18032096c2ba8c27067e15c417884590f5d0bc66138571111a475400384e707de3b2c61241a98aea1ebc2b881a884b7001c27e8009800e1b7400c82c311360afc18a831b052a0a4c0ce839304b5001e004815f000d09a644688e104f62d044458b2e800f2154003826904fa0ab2134c855000e09a400442d784fe2cc215ac34905224d442259437247e00b2134c16101b72cc413f8cd08183396c008c35f2a0d001e004815f01b609f40048011000e036c14780c1104e0bc4134428f869204cc1488371072a507206dc00902be036a0edcdb31b8617246e340db8012004400380cf051e0584278882703b6036c107cb5f041e36ca0edc3790eca0d24099829103b6507490585ae851f00240088007019e15740608827051e058416b855d111a223c8ea91d91d96094c98b82b485af16e42be848b175d0af62ae888d23aa3b2c94082b59cb21ee45cc428f8012209c0b08dcf06ce42947ee86eb273636ca067c1612a5103062788010800f154c0b986d320da352c467927b0bbe001a008c01104fa033a02cc08b04f62f42008c0cf06b20304008855d00120164178857b2902223c8ec815f0012006441381251016537202cc0cf01820044004815f00b2209c134853504d7375c0458db684d30d64a408125048b0a1c5ae40cf84d6033c06080110012057c0b0882700b2036c29a82451d05036e2ae80db0af501660af805881b722348ea8ecb051d033e06080110012036c0af8161104e372c0458db300b3016404240c1819e09f4067837d002215ac83383790aba00242ba80c105e21edc2bd94870f2e223c448867d0dd647643e685b704d21acc805815f003109a681d8de31b7a0bbc3a040c1819e0044004830d018214d429b8dd08183057c0b9808f061a154c833855d0aea15eca41888f018621bc1348b5d1b6a122c06042698aba15ec44c87d1111a20bca4180c306b215ac143826916d5033e067826b81b60042067c0cf0022419c004817302be0584186808f04d60a3e13f8b9881831a1c060883284d754f41af94b7018615742bd888f10de09fc075c575175a11fc3298429080a0f12067c011019e036e00481610a8d033e00890670aba00242ba855302e6057c0b0830d011e2d7c6d98dc52a7a370c245835f24f252dc44780c30d0e20cc43780c1a5ee1c7c20284130852191c20e40118022033c004815f02c2006413e818901b64a047ee80c08023033c004815f02c2004400c818906b20ad49408fdd1b6e14d414740cf8aea033c07587af0ae209f42ae95290af6223c8ec825306ce4294375939b013221a474b425381323a6a075c0cf0012057c00c827d0aea05843da89f30d9a154c13585db02e6057ca8c80db250203ac29a953d175e3944050843f091606f47c740eb86ce15d42ae857b281603aca5b40db84fe2ee2067c55d0aea094c3d78571019e0af417889df01b60b5a178c5390a6a376216bc55d057a0d64a0584ed066e15ca15ecddb1bce37941c38120819f373ca948367019e036c8524253801215d42a9815f02c209ac00c87b513e61acc2ed86cd00220ad494082530a6a375c16b8db684a70d642ae85750af6520ca0580eb911a030c338856904a60e1407592f2856b0a1c5b740118012057c00c81611b8a4a0429a80ce8013002442a801117d90ab61438b28853330bc0458c24851f36fc2248dba849b372c6e78dc703df0d9c22440cfaaea372a004c55d00220024616813d111a2384067824d1b0630dc612888b09e230ba067c55d002230b409e88990fa222344178535001230cc0f78c37019e309c1418c07051e30bc045928118490a3ea4180c306b2419c2b58c2504d356741778305076d07be0088c2d0a6a0d9c85280db097d066eab28dce80232154008819b002221540b481d984fe2c22053cca909de3232008c27d002200240538ca118f205a40f7816916360dac004801903b2087644682d8814f004400480a703de05a464181690a6a0d9c85286eb2736318c7ee84f118f507be13f834b162a1ea498540a78a6a00440f7816904fe029a0ecc8e123aa4f14130821d037e076418a41ef990631fc1b390a529160476375939b18c5029e29a8b2500322c84940951c802309f400480cf18f2002442a8575002203bc06781708023002412681ef02d231fc0088c7b05ba318c9408279181d00460b489610aba14d42bd888f10de08fc83380a718c631dc1af94b72902047400884ef18e900463298010849b0de43ce86d3101a164c7b385150f32))))) (q (q (q (ReplayFast.packedGroup 6 0x7c645687d481b71aec06d41df90aa02220e0cc831116318a0cfc88b239e211a0c1c2e705ea31ba0c0c48b1645056e625851d164504763da877f242e176c01240db85d6060a05bc2710a79025635294a880b3007c34382cf081a51aa024d417023a1e2200cc125056d001e04a85350a66006402c829f000e0dec00d80b709fa012205bc3f701b613f405b40db89fa335a05bc2631a05025614f8007016e00641bd8094816f0cfc02c938d00320a7c003837b0036058423840958302006a00cc29f000e006c04a80b7003214e40b081c081ab3a6c7ee8e588033006406a829f016e0d2404a800700360d8c01b855929c252042bd8125111e4764131815f176e2e64185845c8033036c05b829f000e006c02c80371a92057c00c40db853e02dc003801b006e1564a70857b111a057c2528b6e81ab058405bc09500b202dc27e94ce816f0a7c00380b700b203546a480d501b60a7c003801b006e15642bd888d11c209c46e98dce81b70a4414f8059000e00dc19f8f3b03be0da4148888d1fb230da06ac0d5053e001c00d803701b60d8ca40812504e236ca06dc19f00b1035614f8007006e006c1b1950701b5025602c829f000e00dc263801b012a05840af92571b0613f412d853504562d94137819a812b016414f8007006e025406a85330a6a20340ad81f101a209f40f341f180b20a7c003803709fa02720adcc2d186e03447ee8c2481ab03540ad415d802239420adc29f000e00dc00d83632902049402c8c25013e363c61b40db813e36fa04ac16900b214bc14b829f000e006c01b943102b5016602c800706f6025402c829f000e0dec25a801a812b057c0b08d1c80b3025402c829f000e006c06d853902ba07060af81c104c609945db41c196da09bc6e6415d81b6025402c829f000e006c11d826303b9036e04a8059053e001c00d8363006e1564a70857b2902223c09291d901b60d240af815d04c62edc5cc830b2b0505765ae8b5f16da10f4a0e40db853e001c01b85590af6223c8ec801b012a01640e082630132320204ac29f02c20164003801b012a05a40ee82650a1102560b4829f000e00dc2ac857b111e476400d94e1067e058402c815b283a1acc58695831645016614f805901b6057c04a80d1000e006c01b84c70436098c612808b1865036e02c8095053e001c01b801b01b6098c0ae808b04ca2ed20aec0d104ca2e6206dc059012a0a7c0688007006e131c00d819d01b6022c1378b6a81b703441378b5c812b05a414f80590a2e05840688007003600dc04a85091f1a033e8ea821c812b0d8ca408125013e31ca02cc29f000e00dc2ac837b012a0164067815d01b6057ca76415d853e001c1bd80370ab2025402c8161019f2fec6008bed0a8a300a02cc09500b2033c0af94ce819f0164067829f000e006c04a80370ab215ec44791d902be07c464e8cb11866057463f41f1898e07c4131852483e330d46168443184d01660678095053e001c00d805905fe54a202cc29f000e006c01b80cf00b20a4404a855929c2065c196876104c61acc1b68b6c819f05a404a837d03e2033ca6741f1853e001c00d8095006e1564a708161032d025614f800706f6006c04a81f1045e057ca878bf4845f07c404a800706f634720f8c29f000e0dec04a801b02c212d204ac29f000e006c133829f000e02540af801b03e207061388c26812b07c414f80070036025429a81c10457098c1328bae8383025429a81f1053e001c00d8b6504de371204ac29f000e006c01b81f100b20a441b1834b0ab252dc2bd94e10186223443d809504c62c545da8baf0ec2112424e920b0d9a2ee41d2822f010a15bc37583bb2261025614f8291000e00dc00d8b0d012a04cc0b985530ec20214a8d83750e2a0e3c2399253038208aa02cc25b0a6a09ac02c8b9f04de394202cc05901163a0a12dc3632902538400c812504c62e620f8c16903e105960b29481024a31bc2248c7283e30a7c0038161003607c4a928509117e032423a41f1853e001c00d816129c212640ba8b2482cb142c29a840f0fba31a20adc363290253840928b1281b7056c68540d5853e001c05bc267003502561b194e116d611245b7401986c65384a40812516b9002613e8bec800f001c27e80d5000e215406d837d0012057c5f68c01066a0064601954b03e100660af8c010aea03442738bf317fa0d5417786f7016e025430a8bea8013036c1be88550aea006400481c302e100260b280db06fa096c0c4800901aa2154134853904f62cfa134c55906fa15ec2a3826882cb036c1be825b03121564004801901aa215466e8bed0a720cdc0e18cdb02ca333a06dc0d510aa036c0b4815f17e9036e06a885504b600241d48559049e036c0b0825398061ee4584424f97da058466840d5800e13f406a417f9d1a0bc474b40d582fe057c06a824f04fa0c82127c00702fe057c0b4855d049e034411d857b000e05fc0b4815f049e0a440688371184e22344478fd923b2151c129424f84b605fc0af8169043731fc631808b18f506a66318ecb18f50356003817f02be05a42ba825b012a03540d4827d053230ca06ac29103764d44a1b946f005a035410d85e8835308ec2ae819d0af6223c0d491d901323a340928e58833b372c6d9808b1b8d02560b486dd110a4b0c44d82c3057e0c543da831b052a0a4c0ce8391049e) (q (ReplayFast.packedGroup 6 0x2846e6833b08c502860a481df012633442ae80111b8614dc13d8b5f090215f444691d5026a369400480a11b9e4c5c278824a812705240ef804b04f607b423f850d01e215740498b3083db09ec0f6814904fe2eda101c5590aba34120f6c27b040613f40f6420f88fe16f445c41ed801200440a4827b0882012c29b81ed041e2ebc743815d026a1fc411e8e02841f07b42dc888d23aa3b2c447886f0012012c13d84310ca612ec282853702922eac7268e75026a4c5c6ff41ed84f605240ef82d681830304747404b8292004413d8bad029200440254149841e09ec0f6827d048a0ccc0a4424584f609f4123414986b2157445c888d113247543e88149108e529c061824505e602249ae85cc848f001c7e0420f84fa004413d828716c507b613e81df04f60ab20dac55b056904fe2ac876e823b2f2c1378e1481630b9c5ca40a182be1c1a04ccb3705862cfa02cc2631715013629b9586802309ec050818900b2013404c8dcd03be33445af80110aea17d43f98da48143013402c80991b9a001c6d683271b9614e413d8b5f03be3344008820f0bea1c444198da4813309ec026805916be077c6688011001202842738dc50a6a538404c8da4814309ec026805916be0024008848b03be0f041a88cd10aba06742bf888d23aa3e6c6d288b100b201340ef8cd104f62d7c2ae801100120f04245857f111a47547cd8da5033a154409985f3050a4d44691405981420164026827b03be139c16c8b3105d22eba050c059009a09ec0c485590b72028405885c3023a13ec3dc8e72823b54a44ee40b1976e09ac5d740a180b209ec0c48011009a00240ef82d90b722ebc2bf847703d9016613f8058813304cc2a8847309aa20ca02cc011023a15ac44791d90eca013413d80090aa202645db840d027e05cc05880a100b202220cdc6bb0a99047613f827b0312223c8ec888d23aa0044026800903be001c5988b8901323b2c5db8b9906a204742e7932702e6028404484d92279047644691d5111e476404c8bb707822ed40c48ecb173215442ba8baf0d7603641cb811d1756123499f865d04ce11145ba411d87a6141a008c04d002209ec5af848b0afe004402680071b5a00240998575111a223c8ec819b036a04746e28a391b99066e008804d04f62d7c6e781df19a241bc6d29317033504761a8840d0aa204cc278811c83530bdc159401184fe077c026947b04f600242a88133000e15d45988bb9058200445da87b5287e27cc32e86b3048e23a4439813d175e139c0c484d30351091e5da958b048d0b060038b89067214ac5db4011809a09ec0ef947b09fa2ebc008888d02790046026827b03be2cc45dc84fd175e14d4470945116ea4c5c5cc8011040713c40c4404d850e080c13e827b0012077c0038b2916b615741ac82c116de0bc417f8b6b0a3656245b6884306a247540a4857f018611dc02642ff89fa080a178c27b04fa0b045b781df16520d640038b5b07d622643e888472b120dfc5ae8b6b05e61c441708b4303760222160c27d04f6001c5ad8009040604cc27e8b6b15060b02096c5390259091e0c48025881a0092101c28704fa09ec0ef8b2916ca15741ac820316de04f40038b5b111e22648ec87d1147256245b68b6b07460222101cb650a6a20941ac855d000e0fac446889d23aa23845ae81490406091c98b8b5883db04cc2b781ed081a0d440b983cf0b9e1f1a173c0d7174d0b0e46385b8858306d40c442b586b605f213dc15f001109ae03b81a8816f0d9c1b18e0c801300240ef925c801302dc613800901c20ad20fac7d1063102de0ef80b724b907966388a3918d102de00480e1016d06a627d8baa8013077c2ba800902e1039e64b8c992a963252004c00904d609ea004c00704d631446138339058215740738c772b5a22e4640888d23aa20bc00481a918fe09e4607845728d220cc63181af0dd60d7c14682eb05a506a63c081e50351002613580e718ee00246138c8303ea13f463f41f58a6e09e4a458c0f26ba318a073c1f5000e09ac6288c270672320c073852b1901039e004826b0ec6039c24284fb18e9039e1358009000e15fc44688e109220e240738c7b26ba0702160c1df04d62fd215ec49102190a662d488b8852f14dc5fc426b801209ac13e82970afe121427d8c2884f70ad461340e7984e0a6462840d785ce020a004c1df00122fd461382b50012001c06b95250aba31dc6138279181e15ec44791d901ce223447091d5057a488422b879d04f613bc10d42bd990609840dd82b798c607048e0829598f6079e2788c7e8013035ca928009052a09aa06bc1e7184e035c15ac2671879035e0fa80d6853352e4607427b98a231e463f86bb11221f3463a86130e8a1cf417b82eb0dd6303ca328c6283cf0ad413540d78532077c13d82b519062fd41b381e701ae121463d8c750892141463f42b580120a5429a827d18590a561ac855d066605f417382948013077c004429983be124414c81e719062fd42bf888d11c2513c338836701ae11bca288c7b187a1a140e08c7f2762102a14cc27b0afe0a5e44c87d103be0ccc4238009294e0a5617980b7052a4d741b9429584fa301a13dc00718a209ae003833084d344f41b893a5005909969288b2084c72a0c5e4425b976e067c5d3422f961a099c58741df82ae05540ef422b964a2c4458a8a831641) (ReplayFast.packedGroup 6 0x1de00c84fb012602fc2ae800902c203ac090807701d700240758093017e00640b080070292314c58b8c8b067250942a58c8902b622ec646415ba0de30fc1b5935f041a31920a4c00901d6024c05f801902c203cc0ad814904fe2c8a0a4c175090a15fc44688e1068a15740b081850d0a374c0c381492615061e2738c44830b09fc592415b82c232c41a2854b02b622ec659415b82c22c848378c4926164d7c6378fdd0293139c1f740f389fa0062075c093017e1574004816101d603cc090c7b9162d03ce0758077817e157403b40eb801205840758279182103ae04980090032058400380eb01e618c4090814902b609fc585415b830a186417b9134829309e460d41218aea248ca2281a50dd2069c8dd80130b364afc27383d115ee126c38440f3801200640b0942504f23072075c0930012058407540bf803213ec05f8093001205840ef81fa817f02fc004838b003102fe049800902c2077c05f81df001200640b08bf7090a5094600857f029222344708c0523822fcc09087f501e505262ad8c0481e7077c004816101263014079809f17dd0486004816103be09e45f540f3801205840ef850904e62fba048d1d502620d9c40d80910e0500660798121003230b2090c0f302b604842ae85350032024c0c3857b111e22448ec87cd18661aec2a68a39161a301c61a94e1029230849af84be829300241a28535186e2c343d08148830f00640c3415b81e6048400c815b030e024c2ae8535161a220461a4187800e308a0adc00902d2006429a81210f520d145868149a9c24c2c610413d85ee53d2090c00902c2077c5f680198012058400c40f382c2002200cc27f0032024c58d40198012058400c40f185560aa40e24019803203cc2ae80f10f7215e2078c01901e203cc2ae8093032d03ce0ef809303b102fe05f8252803309fc00c40bda92a07c4a3240198012058404980f101e6002400c8b2102ea157409e888d11c202f4592958b00fd03ce04981df161103c62828018817b22340e68b24803300240b08018816b14d42ac80f0803300640ef80b5017a3224a258bf70aba048464540bd817a02d4243809303be001c0fd855d0a5a1e9c2bc40bd816a006404981df161215740cb40b58032024c05e800703be314c58b80090a6a32245fb86bb0aba03cc2458577111e21d408980b525ba323205ac48b0aba15dc447882d111a23848ea80f306d625a419c881b0f12513c05a80c5018e17bc376867318ca061c7ec935f051606a460840bd84fe002400c85350126077c00385750292056c1b787a10b6215ac2a7879709362bdc05e86eb21e20994584855d0aee22443e68b110d76214a0adc5352ada2c242bd88910f9a2c445928b212916027c3098b13161e1c3c9af82f7161505262ba8506826b2e4cac58b9681e7538461f40198012058400c404ba40a16646014021a40a10545fe4019801214d404981df026a008400c825d017e15ec129888f23b228e41e68479191614ec1b5804a817f156c2ae8c0480970ce429a857b04a6125c446888f0b322c8c23c853b262e0b341824019804204d4049800903be0ea400c87a50586300c2dc888d111e47547658fb50609006604983a90ab214d40ef82c3180616e400c888d111e224c8ea91d910ce32d41b3815b214a4b1c1e68c8b0302132c05f935f009502fe037861707d9008600487a9068a04d429a809303be13c4a18817507060dac0d880f3004205241054021801215d41a287a907060dac0038923017e188c30f81ad0042011424d93d5045d02fe05f820881e7345c2bd888d11c2001ca24819d0eae03cc60b859d17d6538460441b1991a2c5c5fb906f187d06762ba877f033a153c57b419d8efe563c2a7849a82931ea42ba861f0eae008424d8af72b1d02fea9380be826b024c075c00704fe2c42049c1690011012e60e80771821006619c80110aba01dc32881b9191900466538c71196a006464f400981d6139c00480eb009605240038dad0126372c0ef8cd10aba00446e1827b16be120429b857d111e4764a2d8dcd005622443e681351b4a15d4126819d06ea13ec6e58dc10936184c0ea856f10660054375910f05621cf2075c149000e012c6d680931b96371435d81df19a215740088dc30a6e00242ba847f24f21e9c4488dcd0f9a06c413d8b5f026a369407588330d1a1bac0db8db281d7012c0a480111b8614dc0ef8cd11b8a15740038dad012611fc3d38dcd1b9649e413d8b5f026a36940048575036200ac44887cd0d76076c41986eb0e821cf417b8611075e348a025c27f048a012c075827b0292077c598847f04f2099c5a48b7509ce0624045868517322ee41b8832b2441091613d8093029209120f6c49b06ed03ae0a480110126001c2ba804b048e07b40038009048e0524008827b0126077c2ba81b105ae09fc07541138d76127c0898e4881d754f42ae857b111e21bc44691d502e6023c1338b7501d61a3406187bd1731091e0a4827b0126077c101824704fe0cb2123c00703be0524049827b002254f402580090aea06c4101857b111e21bc13f824684971cf425794d0848f154c3b1953d0266194c23f84310852099c0b9840516ea555c2e5424584fe2ed20f8c6eb28c107b633587b70ca6139c337800d238903c60f8927881431aec7034093829200440ef80070126370c6688dad0aba))) (q (ReplayFast.packedGroup 6 0x4fa01fc55d06b2137a01ec291241500460b4815f001200440aa8bf50aba00f402480530476320401f83ad18ee01d463d84f10156088203ac2c318f215ec216925880a7012401e801102aa2fd42ae8009069e50b461e836303460c0463f8c770a6e11fc45c8117111a224c44891d50f9e1f340a3805318f613bc63a86130512191c03a813d021e1cf46078c630dd60dd40718cd305c24e94340819280eb1acc35d87830a9631e2029c3630aba00241808c77117222348ea8147111e21d429b847f022e033406581a318fe04c44b080ef098e047c10d80a504da31e405a80a1022a31d40c78493216a3b5412082a70541012601e801102aa2fd42ae80091906012411d8c81075a31dc24880ad2582027c61e4049990600240248c3d01660c0463b40498012320c2ae821500a631dc29b847f117242e444694bd02ea318c63d86f303cd00f6008815517ea15740048c51068e012401e8c771172223444791d523b201d4640864f252e1acca1680371d965074631407598a200240c281d701e6069410d403d98a20024056808d01f600dc1b1830104761244a5b9481018604942568c6306ea00f4929404980120044628815517ea15746418075047602e404e8c771172223447094bd0092024a04ec01118a201d411d809d0173320c04f80fa813b124405c800880eb0044641815517ea15740048575094e31dc05988b9187a223403a88e1056d024e0e0829480c314e43ae83590aba04c419994eb0afa09044478899061e47643e8903b0546529a008c0110126018429c80e1013a09c4625409d80120044049806101c20274a8b40e18022024c030800901c214dc180814c81c3002410a80532a4a14dc2ae833305f6319c06b84e70f8501862ae80e701c201841388c4b075a3102030c0e101ce0184076848504e200240568c4b187e146c1848c49188613c41618c4481db1574199829f001253ac138857d01860a0c62588991812146cacf87d11892191c07693a9060e1c44a3880fe81c3039c030942d0011018603082711896029c62640618012018423b847f01c204340568c97014e3262030c55d29d615f4061828311321f44423806118e2029c63940e786b2157400480e7285a068c180827118820a6462440e780120d642ae833300ee03bc0738301029a11fc45c94eb04e2223444788931132254462691d50fa24efc85c9553028e529c62485ef0ce61a4c347812d09e231120a6c2711881039e00483590aba0ccc03b80ef047e085402982fb01ce11fc45c94eb111a223c449889923aa1f440a394a7108e060c4ad8c732172554c2f786730d261a3c09684f118d504b63af80570262132408f86f91046102406987e70f82133c211830f073e062c15185d081cf15741998c9918ce035c423889d1922210c2be81cd0465024e008809304e205545f740938012055419980931806065c0aa855b2b5a02745fc4093832e08540298bf90ab622e444c82fb03e900460c380930022025c2ae88b9111e47646cb888d0a6e0024a16800923aa32d4a5e81f709e21282008c093030e00240088c5f012e0594053c3370a721574096863e8023024c0c3809700120044a16800901ce027605680e1057900460048179285a0044053809d299e078ca8b40a7801205e4a16801108ee121405380b9192e053409640b981c202b4086409d801250b42ae857d013a554c33880b9029a227463340b981c20854056849123d64aba04ecca901720672008c0090aba131c27e94cf002202743aa85b91d96223c14184348127024c04b40a5869e152c26b8451069e0ed2049c1870aba063445c888d11c214dc23f94eb018600243c58093189e029462e91c102cb50b463040a5a3aa00243c58c4f1d9613c462c4093801214dc23f94eb01861e2c2ae88b9111a0d3c1ac8575014a06140d387b5110a059404981a910d606541fd82b88353157445c888d11c2475423f8537033a42e413082fd0abd069e0048185042a10ec0ce93c50636352a0cec283183d0636004830118aa063407d8037033a32640eb8c950116319c0d2c29106ea0b7c0978219068506762238fdd11d2319c43980d10b72323a0c6c009030a01d464c8c671fba324405c82831825061e0aa8bf1030e09c400d41878012061c6018337031a2fe4ad6855b032f50b4602418d842a02b48f5828317d5061e004821500a6061403a8bf9052e30145f9847f226e1bcc37f8c0109e22ff20c2c76506f202947cb84f30736191c32f84b10076477a0bac88d111e23848ec81c127720bec640415b8f0a105a0a4c37128c5048619184b880f30d3403c404fa5d6013a05bc359016d0296052856681e7131c0c640eb826e12a204dc3c1088101de10f8076806f0a7c01b401b853e006a049c09b042d002e2b4800a80f304cc03c404f86461e7a00cc767009d00260ef80770012058400c800717da15740758093186903ae03b800902c203ac6154093875a308a00cc077001200640b080eb03be50942a588bb01262fb461b812106ce03cc57b822909c61124617412180ee002400c854b117605840ef8bed284a139c6178c370d0a30ca079c537185503ae03b800902c20df40ef8007049e308c2ae80eb03ba30d40798c330f96516a075c07700120df400c81df049e15240b094251866024c586848b1176139c61b8685185d02fe624846d1889) (q (ReplayFast.packedGroup 6 0x538402b802300a2002407d809317122edc7d680b080af008c0288009016a156407d809329ca53845d68bb71172223458a91d500d90146028837b01260232028c01100a2008c07d809301ee1382028c02301f60dec049800903d2018402880e100ae561c44691d5010a01b61a681e9004603ec04983630bea3b2ca5b8b891732030c1ba80ac80c32fd458a86df18ed015e0708bb729c2342a028c37b00a201b4011837b01f600240f4809300c2122c2bf888d23aa3e346788529050a32f2028c02306f603ec004809303d254f40288057010b09cc59840578046024c04594e1171202145cc40238136015c06580091eba008c27e8011001207a414382c304e22dea065c0110012008c0d18f5d0771015e0498011001207a406582c300ae008c27e8c788197015c04980090046068c640409b8022026a058c53929c22c5204dc0ed00af00440a7805709fa008a02bc0e30012024c0c48d930ab2015c04d82c3050e0eb45e1409b8046026c2ac805706660a7c049857507723e7c14380b1167d015e008814f004613f4011809b01ee015a01fd529007e0b0c68194e11c0502be5db82c3175d015e049952901c6080c02b80e3031216e42be8baf090239da02bc09301c60a7c446888f23aa476443b88970126080ca94857500ae3e7c1d695131a15015e9dc803f9a16538470540238022008c049803f18fe008c1438b20807f053c02b80af007e008c0498c7e807f008c01f805700da02be00482870126038c0c485590666008c01f8b3d01ae02945d2406d81263424004855d03d2364c73e88b9111a475476580a51cad015e049925d01ee03b404980e30312156401182c9007e0a7cac3888d113247543e8805104e2211c2f0800906a204cc03588330d0e015404e8cfd01863bb202ac8330e361c843438351026601b403580eb025e1444121809d059e178c057823680a3024c0718e7d176a342400486df01423822011c0110012032c143803f0046024c071818901960ccc02b80550a1204fc0528f5d00a1032e02b80550196015c0498b148047004405a8057004603fe2dc82d91635008e44c87d10046015c004958906ae01547ae85be8047015c011809309162c52011c0b5007e015c01140cb8126215403dc2731879008e049857f162a002444887cd18f21aec06d854d18c6303c13980231879015e0a78055802203b407b800900aa0a1c01f80570126038c0c4855900aa0bd4199807b166a14dc0be8355014a2cba03dc09301c606241998359011604fc29b80a51739015e004809301c6062402a803f01da0a1c2ac82f5066654ccac3817d11220d4c1ac83550f9a2cdc597828327fe2c9c37580cb02e501560048055007e03b407f80570126038c03d827301423382078c6b3107a109a03dc09301c60624245857f111a022c8ea82031f36028404980a51be10156004809301fe038c0c4953d2b0e22443e6803f01da0a7c03680551a061aec06d854d19f605cc65e83750196090c03d850e80ab03fc01f80ed00ae024c14f806d01c606240508054804712cc01140a186a204cc035821506f2013e4198687009e095a02ac0932a7a5384045848b2b0e22443e6888f10ea223443d8e011be2380c1ba86bb093a0364050854d073a34d40b980cb0dd604bc121873d0e8253440cc85eb01e2015434c909e81974e94a38825e80af024c0718189166224545d6808b0a6e2e64ac3888f112221d43e68061175e1aec08980a10a9a2d2402b80bd16e9015e06c839d093a14dcac388910f9a223443d91d508fe0d8c1088ef109d2015c065851310c6092c37786f501f903fe07680f79b260022076c09324b9039e1ac8537027d038e002800880c3024c5988009011602945cc40498ab2089a01fc03f0126151a01fc03f029e038a01fc049007e024c0088009000a06240718d93050e00441938b3d170208a403040e3809200fc0498011001200140c4832701ce00fc0498009000a038c0c440e784de3122071c3271641012601f8093002200240028189064e2ed47048c7f1b26053c73e86df1a1100fe004801101c600fc0248be504de3d747114049807e3d7401f814f0022038c0768093002200140c480e306660124acd403f81c6004418180e30666024c00880050312039c07b80ff1b2600fc68740ff866609d401fd325007d03de049800503120ccc09f8359050e02aa073c0e70a6e03b46c9811c81db054c28440e7866604fc024835919d9038e04980e31c163d740498011000a342c0bf80e31c1615d47cf40e3812603840088bb729c2342c0a7809319010386a728d930475024e008800901263d740498009000a03361a0934710661a1c05c87e101be013c0354023a7ae06ec01140b9842a0d041b787650ade1704419868701d21f8439480f70dce1254a4d866103a1024e00483bd012502d60f480088127055c0b08009016a024c07d8011000a0ea419382c3189213f4621409384e602d40088009000a0ea45848363019a2c440498011000a0ea40668b110a722c840458b13296e030c05c40cd80220c9c1618b2109fa2c6a05acc4b04e602d205cc34106de02b614880ac816b004459140938f4a024a056c2df05b60a442b782b92416065412187fb0c7a0862055cb3f064e2cf204ec04f0e99024e1b78fa902f502362ba809b02e101d609d8c8c80a70eb474b404986ae) (ReplayFast.packedGroup 6 0x240b0804d029e021c011855300ba20545cb8b2d1fba01645c3404d829e0234026805709fa021c04c8087033e0d6c19980090036023c1618b9f27b20f5c1798b4e811f021c004801b04b64f64424833316aa0bcc0da408d809a021c27e80ae80af0134043802317d20b0c27e8bd4809b006c004814f010e154c0b0805d0b42013402b84fd0012021c00d814f0b4201340cf808d00b22cba046c0870012006c0a785a1009a54cc0cf835b066601645ce81b529020d6c199875f010e042c09881770ab201dc00d823f08fe22e42f8955329d6224c2f7868f0d2619cc09640598aa608541a6813306e203ac03e810900660e4c0e380e90e99015e004801b02c216842a9814f010e2eb459885371fba11fc85c8b990dd603ac89e8032809b156400d802317722d040818bcd066614dc06b94eb17520a0c06181e116ad0106008804d00b205840438559029e010407b951500ae2ed45e483cb17c9015e378887d0891010600d8009029e08541a680870266008c5cb8be91772023c020836c809b0044046816106a21d8c099801b004615d40048087042a053c2d0808f00ae223404983c3009a2e2a049d5331049015e00d802323aa238402b9119026a2cb2047c01b00462e5c5f38b41074e022c5d4408d802201660b080f700b2038c41385590036053c0468b3d17923f7445c823d174902365418b31175a11fc342405981c6209c14f802317ce2ee40a780f7066601640738b4080af104402b4087802202d2040cb23277a08aa03fc0230aea059a038c023194101b6011854d183d006e1bd801a80c3008c29b8c988093008c641401b8022006a01fcba71bd62e5201cc023164900de01185351941006e01b801b04e60a1c0838ce0806f006c0118b412ada2cac0598dd3166a23a44398039165a001c01b85b9166e21940248b3e807302d4011956d00362cac5a08dd311d221cc2dc8b37007202ac59f853909fe121427c8b328073006c011956d16562d046e988e910e616e459b80b3166a0d940118b41001203dc9de850908922cf200dc039003609cc00d8037000e1574030803f1fba02cc6e988e910e601b47638509013d01b6003806d2a2a561a036c0d110ca2e7201fc061006e001c2ae802300da2fa401f8ec7164900fe011803f179901b6003802301a221945d48bcd020604943f44061853e03cc01b801b0aba01b47ee80b31ba623a443985b917862e7c0308bd3014e2ebc0b08b1a80db006c0118271164a05845dc4061800e008c2ba881f227e129c3668a352b7213d201fc3cb011a018201cc0b500da01fc0388039007e106407b820500ee122c7ee83670ebe03ec2ae81310afa17c408b82870fda2234062867323aa4b1c26488291042084c6258c3b187a0cec1b483b0807f00fc03f806d00e200e42458685001203dc9de8c48807f01fc036807101f600e40408287007e058407d8c4b0586310a040c0090102364c05d40818012122c1438d93098e30f41b080be80ff00e4038802301ee3132038c06d019e16ca036c03900da00246c98b0e80db01b401c809f01ee1422036c0390012008c6c98b2480731574071803904e603ec227806d0eba1dac29c833b075215f444791d90ee21dcc35e8071075a0202038c0fb00460eb470b406d80da01c403f8161188101fe1438e0080e3038c0388827188901c63f8888d23aa4b1c22783670a6e045c3f685f10bde1be426480c5018e0a1c03f83c70a6e0d9c2248071284a0682038c077026214dc2ae87f1111a1d7c9bb840723aa4b1c08f888f10ea03ec0b08c4312a201c203fc0770a6e0d9c2248e0909fa04c429b855d0fe222343af9377080e4754963811f111e21d407d8a2d1c0601c607e84b701b2045415282af012101b60118c4d02c2008c1438e0c8073157401c806d01f60eb45bc403981c601fc2ae8131004601b45c2890517062de4227875f06ce00241a788b90a6e045c2f887ed111a223c37c86fd0ce6475443a92c70246047c26493770812034c3f38423099e19341cf820f011e00e458784b7207e2dea036c06d00e209c40308087013e008c046407180462f9c0598bc880db038c03f802300da2e14227868480db01b4038836300da038c03f8023089202360b08b2480db1ccc071807f004602dc03080590a6e11241df405980b22f32030c02317722eb40598b7480af53ec5984051974e365c5ce4023804601440038f5d012600442ba81710046001c028876506f23e5c09986a32232015c003821506f2024c2a388330d0e134202bc023000e01443b2813306f23e5c2518011000a0d1c0eb8467059e0182011c0110012014402b806d00463d741438b2c80db07a42ac802300da0234226805700a2024c2ba8c5f0eaa0a1c7658f9f170d0236008800900da015c046802303d215646c9814f19e60f2c67c408d83d2364c02b85590046023419b95ad050e2e2a046c55900da014401180930aea391445c888d23aa3e7c7658e3080db004402b800900da008c042c287162101b6028870701c60282030c8330d0e027202bc0230126015c67880511eba002202bc0110046024c02b8e3f0a72157402885751712122c3dd857d1b5a22340f491d51d963e7c714405780a2004404981410aea038c00481f3014205c2028c0510046025a028c01101260144011837b0012038402b8b3104e603ea02bc02301f6)))) (q (q (ReplayFast.packedGroup 6 0x12410e80270036008c47093c50041012e0178037007e012c04380270046122c2bf888d11c20a1c0e0404b810e156c01385090af62234470888b173213f4208403f8036002410a834f000a00bc9938087006e00fca1281b302ae0124025913f0cc6475c9eb883903c1012e0048087004e006c245857f111a4c5c6008297050a0b14a048bea8093009c2848b2103de2c2201fc009005e01fc01f8037005e0a1c004834f010e009c00d8c770a6e12043f8888d11c221545fa83672b1642e42058c7f0dd60724368811124ed00fe0438009006e1dac01780270036008c2848b1501020d6c4ef940b0dd619c40294037805e009c0118b25010e01244468899006e475447087d118e6211c765803f0381012604385590012009c011857b0b8601843318074806f00dc0138023050e2c9201bc01b001200140138023164a320ca12804928ca225435680368093008c1428c1e806f51949f793d6805f009c01794cf006e156c2bd888f23b22234470804903ca222c0434049806e00bc01394cf00360024043804906660d6c0da940b05e619c49eb806c8093009ca67855b0af6223400d804918f24c5c0ab8bfa8093009c00d80230b32320498b8157009500de01780270046328465a82c3010d00be01b802f010e01240cf80270209012602680491119013601380fe8093006c0048215098e009c01188e103820dac9e28050805f021c00d802f098e01340204039804e497201bc02700720a1c0178057010e009c01b80230ab201242bd888d112247543e68ecb1906009c011800906c232cc06d81571a25015e0178087004e006c01184c7190601361a28023001208541b0913f0cc65224984878f26b207f4372402f804e006c0719525005e0ea42ac857b111a223c47091d9009a222c004805706660d6c0da940b05e619c403693d703c901b60138c150586307202bc02f004e549407183a90ab215ec447804d111a238444591d900da015c0f2406d81c60ea40138c790586320202bc0e3075201348ec802700364c5c0ab80a8809b009c0118cb5058601c2017c0272a4a00bc2ad857b111a2384026835b13be502c3758671010e222c01381050036014e0a481c906e200249d2834f042a037c03e87ad047211a411a404d810e009ca92802f0ab615ec44688e111160134631801b0012085401395250ab615ec446836b278a2384071802300a3055c010404d8082009ca92802f0ab615ec44887cd111a238400d800902ae50c498b8bfb004e006c60088830d7619c42a693d717d501060138129003500be01780408093009c0118c728083009c01c8287009100be0138023005e00fe0ab8c04805f009ca9280870ab215ec44887cd111a47540118ecb18e650c465980270036008c65086bb017a01b2013c03f004e00ba019d1d91b2d00060998000805f0a1c07b802e80034dd400083a6805f00bc00d8009029e01040438559042a0d340998023091605842be8d011a16223444783ad0c9e23848ec8cf1252e55ec35982ba805f002400d85a1029e01042458033005d010629b81611a0100be0438559029e008c2be888d11c20584abd40278012364c01f8027010e01047ee802f0a6e05841438e4e804f00fc026802f0082002400d93d90502009a026c01b0012058401f802f01c254f412a8058808300bc29b8009010e006c01185c5109a058412a8e8100823984765808b23aa3a9c4218815108e391a020c059001100be143802e8067013400d402f810e0104085886f1fba0d9c2ac80ef0012001400d80230aea00bc24590b90f9215f408b87ed0dd6056c37e86f914d2393c44680c3018e0314338867323aa4b1c08f80330f6603541d6864f1c5216d435987610eb60afc3a68505228d00ce043803309fa0572019c0fd086203c406c402f8082021c1b384490ab2006c004821501de00142ba837102c2122c2be81170be21fb444680c30dd619c441f81c703924e6c0178e3d0a0a07b2017c01b001201041b381610916045c061821506e2021c2ac857d111a20fc0e381310ebe17c48ea92c7099220a420280330fda18e4375939b023e1be437e80c5018e042c8ec8875089201dc11f805109fa21dc7ec93a5075a0a2c1168aa51d0a00bc07e809101b20abc25b405180a639f2019c55301d600ca020c287008101362a9800900b2017402640418082021c2ac8009069a008c0b0848b1d023a6c2be864f075a22344478e4123aa476476592970616396a020c087001203bc00d80230082058412a848b00b2155c72d40418ec6002400281330036008c020805102c2446406040518046058472040418aa60024002801b004601040b0805d00b20302020c009000a021c00d80232b0e223444891d50f9a3b2c020804d1cc6066c736404d8012154c3b18215004615d41b880eb00b200cc2cd80e900f203d43da40418012006c011804102c20302020c5530ec603ac02c8033096603a407a8d72807f0044020813300360024043814f0ab205840268057011a023c01f8b2d167e3eb419b95ad166900fe046801b02660024043814f02c2013404780571fba0144053803e80a3021c0468fdd003604cc004814f02c2013404780571092042c8ec80931f5a09240284093814e2e52047cb89166209247ee8b98811b015c0048161009a021c2ac8023172e2fa45dc8fad066e56b45e640578036) (q (ReplayFast.packedGroup 6 0x37403b40799aae360466081451b0d01de19483170076191c47a406d826e05a4167803b0c8e0ca418b801300e603747808235091a049a017c02b20a241bc017405980da09cc02c404182c2016a002ca390081000e002800280eb001454c4071800a36a2036c00519d1019e0028cac80c300145d9405f800a31b202ec0051ccd016e0028bfe80b3001459d4057800a39ea02ac0051cdd014e0028b6880a30014618404f800a31f2026c005195d01260028c92808b001462d4041800a326a01fc005195500e60028b1e8067001460c4031800a311a017c0051c3900ae0028eac805300147104027800a2efa011c37927a5001e003858f05261a8a00ac005190d003e002816b00510026000882709e2058c0028007001e0024095804c801f000441384ef09ce001c3db87b5001e0054318827700460014419868d09b64e2c20f4023800a2d847374015805608040a1820a800f0584000882709e2058c00a802f000a001c0a78b3b00462f8c2b1801517c22e445ef86b917660bd41998051178e14fc327805b05061a4c3388b530e7e4f5c5d14023802a001c00087f3104d005600a80050042298400280070b420004413834d026601ac34688332716017c38f871928ce13bc45385110f5a1b9400f849b279212cc2f181d3006244b48b5917522fa106c6c24015800a008c5c88bdf05ea0014003814f167600545f1856310e21acc5ef8001104e1ed4a1f84ef0cbe2efc02c86130e7e2e8a00ac0050002209c2b480070b422f1c1bc88330d0e1c7c38c84ef0f5a2efc24d801508f645da011c005176629840028001104e15a400385a11cf62ecc1a6813306f201ac34688330d0e1ab49c5871f09de120c3d6849b002a45da010c0050255001e0108287000d0086003801b800a3c22003c00516fe09c45d9400182c20014011816306ba00140b18bb3009a0014011816306ba00140118d93000e053c00d8001051e058c5d98b3b178e2e8c19b853f024a00845f180490d661e8c3b08b5305160bb49694021800a008c0b18007029e2cec5d9835900020a3c5d181250ac2006c6c98bc70066052c0618fa902660de416392248037006c01181630081006e011800700020a3c0b1876b029e0112000c14f000a008c0b1835d000a008c0b1801b008200040038bb317be2cec01083590522070c9438b5305f22f3a000c0050036008c0b18349000e08540a78001004e0102017c00502a10086002803f1765006e0118163053e001c3b58763029e05cc010801b005e0a440e18714805f001401181630ed6053c01b876300362da419a80388037008c0b18037053e001c0999119003600ba011c1630045012e2b28530804700140258023000a0a1c5c8404b82c2013c1438055009e012c0028ba30676053c0298b3a80ab0014003804f00961dac02a8f9f11510156002800705062d4c9a884250099014e2b080d680a300143b587b7025609f46c98b68809f001402b804b000a001c0a78d0717660cec3b588a9009e01446c98e7a80a3001472a84e51d85013e3b58f9e809700140278785009622a45f0404b809e0154025814f050e001459d84cd1745012e02a804b050e0142025c0070aa6014c0254055829e001402a8e551a0e3f740274055800a3a4c0258007000a015402bcdc904fe2eca027c0050096001c02780571d5e346400283330ac23e7c06b8e6880af053c00280070e0e0ccc68d856100ae035c7354057800a1c1c5f18de100ab154c029c05d00b1013e0028e930e0e3a52025c04b000a1e145308bdf15062eca025c14f0096013c14380051f45013e002804b14c2001c2518379042a0d342638133009d012e0028be117662f8c0258051800a013613e8b68809700145d983331676158402580d71745012e00384c7014a0152024d1990ee100ce0198800808b0014020803724ae2cec5d18fdd17c5010600287f8804f009c1ae803f800a0cdc01ccb3b17be2e8c2b082ef010500de002835c805f001459d8be117be2e8c5e7852902e60bbc37b82d503fd009e00288028047058471d4021800a2ecc1ae8e3a8037006c002835d16762f7c16e8ba2803700147258e2d05ba33d2008c00504e22dfa003c0070022058c002828716fd00461388006801300140958bb2800f00140b181611e122eca002c01b10aa001400880070036019c01c40058022001401f8009003600840ab80230a72009c58883ab17e1008e002802718be009c002802f007e509462e8b11091615fc44688e1000a009c0118c61010e562c01b403f804e00140428c50806f055c5f8402f804200140138c570036009c00285351622122c004857510aa2fc43e4817080430014013802318c1001600880050042021c2ac801b00120854013802f007e0dac01b85390af6223447093c51116055c5f940378012006c1b58157006d00fe01780870ab2009c011803f0a7215ec44688e1111604140e0403f9902067c638402f810e1564013802318e632d429c857b111a22648ea87d11d96211c902402180820014017801b0012055c0438559068208549938371004e008401b8539067606e42bd8647111a481c11a88e1262e011411186710f0e56b43758bf9014609a201bc01b042a009c60193c5111a06042bf4021810e009c0118cb5064e13f46594005805e00dc01f804b284a0024002801b042a021c1b5837d02ae) (ReplayFast.packedGroup 6 0x12486e401d803a46b486d80412349011621785dc807f0c7c7b74023801600fa00ac05900460054019911c807f011402e803f00824372022d1af2346011486b40518b5600742d2803f807e0172023c0510096011c7cc859f0b36171c25540298086006c1d9401d8052433401991a0801b003400e804d0082462a02ed1a70066433a02dc01b00621c9a02cd0952122012484b40058bfe0012000c0630001015e99d8000805700ac0004055a82a0002025c04b0001014e247800080a30ff4000404389ee000201ec501000100ee0b680008073161c00040378a860002018c503000100be2c18000805b00b401790d50092436a017c015009a46b2016d195218a00cc8c84029807e011486a4021a4720002002c631000a18a200dc4eb00010066318800523f5002600d8008802318c49c88005800a001e005858b0021001631185d50ba61764003800b00024cec8db816b09ee001415f80428023003c010400b8b1a00060008018801300248c9400788ee175c2e98029000e565c017800a800f1894008802d000e00be0b58028805b05a4014c6250052000e008804f0006058c58c40298c4a013c00184770bae174c0314027a326435c00a91ae804b009c012804d009242da013d169216a00548ba4025a16200cc8b54023a242013488f401b803600dc02090c68037433c026918c8033003c00c400b801e002c00d800280330064001400b82e200060b480008013435c01c91a2800f017402b40018002000a002c0050a020006077800901de001427780010a02002a002c0070046001413f816100a1002e13f800a804705b400340018002209a00ed0c5006e4332006d191234200e486a4007800e0034077801902c6140c011858b0b1a4adc31480810bf618040ca808904b23cc49ea400d8032001c00e80190a0613dc01286290b1616342c381cf0019009600c81630052009400381bf0bf609642cd80190a06058c07780811e62162c0134029850e01ea012c2870032058c03d80190a0613dc00380230b16163400684b3069e18a4a449414801b013c006866f236d008e00c8007003b13ac27b858b0412082c4e8802c800f007400c816309ee001c2c5858d0b0e0afc42c80ef01ca4f54aa88595267d007600c81630a0613dc003801d085601542c590d3217604040fc81eb210a436499590a0803b0a1400e82871ad21aec6b7401d850e3512003c007003303bc004c01b0105001e00d80ef09ee13ac28181630312162c2c685870b0600f4011872b00b60064a7c8067071a0fd4318805f001200943028f2b04b20184061807900a6001c8c8401980464bfc033872b01de062410a8019005e00a4018800926d60f447958065003a0184ab1806880530fd433783470051006607786470076006432d86a708664f5200cc647007600c408c8009069e1eb41e886cd0032004c00e80588047016c011809505c900f628184f700d6222403381cb0cde48641a3803c80d7140c27584f700ce01b4035805a80db522433792ff26b20e3417089d1001101ae1b8939b0a32442200dc1590035016e077828700b5006e42a806b000a0a1c00d406b84e609fc038400d850e0032033c28504fe0a1c691406180fe357c37f8d9e80bf0a1c1428d6880bb003c143800280b7016c5a4826d16e9016e14282731a69016618e8311010d00561f2801480ab01bc00a405388fa0052027c489002901361f1801480930f8400a404587be0052020c3dd002900fe1ed801480730f6400a403787aa0052019c3e7002900ae1ff802a80634f9c036402f86260482016c859001100860108002805713dc8a440278b1a4f52012c60d0c020022008c47b0029002620180730029001e1cc8014800702140308011001200e413e828300a6001c0014009801200e200ac01502c600ac012800f050e009a015c16100a900960b18015804a31d40b6801480534cfc42c82b8804b00941438b16804b05ac00a400b80a200160b08169000a0a1401c4005801600140b08032800b05840028031004a00140ab816102d200e48378058804b0584002802902d209cc01c4005842a00142f4935103760944167400580ea05840b480390702055c01b8341009e00b402088b5000a0d8489f854f0cc600ac02e802f1cbe481c7ee81bd07de046c012400582ae01d40b08169006e0e040208215008a019c02f804d1fba4f141f788d309ce0012016c215007e1ea402d804500ce013402493c511a64ee2005c03702d2058403a834106de1e840ab808b042a170405c80cd106600b4346871900d60a7496884e70792155400580f8811705840b4803904e600c201bc16102d200dc01c407582c2008403a4087a80a0642042c161007101d60b48038809f1ccc01c803700b6017c0268045010a01d425e828d05d61e249f8804f11ce0324418803105a60dac10681af06724144028400982c20022042c05f007e1bcc0264083806e00240b840818416509c100404b8a861034025400b8eca149c20985b7001501ce03987090c8206aa03fc6f70b7501f69c9950280e71c2403983e307aa432a039d0c307ba4622036c5dd07d101460368c2700a20a1c586405182d60142036c16d00a1018e2a1933e805b05b4036831702d201f422d8329026e04cc09c836b0076191c22f825700c600b403980dd008e08d400a8597044a014203ec0e900e6))) (q (q (ReplayFast.packedGroup 3 0x640114003800e00f401880350086006c001800900220014015800c8013001c017802d003a0ecc00b9059208e00cc77440038076006c0078189005e002c01e8035008600240228003006e0eca001c01b008600f401d8035001600bc007800703120024022802713a20b840188003006e0054012804d008e1ce40209196806f27440188859002e00fc01b404d93a20b2c16880251f62005a023c04f17490116004803b0036003c0c48007001600f40284009800e002c01e803100220014004802b80a600aa00fc83b003e511a01bc207225a0b840304017806e011c1d0941b008a005c009807c8093000c0134041809a) (ReplayFast.packedGroup 2 0x26018801b007a00d40058039000600140038043003e002430483d100262744007802f28360034851804b0a6246c4230816f00b5003679085ad0cca199c010804b046201da004c6090012003402a8317069e44bc025829a801b176c352935905c61cb2004c609242e015c8978812800b00f400380310006)) (q (ReplayFast.packedGroup 1 0x3c00380030032001430483d1002600240068f211f320004024400d8062006c01e80350016000c00280070086007c4e88019001e428c02580290091) (ReplayFast.packedGroup 0 0x7a00c4021801b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42574 : (runProg 6 (evenMask 217) (s42574,get4 s42574 0) p42574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h56 h64 h76 h80 h103 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z6548,(R u1 Z3 1)⟩,⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4327,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u108 Z1861 108),(R Z5070 u14 14),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2605 113),Z5533,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3724,(R Z6713 u68 68),(R u1 Z207 1)⟩,⟨(R u24 Z1218 24),Z4511,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2045,(R Z5146 u14 14),Z2045,Z2045⟩,⟨(R u103 Z2830 103),Z5724,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u24 Z369 24),Z3991,Z7150,(R u24 Z369 24)⟩,⟨(R Z1438 u12 12),Z4727,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5259,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3022,Z6062,Z3022,Z3022⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4180 u14 14),(R Z7725 u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1642 80),Z4823,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5383,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3208,(R Z6288 u75 75),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,Z6580,(R u65 Z26 65)⟩,⟨(R u24 Z1099 24),Z4367,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1943,(R Z5088 u14 14),Z1943,Z1943⟩,⟨Z2664,Z5580,Z2664,Z2664⟩⟩,⟨⟨Z282,Z3773,(R Z6803 u68 68),Z282⟩,⟨Z1310,Z4543,Z1310,Z1310⟩,⟨(R u109 Z2110 109),(R Z5177 u14 14),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,Z5799,Z2893,Z2893⟩⟩,⟨⟨Z529,Z4012,(R Z7371 u75 75),Z529⟩,⟨(R u93 Z1492 93),(R Z4765 u14 14),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z5315,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,Z6114,Z3043,Z3043⟩⟩,⟨⟨Z927,Z4211,Z7774,Z927⟩,⟨Z1734,Z4843,Z1734,Z1734⟩,⟨(R u113 Z2509 113),Z5417,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3294,Z6384,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z6616,(R u1 Z44 1)⟩,⟨(R u24 Z1151 24),Z4399,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1967,(R Z5106 u14 14),Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z5607,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z299,Z3852,(R Z6840 u68 68),Z299⟩,⟨(R Z1358 u74 74),Z4596,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2174 108),Z5199,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2968,(R Z5974 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z724,(R Z4123 u14 14),Z7541,Z724⟩,⟨(R u93 Z1528 93),Z4783,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z5339,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6164,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z970,Z4252,Z7844,Z970⟩,⟨(R Z1788 u39 39),Z4867,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2525 49),Z5454,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,Z6426,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z6672 u64 64),(R u1 Z104 1)⟩,⟨(R u24 Z1202 24),Z4452,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2015 103),(R Z5126 u14 14),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2779,Z5679,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z336 103),Z3880,(R (R Z6882 u64 64) u68 68),(R u103 Z336 103)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4672,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 Z2269 108),Z5224,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2994,(R Z6014 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4145 u14 14),(R Z7611 u64 64),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1566 29),Z4803,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z5361,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6224 u74 74),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u24 Z995 24),Z4292,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1830,Z4896,Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z5502,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3373,(R Z6502 u92 92),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z6556,(R u1 Z9 1)⟩,⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4343,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u45 Z1880 45),(R Z5074 u14 14),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2615 113),Z5539,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R Z6740 u68 68),(R u65 Z232 65)⟩,⟨(R u24 Z1222 24),Z4518,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u56 Z2049 56),(R Z5154 u14 14),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2835 u120 120),Z5738,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z388 80),Z3998,(R Z7172 u64 64),(R u80 Z388 80)⟩,⟨(R u29 Z1472 29),(R Z4751 u14 14),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),Z5265,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3028,Z6078,Z3028,Z3028⟩⟩,⟨⟨Z901,(R Z4188 u14 14),Z7735,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4827,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2478 108),Z5388,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R Z3234 u64 64),(R Z6358 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,Z6588,(R u65 Z30 65)⟩,⟨Z1114,Z4375,Z1114,Z1114⟩,⟨Z1948,(R Z5092 u14 14),Z1948,Z1948⟩,⟨(R Z2675 u120 120),Z5587,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z287,Z3794,(R Z6810 u68 68),Z287⟩,⟨Z1321,Z4548,Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R Z5182 u14 14),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z5816,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4023,(R Z7490 u92 92),(R Z534 u12 12)⟩,⟨(R u93 Z1496 93),Z4769,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z5320,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3047,(R Z6128 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z932,Z4220,Z7789,Z932⟩,⟨Z1749,Z4848,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z5426,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3303,Z6394,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R Z6626 u64 64),(R u65 Z71 65)⟩,⟨Z1167,Z4412,Z1167,Z1167⟩,⟨Z1972,(R Z5112 u14 14),Z1972,Z1972⟩,⟨(R u56 Z2736 56),Z5635,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z308,Z3860,(R Z6848 u68 68),Z308⟩,⟨Z1369,Z4612,Z1369,Z1369⟩,⟨Z2205,Z5206,Z2205,Z2205⟩,⟨Z2976,(R (R Z5988 u68 68) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R Z748 u16 16),(R Z4128 u14 14),(R Z7545 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z4788,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z5343,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3080,(R (R Z6192 u74 74) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z980,Z4260,(R Z7852 u64 64),Z980⟩,⟨(R u103 Z1798 103),Z4873,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),Z5459,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,Z6434,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3665,Z6680,(R (R Z139 u68 68) u75 75)⟩,⟨(R u24 Z1206 24),Z4469,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2022 103),(R Z5131 u14 14),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2783 u120 120),Z5700,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,Z6946,(R u103 Z345 103)⟩,⟨Z1415,Z4688,Z1415,Z1415⟩,⟨(R u108 Z2274 108),Z5230,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2998,(R Z6022 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4149 u14 14),(R Z7689 u92 92),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1580 93),Z4808,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5366,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6242 u75 75),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z999,Z4304,Z999,Z999⟩,⟨(R Z1839 u44 44),Z4903,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2577 49),Z5510,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3385,(R Z6514 u92 92),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z6564,(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),Z4350,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),(R Z5078 u14 14),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z5548,Z2628,Z2628⟩⟩,⟨⟨Z250,Z3760,(R (R Z6769 u68 68) u75 75),Z250⟩,⟨(R u93 Z1281 93),Z4528,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2060 103),(R Z5159 u14 14),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u56 Z2846 56),Z5744,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4002,(R (R Z7271 u64 64) u74 74),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1484 93),(R Z4755 u14 14),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5296,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3032,Z6086,Z3032,Z3032⟩⟩,⟨⟨Z907,Z4198,Z7746,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4833,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z5402,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3255,Z6368,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z6598 u64 64),(R u1 Z36 1)⟩,⟨Z1140,Z4379,Z1140,Z1140⟩,⟨Z1957,(R Z5097 u14 14),Z1957,Z1957⟩,⟨(R Z2679 u120 120),Z5596,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z291,Z3823,(R (R Z6829 u68 68) u92 92),Z291⟩,⟨Z1327,Z4556,Z1327,Z1327⟩,⟨Z2155,(R Z5190 u14 14),Z2155,Z2155⟩,⟨Z2942,(R Z5954 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4031,(R Z7500 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z4773,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z5327,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,Z6138,Z3051,Z3051⟩⟩,⟨⟨Z957,Z4232,Z7810,Z957⟩,⟨Z1759,Z4853,Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z5441,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3313,(R Z6406 u92 92),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,Z6658,(R u1 Z90 1)⟩,⟨Z1193,Z4418,Z1193,Z1193⟩,⟨Z1976,(R Z5116 u14 14),Z1976,Z1976⟩,⟨(R u56 Z2749 56),Z5656,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z322 u39 39),Z3868,(R Z6857 u68 68),(R Z322 u39 39)⟩,⟨Z1380,Z4620,Z1380,Z1380⟩,⟨(R Z2212 u44 44),Z5211,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2984,(R Z5996 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u80 Z805 80),(R Z4133 u14 14),(R Z7582 u92 92),(R u80 Z805 80)⟩,⟨(R u93 Z1536 93),Z4793,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z5351,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u108 Z3086 108),(R Z6202 u74 74),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z985,Z4265,Z985,Z985⟩,⟨Z1815,Z4886,Z1815,Z1815⟩,⟨Z2548,Z5474,Z2548,Z2548⟩,⟨Z3339,Z6442,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3675,(R Z6688 u64 64),(R Z162 u12 12)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4480,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u103 Z2027 103),(R Z5136 u14 14),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2787,Z5714,Z2787,Z2787⟩⟩,⟨⟨Z354,(R Z3979 u14 14),(R Z7015 u64 64),Z354⟩,⟨Z1422,Z4700,Z1422,Z1422⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5236,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3005,Z6030,Z3005,Z3005⟩⟩,⟨⟨(R u80 Z827 80),(R Z4156 u14 14),(R Z7699 u92 92),(R u80 Z827 80)⟩,⟨(R u93 Z1590 93),Z4813,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5371,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3181 u64 64),(R Z6256 u75 75),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1003,Z4312,Z1003,Z1003⟩,⟨(R u108 Z1846 108),(R Z5060 u14 14),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2587 49),Z5521,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3418,(R Z6524 u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R Z6568 u64 64),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z4362,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R Z5083 u14 14),Z1924,Z1924⟩,⟨Z2648,Z5570,Z2648,Z2648⟩⟩,⟨⟨Z270,Z3764,(R (R Z6795 u68 68) u92 92),Z270⟩,⟨(R u93 Z1293 93),Z4534,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2071,(R Z5164 u14 14),Z2071,Z2071⟩,⟨(R u56 (R u24 Z2853 24) 56),Z5751,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4007,(R Z7312 u75 75),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1488 93),(R Z4759 u14 14),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z5305,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,(R Z6098 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z922,Z4204,Z7761,Z922⟩,⟨Z1723,Z4838,Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z5409,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3261,Z6372,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3586,Z6608,(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),Z4383,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1963,(R Z5102 u14 14),Z1963,Z1963⟩,⟨(R u49 Z2693 49),Z5602,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z295,Z3843,(R (R Z6834 u68 68) u92 92),Z295⟩,⟨(R (R Z1354 u74 74) u92 92),Z4580,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R Z2159 u44 44),Z5194,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2959,(R (R Z5963 u68 68) u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4043,(R (R Z7521 u64 64) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z4778,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z5333,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3061,Z6152,Z3061,Z3061⟩⟩,⟨⟨Z962,Z4244,(R Z7817 u64 64),Z962⟩,⟨Z1763,Z4858,Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z5449,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,Z6414,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,Z6666,(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),Z4424,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2009 103),(R Z5121 u14 14),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2769,Z5661,Z2769,Z2769⟩⟩,⟨⟨Z332,Z3876,(R Z6871 u68 68),Z332⟩,⟨Z1404,Z4663,Z1404,Z1404⟩,⟨(R u108 Z2221 108),Z5217,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2989,(R Z6006 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4139 u14 14),Z7597,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1556 29),Z4799,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z5356,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u108 Z3095 108),(R Z6214 u74 74),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u24 Z990 24),Z4274,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1822,Z4891,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z5492,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3353,(R Z6494 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3712,(R Z6700 u64 64),(R Z166 u12 12)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4496,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2041,(R Z5141 u14 14),Z2041,Z2041⟩,⟨(R Z2813 u39 39),Z5719,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z360,Z3984,(R Z7035 u64 64),Z360⟩,⟨Z1431,Z4707,Z1431,Z1431⟩,⟨(R u108 Z2282 108),Z5245,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3011,Z6046,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4168 u14 14),(R Z7708 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z4817,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5377,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3201,(R Z6272 u75 75),Z3201,Z3201⟩⟩,⟨⟨(R u24 Z1007 24),Z4320,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u108 Z1852 108),(R Z5064 u14 14),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2591 49),Z5529,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3427,Z6536,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,Z6550,(R u1 Z4 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4332,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1867 u68 68),(R Z5071 u14 14),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2612 113),Z5535,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R Z6723 u68 68),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4512,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u56 Z2046 56),(R Z5147 u14 14),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2831,Z5735,Z2831,Z2831⟩⟩,⟨⟨(R u24 Z372 24),Z3992,(R Z7151 u64 64),(R u24 Z372 24)⟩,⟨(R u29 Z1468 29),Z4728,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5261,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3023,Z6066,Z3023,Z3023⟩⟩,⟨⟨Z883,(R Z4183 u14 14),(R (R Z7731 u64 64) u92 92),Z883⟩,⟨(R (R Z1654 u88 88) u92 92),Z4824,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5384,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3209,(R (R Z6292 u64 64) u75 75),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,Z6582,(R u65 Z27 65)⟩,⟨(R u24 Z1107 24),Z4368,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1945,(R Z5089 u14 14),Z1945,Z1945⟩,⟨Z2669,Z5584,Z2669,Z2669⟩⟩,⟨⟨Z283,Z3774,(R (R Z6805 u64 64) u68 68),Z283⟩,⟨Z1311,Z4544,Z1311,Z1311⟩,⟨(R u109 Z2115 109),(R Z5178 u14 14),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z5800,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z530,Z4013,(R (R Z7376 u64 64) u75 75),Z530⟩,⟨(R u93 Z1493 93),(R Z4766 u14 14),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z5316,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z6118,Z3044,Z3044⟩⟩,⟨⟨Z928,Z4212,(R Z7775 u64 64),Z928⟩,⟨Z1735,Z4844,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z5419,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3296,Z6386,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z6618,(R u1 Z45 1)⟩,⟨(R u24 Z1154 24),Z4400,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1968,(R Z5108 u14 14),Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z5614,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3854,(R Z6842 u68 68),Z300⟩,⟨(R (R Z1359 u74 74) u92 92),Z4599,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 Z2176 108),Z5201,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2970,(R Z5978 u68 68),Z2970,Z2970⟩⟩,⟨⟨Z741,(R Z4124 u14 14),Z7542,Z741⟩,⟨(R u93 Z1529 93),Z4784,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z5340,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6168 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z971,Z4254,Z7846,Z971⟩,⟨Z1789,Z4869,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z5455,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,Z6428,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z6674,(R u65 Z126 65)⟩,⟨(R u24 Z1203 24),Z4460,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2016 103),(R Z5127 u14 14),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2780,Z5692,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z341 103),Z3881,(R (R Z6883 u64 64) u68 68),(R u103 Z341 103)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4675,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 Z2270 108),Z5225,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2995,(R Z6016 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4146 u14 14),(R Z7622 u64 64),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1567 29),Z4804,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z5362,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6228 u74 74),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u24 Z996 24),Z4294,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1831,Z4897,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z5506,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,(R Z6504 u92 92),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,Z6558,(R u1 Z11 1)⟩,⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4344,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R Z1894 u39 39),(R Z5075 u14 14),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2616 113),Z5540,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R (R Z6747 u64 64) u68 68),(R u65 Z233 65)⟩,⟨Z1254,Z4519,Z1254,Z1254⟩,⟨(R u56 Z2050 56),(R Z5155 u14 14),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2841 56),Z5740,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 Z394 80),Z3999,(R Z7207 u74 74),(R u80 Z394 80)⟩,⟨(R u29 Z1475 29),(R Z4752 u14 14),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z5266,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3029,Z6080,Z3029,Z3029⟩⟩,⟨⟨Z903,Z4190,Z7739,Z903⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4829,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5389,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R Z3235 u64 64),(R Z6360 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z6590,(R u65 Z32 65)⟩,⟨Z1127,Z4376,Z1127,Z1127⟩,⟨Z1950,(R Z5093 u14 14),Z1950,Z1950⟩,⟨(R Z2676 u120 120),Z5588,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z288,Z3799,(R Z6812 u68 68),Z288⟩,⟨Z1322,Z4550,Z1322,Z1322⟩,⟨Z2133,(R Z5184 u14 14),Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z5856,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z535 u12 12),Z4024,Z7493,(R Z535 u12 12)⟩,⟨(R u93 Z1497 93),Z4770,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z5324,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3048,Z6130,Z3048,Z3048⟩⟩,⟨⟨Z933,Z4227,Z7803,Z933⟩,⟨Z1751,Z4849,Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z5429,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3306,Z6396,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3620,(R Z6628 u64 64),(R (R Z87 u68 68) u74 74)⟩,⟨Z1186,Z4413,Z1186,Z1186⟩,⟨Z1973,(R Z5113 u14 14),Z1973,Z1973⟩,⟨(R u56 Z2737 56),Z5644,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z314,Z3861,(R Z6850 u68 68),Z314⟩,⟨Z1370,Z4615,Z1370,Z1370⟩,⟨Z2209,Z5207,Z2209,Z2209⟩,⟨Z2978,(R Z5990 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z750,(R Z4130 u14 14),(R Z7556 u64 64),Z750⟩,⟨(R u93 Z1533 93),Z4789,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z5345,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u108 Z3081 108),(R Z6194 u74 74),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z982,Z4262,Z982,Z982⟩,⟨(R u103 Z1808 103),Z4874,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),Z5461,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3331,Z6436,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z148,Z3668,Z6682,Z148⟩,⟨(R u24 Z1207 24),Z4470,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 Z2024 103),(R Z5132 u14 14),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2784 u120 120),Z5701,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,Z6951,(R u103 Z346 103)⟩,⟨Z1417,Z4691,Z1417,Z1417⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5232,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2999,(R Z6024 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4151 u14 14),(R Z7691 u92 92),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1581 93),Z4810,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z5367,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3158,(R Z6244 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u24 Z1000 24),Z4306,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1840 u44 44),(R Z5057 u14 14),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2578 49),Z5514,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3412,(R Z6516 u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R Z6565 u64 64),(R u65 Z19 65)⟩,⟨Z1065,Z4351,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5079 u14 14),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2645 56),Z5552,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z263,Z3761,(R (R Z6770 u68 68) u75 75),Z263⟩,⟨(R u93 Z1286 93),Z4530,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2063 103),(R Z5160 u14 14),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z5745,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z469,Z4003,(R Z7285 u74 74),Z469⟩,⟨(R u93 Z1485 93),(R Z4756 u14 14),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z5297,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3033,Z6088,Z3033,Z3033⟩⟩,⟨⟨Z908,Z4199,(R Z7747 u64 64),Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4835,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2494 49),Z5403,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3258,Z6369,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R Z6599 u64 64),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),Z4380,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,(R Z5099 u14 14),Z1960,Z1960⟩,⟨(R Z2680 u120 120),Z5598,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z292,Z3825,(R (R Z6830 u68 68) u92 92),Z292⟩,⟨Z1329,Z4564,Z1329,Z1329⟩,⟨Z2156,(R Z5191 u14 14),Z2156,Z2156⟩,⟨Z2946,(R Z5958 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4032,(R Z7514 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z4774,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z5328,Z2329,Z2329⟩,⟨Z3052,Z6146,Z3052,Z3052⟩⟩,⟨⟨Z958,Z4235,(R Z7811 u64 64),Z958⟩,⟨Z1760,Z4854,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z5443,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3314 u120 120),(R Z6408 u92 92),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z6660,(R u1 Z91 1)⟩,⟨Z1194,Z4419,Z1194,Z1194⟩,⟨(R u103 Z2004 103),(R Z5117 u14 14),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2750 56),Z5657,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z323 u39 39),Z3873,(R Z6860 u68 68),(R Z323 u39 39)⟩,⟨Z1382,Z4651,Z1382,Z1382⟩,⟨(R u108 Z2217 108),Z5212,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2985,(R Z5998 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z806 80),(R Z4134 u14 14),(R Z7583 u92 92),(R u80 Z806 80)⟩,⟨Z1553,Z4794,Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z5352,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3089,(R Z6204 u74 74),Z3089,Z3089⟩⟩,⟨⟨Z986,Z4268,Z986,Z986⟩,⟨Z1818,Z4887,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z5478,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,Z6444,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3677,Z6690,(R Z163 u12 12)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4488,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u103 Z2028 103),(R Z5137 u14 14),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u56 Z2789 56),Z5715,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u24 Z356 24),(R Z3980 u14 14),(R Z7026 u64 64),(R u24 Z356 24)⟩,⟨Z1424,Z4702,Z1424,Z1424⟩,⟨(R u108 Z2279 108),Z5238,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3006,(R Z6034 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4163 u14 14),(R (R Z7704 u64 64) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z4814,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2424 109),Z5372,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3182 u64 64),(R Z6258 u75 75),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1004,Z4314,Z1004,Z1004⟩,⟨Z1847,(R Z5061 u14 14),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z5522,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3420,(R Z6528 u92 92),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,Z6570,(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z4363,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R Z5085 u14 14),Z1936,Z1936⟩,⟨Z2652,Z5572,Z2652,Z2652⟩⟩,⟨⟨Z276,Z3765,(R Z6798 u68 68),Z276⟩,⟨(R u93 Z1299 93),Z4535,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2082 u120 120),(R Z5173 u14 14),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z5752,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z483 u12 12),Z4008,(R Z7323 u75 75),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),(R Z4761 u14 14),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z5306,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,(R Z6100 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z923,Z4207,(R Z7762 u64 64),Z923⟩,⟨Z1729,Z4839,Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z5410,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z6378,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z6610,(R u1 Z41 1)⟩,⟨Z1146,Z4384,Z1146,Z1146⟩,⟨Z1964,(R Z5103 u14 14),Z1964,Z1964⟩,⟨Z2705,Z5603,Z2705,Z2705⟩⟩,⟨⟨Z296,Z3847,(R (R Z6836 u68 68) u92 92),Z296⟩,⟨(R Z1355 u92 92),Z4584,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2160 u44 44),Z5195,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2962,(R (R Z5964 u68 68) u74 74),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z712 80),Z4044,Z7523,(R u80 Z712 80)⟩,⟨(R u29 Z1507 29),Z4779,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z5335,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3067,Z6154,Z3067,Z3067⟩⟩,⟨⟨Z967,Z4247,Z7835,Z967⟩,⟨Z1765,Z4859,Z1765,Z1765⟩,⟨Z2522,Z5451,Z2522,Z2522⟩,⟨Z3318,Z6416,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,Z6668,(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),Z4428,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2010 103),(R Z5122 u14 14),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2770,Z5662,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z333 103),Z3877,(R Z6872 u68 68),(R u103 Z333 103)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4664,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 Z2223 108),Z5219,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2990,(R Z6008 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z811 80),(R Z4141 u14 14),Z7606,(R u80 Z811 80)⟩,⟨(R u29 Z1557 29),Z4800,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z5357,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3100 u92 92),(R Z6216 u74 74),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z991,Z4276,Z991,Z991⟩,⟨Z1824,Z4892,Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z5493,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3355,(R Z6496 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3716,Z6704,(R Z167 u12 12)⟩,⟨(R u24 Z1215 24),Z4504,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u56 Z2042 56),(R Z5142 u14 14),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u103 Z2827 103),Z5720,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 Z363 24),Z3986,Z7087,(R u24 Z363 24)⟩,⟨(R Z1434 u12 12),Z4708,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5247,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3012,Z6048,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4171 u14 14),(R (R Z7711 u64 64) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),Z4819,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5379,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3205,(R Z6274 u75 75),Z3205,Z3205⟩⟩,⟨⟨(R u24 Z1008 24),Z4322,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u108 Z1855 108),(R Z5066 u14 14),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2602 113),Z5530,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3428,Z6538,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,Z6552,(R u1 Z7 1)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4334,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1871,(R Z5072 u14 14),Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z5536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z6728 u68 68),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4515,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u56 Z2047 56),(R Z5148 u14 14),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u103 Z2832 103),Z5736,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z381 80),Z3993,(R Z7162 u64 64),(R u80 Z381 80)⟩,⟨(R u29 Z1469 29),Z4731,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5262,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3025,Z6068,Z3025,Z3025⟩⟩,⟨⟨Z894,(R Z4184 u14 14),(R (R Z7732 u64 64) u92 92),Z894⟩,⟨Z1659,Z4825,Z1659,Z1659⟩,⟨(R u108 Z2473 108),Z5385,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3211,Z6350,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,Z6584,(R u65 Z28 65)⟩,⟨(R u24 Z1108 24),Z4371,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1946,(R Z5090 u14 14),Z1946,Z1946⟩,⟨Z2670,Z5585,Z2670,Z2670⟩⟩,⟨⟨Z285,Z3780,(R (R Z6807 u68 68) u92 92),Z285⟩,⟨Z1317,Z4545,Z1317,Z1317⟩,⟨(R u109 Z2116 109),(R Z5180 u14 14),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z5801,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4015,(R (R Z7387 u64 64) u75 75),Z531⟩,⟨(R u93 Z1494 93),(R Z4767 u14 14),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z5317,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,Z6120,Z3045,Z3045⟩⟩,⟨⟨Z930,Z4216,Z7785,Z930⟩,⟨Z1736,Z4846,Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z5420,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3297,Z6390,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,Z6620,(R u65 Z67 65)⟩,⟨(R u24 Z1155 24),Z4403,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1969,(R Z5109 u14 14),Z1969,Z1969⟩,⟨Z2731,Z5623,Z2731,Z2731⟩⟩,⟨⟨Z302,Z3856,(R Z6846 u68 68),Z302⟩,⟨Z1360,Z4603,Z1360,Z1360⟩,⟨(R Z2187 u74 74),Z5203,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2971,(R Z5980 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R Z745 u16 16),(R Z4126 u14 14),Z7543,(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),Z4785,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z5341,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6178 u74 74),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z972,Z4256,(R Z7847 u64 64),Z972⟩,⟨(R Z1791 u39 39),Z4870,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2527 49),Z5457,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,Z6430,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,Z6676,(R u65 Z127 65)⟩,⟨(R u24 Z1204 24),Z4463,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2019 103),(R Z5128 u14 14),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2781 u120 120),Z5697,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),Z3882,Z6893,(R u103 Z342 103)⟩,⟨(R Z1412 u75 75),Z4684,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 Z2271 108),Z5226,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2996,(R Z6018 u68 68),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z817 80),(R Z4147 u14 14),Z7625,(R u80 Z817 80)⟩,⟨(R u29 Z1568 29),Z4806,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5363,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6232 u64 64) u74 74),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z997,Z4295,Z997,Z997⟩,⟨Z1834,Z4901,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z5507,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3382,(R Z6510 u92 92),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,Z6560,(R u1 Z15 1)⟩,⟨Z1042,Z4347,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5076 u14 14),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),Z5541,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3758,(R (R Z6758 u68 68) u74 74),Z244⟩,⟨(R u29 Z1255 29),Z4520,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2057 103),(R Z5156 u14 14),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u56 Z2843 56),Z5741,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4000,(R Z7219 u74 74),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1476 29),(R Z4753 u14 14),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2299 45),Z5267,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3030,Z6082,Z3030,Z3030⟩⟩,⟨⟨Z904,Z4194,(R Z7740 u64 64),Z904⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4831,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5400,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3242,Z6362,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z6594,(R u65 Z34 65)⟩,⟨Z1128,Z4377,Z1128,Z1128⟩,⟨Z1954,(R Z5095 u14 14),Z1954,Z1954⟩,⟨(R Z2677 u120 120),Z5593,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z289,Z3800,(R Z6813 u68 68),Z289⟩,⟨Z1323,Z4551,Z1323,Z1323⟩,⟨Z2136,(R Z5185 u14 14),Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z5867,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4027,Z7495,(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),Z4771,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z5325,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3049,Z6134,Z3049,Z3049⟩⟩,⟨⟨Z934,Z4228,Z7806,Z934⟩,⟨Z1756,Z4850,Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z5432,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3309,(R Z6398 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z6654,Z88⟩,⟨Z1187,Z4415,Z1187,Z1187⟩,⟨Z1974,(R Z5114 u14 14),Z1974,Z1974⟩,⟨(R u56 Z2746 56),Z5653,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z317,Z3864,(R Z6854 u68 68),Z317⟩,⟨Z1376,Z4616,Z1376,Z1376⟩,⟨(R Z2210 u44 44),Z5208,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2979,(R Z5992 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R Z776 u75 75),(R Z4131 u14 14),Z7559,(R Z776 u75 75)⟩,⟨(R u93 Z1534 93),Z4790,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z5347,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3083,(R Z6196 u74 74),Z3083,Z3083⟩⟩,⟨⟨Z983,Z4263,Z983,Z983⟩,⟨(R u103 Z1809 103),Z4875,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),Z5462,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3333,Z6438,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z154,Z3671,Z6684,Z154⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4472,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u103 Z2025 103),(R Z5133 u14 14),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2785,Z5706,Z2785,Z2785⟩⟩,⟨⟨Z347,Z3962,Z7010,Z347⟩,⟨Z1418,Z4692,Z1418,Z1418⟩,⟨(R u108 Z2276 108),Z5233,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3000,(R (R Z6026 u64 64) u68 68),Z3000,Z3000⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4152 u14 14),(R (R Z7696 u64 64) u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1582 93),Z4811,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z5368,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3179 u64 64),(R (R Z6252 u75 75) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u24 Z1001 24),Z4310,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1843 u44 44),(R Z5058 u14 14),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2579 49),Z5518,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3413,(R Z6518 u92 92),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z6566 u64 64),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z4352,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5081 u14 14),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2646 56),Z5557,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z266,Z3762,(R (R Z6771 u68 68) u75 75),Z266⟩,⟨(R u93 Z1287 93),Z4531,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2065 103),(R Z5162 u14 14),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z5746,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z479,Z4005,(R (R Z7286 u64 64) u74 74),Z479⟩,⟨(R u93 Z1486 93),(R Z4757 u14 14),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z5298,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,Z6090,Z3034,Z3034⟩⟩,⟨⟨Z920,Z4200,Z7757,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4836,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),Z5405,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3259,Z6370,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R Z6600 u64 64),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),Z4381,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1961,(R Z5100 u14 14),Z1961,Z1961⟩,⟨Z2681,Z5599,Z2681,Z2681⟩⟩,⟨⟨Z293,Z3829,(R (R Z6831 u68 68) u92 92),Z293⟩,⟨Z1342,Z4568,Z1342,Z1342⟩,⟨(R Z2157 u44 44),(R Z5192 u14 14),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2952,(R Z5960 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4039,(R Z7516 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z4775,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z5329,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,Z6148,Z3054,Z3054⟩⟩,⟨⟨Z959,Z4236,Z7815,Z959⟩,⟨Z1761,Z4856,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z5445,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3315 u120 120),Z6410,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z6662,(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),Z4420,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2006 103),(R Z5118 u14 14),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2754,Z5658,Z2754,Z2754⟩⟩,⟨⟨Z329,Z3874,(R Z6861 u68 68),Z329⟩,⟨Z1383,Z4652,Z1383,Z1383⟩,⟨(R u108 Z2218 108),Z5213,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2987,(R Z5999 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4135 u14 14),(R (R Z7587 u64 64) u92 92),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1554 29),Z4797,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2381,Z5353,Z2381,Z2381⟩,⟨(R u108 Z3090 108),(R Z6210 u74 74),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z988,Z4270,Z988,Z988⟩,⟨Z1819,Z4888,Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z5479,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3351,(R Z6446 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z164,Z3708,Z6694,Z164⟩,⟨(R u24 Z1212 24),Z4492,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2029 103),(R Z5138 u14 14),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u56 Z2791 56),Z5716,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z357,Z3981,Z7029,Z357⟩,⟨Z1426,Z4703,Z1426,Z1426⟩,⟨(R u108 Z2280 108),Z5242,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3007,(R Z6036 u74 74),Z3007,Z3007⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4164 u14 14),(R Z7706 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z4815,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,Z5373,Z2435,Z2435⟩,⟨Z3195,(R Z6262 u75 75),Z3195,Z3195⟩⟩,⟨⟨Z1005,Z4316,Z1005,Z1005⟩,⟨(R u108 Z1849 108),(R Z5062 u14 14),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2589 49),Z5523,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3422,(R (R Z6532 u64 64) u92 92),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z6572,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z4364,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R Z5086 u14 14),Z1937,Z1937⟩,⟨Z2662,Z5578,Z2662,Z2662⟩⟩,⟨⟨Z277,Z3767,(R Z6800 u68 68),Z277⟩,⟨Z1304,Z4536,Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R Z5175 u14 14),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z5780,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z524,Z4009,(R Z7354 u75 75),Z524⟩,⟨(R u93 Z1490 93),(R Z4762 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z5313,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,(R Z6102 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z924,Z4208,(R Z7767 u64 64),Z924⟩,⟨Z1730,Z4840,Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z5411,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3291,Z6380,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z6612,(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),Z4388,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1965,(R Z5104 u14 14),Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z5605,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z297,Z3848,(R (R (R Z6838 u64 64) u68 68) u92 92),Z297⟩,⟨(R (R Z1356 u74 74) u92 92),Z4588,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2162 u44 44),Z5197,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2964,(R (R Z5966 u68 68) u75 75),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z713 80),Z4047,Z7531,(R u80 Z713 80)⟩,⟨(R u29 Z1509 29),Z4781,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z5337,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6156,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z968,Z4248,(R Z7841 u64 64),Z968⟩,⟨(R Z1786 u39 39),Z4862,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2523 49),Z5452,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,Z6418,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R Z6670 u64 64),(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),Z4444,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2011 103),(R Z5124 u14 14),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2777,Z5666,Z2777,Z2777⟩⟩,⟨⟨Z334,Z3878,(R (R Z6873 u64 64) u68 68),Z334⟩,⟨(R Z1408 u92 92),Z4667,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2229,Z5220,Z2229,Z2229⟩,⟨Z2991,(R Z6010 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z812 80),(R Z4143 u14 14),Z7609,(R u80 Z812 80)⟩,⟨(R u29 Z1564 29),Z4801,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z5358,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6218 u74 74),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z992,Z4277,Z992,Z992⟩,⟨Z1825,Z4893,Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z5494,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,(R Z6498 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3719,(R Z6708 u64 64),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4507,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2043,(R Z5143 u14 14),Z2043,Z2043⟩,⟨Z2828,Z5722,Z2828,Z2828⟩⟩,⟨⟨(R u24 Z365 24),Z3987,(R Z7120 u92 92),(R u24 Z365 24)⟩,⟨(R Z1436 u12 12),Z4723,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5255,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3016,Z6050,Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4172 u14 14),(R Z7718 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z4820,Z1606,Z1606⟩,⟨(R (R Z2459 u16 16) u64 64),Z5380,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3206,(R Z6278 u75 75),Z3206,Z3206⟩⟩,⟨⟨Z1009,Z4324,Z1009,Z1009⟩,⟨Z1856,(R Z5067 u14 14),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z5531,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3430,Z6540,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z6554,(R u1 Z8 1)⟩,⟨(R (R Z1039 u68 68) u92 92),Z4336,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u45 Z1879 45),(R Z5073 u14 14),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),Z5537,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R (R Z6730 u64 64) u68 68),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4516,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2048,(R Z5152 u14 14),Z2048,Z2048⟩,⟨(R u103 Z2833 103),Z5737,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z383,Z3996,Z7165,Z383⟩,⟨(R u29 Z1471 29),Z4732,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2289 108),Z5263,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3026,Z6070,Z3026,Z3026⟩⟩,⟨⟨Z900,(R Z4187 u14 14),Z7733,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4826,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5387,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R Z3232 u64 64),Z6352,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,Z6586,(R u65 Z29 65)⟩,⟨(R u24 Z1111 24),Z4372,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1947,(R Z5091 u14 14),Z1947,Z1947⟩,⟨Z2674,Z5586,Z2674,Z2674⟩⟩,⟨⟨Z286,Z3793,(R Z6809 u68 68),Z286⟩,⟨Z1319,Z4547,Z1319,Z1319⟩,⟨(R u109 Z2121 109),(R Z5181 u14 14),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z5815,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4016,(R Z7390 u75 75),(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),Z4768,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z5318,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3046,(R Z6126 u92 92),Z3046,Z3046⟩⟩,⟨⟨Z931,Z4219,(R Z7786 u64 64),Z931⟩,⟨Z1737,Z4847,Z1737,Z1737⟩,⟨(R u113 Z2512 113),Z5425,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3300,Z6392,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,Z6622,(R u65 Z68 65)⟩,⟨(R u24 Z1158 24),Z4404,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1971,(R Z5110 u14 14),Z1971,Z1971⟩,⟨Z2734,Z5624,Z2734,Z2734⟩⟩,⟨⟨Z305,Z3857,(R (R Z6847 u64 64) u68 68),Z305⟩,⟨Z1368,Z4604,Z1368,Z1368⟩,⟨Z2189,Z5205,Z2189,Z2189⟩,⟨Z2973,(R (R Z5986 u68 68) u92 92),Z2973,Z2973⟩⟩,⟨⟨(R Z747 u16 16),(R Z4127 u14 14),Z7544,(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z4787,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z5342,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3079,(R Z6180 u74 74),Z3079,Z3079⟩⟩,⟨⟨Z979,Z4258,(R Z7848 u64 64),Z979⟩,⟨(R u103 Z1796 103),Z4871,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),Z5458,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,Z6432,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z6678,(R u65 Z130 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4467,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u103 Z2021 103),(R Z5129 u14 14),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2782 u120 120),Z5699,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z3883,(R Z6900 u64 64),(R u103 Z344 103)⟩,⟨Z1414,Z4687,Z1414,Z1414⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5229,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2997,(R Z6020 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z819 80),(R Z4148 u14 14),(R Z7688 u92 92),(R u80 Z819 80)⟩,⟨(R u29 Z1569 29),Z4807,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z5364,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6238 u75 75),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z998,Z4296,Z998,Z998⟩,⟨Z1837,Z4902,Z1837,Z1837⟩,⟨Z2575,Z5508,Z2575,Z2575⟩,⟨Z3384,(R Z6512 u92 92),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,Z6562,(R u1 Z16 1)⟩,⟨(R u29 Z1044 29),Z4348,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z5077 u14 14),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,Z5542,Z2626,Z2626⟩⟩,⟨⟨Z247,Z3759,(R (R Z6766 u68 68) u75 75),Z247⟩,⟨Z1278,Z4527,Z1278,Z1278⟩,⟨(R u103 Z2058 103),(R Z5158 u14 14),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z5742,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4001,(R Z7266 u74 74),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),(R Z4754 u14 14),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z5283,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3031,Z6084,Z3031,Z3031⟩⟩,⟨⟨Z906,Z4196,Z7742,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4832,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2481 80),Z5401,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3245,Z6366,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z6596,Z35⟩,⟨Z1139,Z4378,Z1139,Z1139⟩,⟨Z1956,(R Z5096 u14 14),Z1956,Z1956⟩,⟨Z2678,Z5595,Z2678,Z2678⟩⟩,⟨⟨Z290,Z3801,(R (R Z6817 u64 64) u68 68),Z290⟩,⟨Z1326,Z4552,Z1326,Z1326⟩,⟨Z2154,(R Z5186 u14 14),Z2154,Z2154⟩,⟨(R u113 Z2939 113),Z5868,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4028,Z7496,(R Z537 u12 12)⟩,⟨(R u93 Z1499 93),Z4772,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z5326,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3050,Z6136,Z3050,Z3050⟩⟩,⟨⟨Z936,Z4231,(R Z7807 u64 64),Z936⟩,⟨Z1757,Z4852,Z1757,Z1757⟩,⟨(R u113 Z2516 113),Z5433,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3311 u120 120),(R Z6400 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,Z6656,(R u1 Z89 1)⟩,⟨Z1192,Z4416,Z1192,Z1192⟩,⟨Z1975,(R Z5115 u14 14),Z1975,Z1975⟩,⟨(R u56 Z2748 56),Z5654,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z321,Z3866,(R (R Z6855 u64 64) u68 68),Z321⟩,⟨Z1378,Z4619,Z1378,Z1378⟩,⟨(R Z2211 u44 44),Z5210,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2983,(R Z5994 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4132 u14 14),(R Z7580 u92 92),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1535 93),Z4792,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z5350,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u108 Z3084 108),(R Z6198 u74 74),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z984,Z4264,Z984,Z984⟩,⟨(R u103 Z1810 103),Z4884,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2532 49),Z5463,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3335,Z6440,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z160,Z3672,(R Z6686 u64 64),Z160⟩,⟨(R u24 Z1209 24),Z4476,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2026 103),(R Z5135 u14 14),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2786 u120 120),Z5712,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z353,(R Z3978 u14 14),Z7014,Z353⟩,⟨Z1420,Z4699,Z1420,Z1420⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5234,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3002,(R (R Z6028 u64 64) u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u80 Z823 80),(R Z4155 u14 14),(R Z7697 u92 92),(R u80 Z823 80)⟩,⟨(R u93 Z1583 93),Z4812,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5370,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3180 u64 64),(R Z6254 u75 75),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u24 Z1002 24),Z4311,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1845,(R Z5059 u14 14),Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z5519,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3417,(R Z6520 u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z6567 u64 64),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4358,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),(R Z5082 u14 14),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2647 56),Z5558,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z268 u14 14),Z3763,(R (R Z6773 u68 68) u75 75),(R Z268 u14 14)⟩,⟨(R u93 Z1292 93),Z4532,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2069,(R Z5163 u14 14),Z2069,Z2069⟩,⟨(R u56 Z2852 56),Z5750,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4006,(R (R Z7291 u64 64) u74 74),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1487 93),(R Z4758 u14 14),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z5302,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,Z6092,Z3035,Z3035⟩⟩,⟨⟨Z921,Z4203,(R Z7758 u64 64),Z921⟩,⟨Z1712,Z4837,Z1712,Z1712⟩,⟨(R u49 Z2498 49),Z5407,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3260,Z6371,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,Z6606,(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),Z4382,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1962,(R Z5101 u14 14),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z5601,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z294,Z3830,(R (R Z6833 u68 68) u92 92),Z294⟩,⟨Z1351,Z4571,Z1351,Z1351⟩,⟨(R Z2158 u44 44),Z5193,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2958,(R (R Z5962 u68 68) u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4040,(R Z7517 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),Z4777,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z5330,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3056,Z6150,Z3056,Z3056⟩⟩,⟨⟨Z960,Z4243,(R Z7816 u64 64),Z960⟩,⟨Z1762,Z4857,Z1762,Z1762⟩,⟨(R u113 Z2520 113),Z5447,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3316 u120 120),Z6412,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,Z6664,(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),Z4423,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2007 103),(R Z5120 u14 14),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2768,Z5660,Z2768,Z2768⟩⟩,⟨⟨(R u103 Z330 103),Z3875,(R (R Z6862 u64 64) u68 68),(R u103 Z330 103)⟩,⟨Z1401,Z4655,Z1401,Z1401⟩,⟨(R u108 Z2220 108),Z5215,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2988,(R Z6000 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4136 u14 14),Z7589,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1555 29),Z4798,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z5354,Z2382,Z2382⟩,⟨(R u108 Z3092 108),(R Z6212 u74 74),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z989,Z4272,Z989,Z989⟩,⟨Z1821,Z4889,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z5491,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3352,(R Z6448 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3710,Z6696,(R Z165 u12 12)⟩,⟨(R u24 Z1213 24),Z4495,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2030,(R Z5139 u14 14),Z2030,Z2030⟩,⟨(R u56 Z2796 56),Z5718,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u24 Z359 24),Z3983,(R Z7030 u64 64),(R u24 Z359 24)⟩,⟨Z1428,Z4704,Z1428,Z1428⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5244,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3009,(R Z6038 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4167 u14 14),(R Z7707 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z4816,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5375,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3198,(R Z6270 u75 75),Z3198,Z3198⟩⟩,⟨⟨(R u24 Z1006 24),Z4318,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1850,(R Z5063 u14 14),Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z5526,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3424,Z6534,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,Z6578,(R u65 Z25 65)⟩,⟨Z1095,Z4366,Z1095,Z1095⟩,⟨Z1940,(R Z5087 u14 14),Z1940,Z1940⟩,⟨Z2663,Z5579,Z2663,Z2663⟩⟩,⟨⟨Z281,Z3769,(R Z6801 u68 68),Z281⟩,⟨Z1307,Z4542,Z1307,Z1307⟩,⟨(R u45 Z2090 45),(R Z5176 u14 14),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u56 Z2861 56) u64 64),Z5787,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z525,Z4011,(R Z7356 u75 75),Z525⟩,⟨(R u93 Z1491 93),(R Z4763 u14 14),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z5314,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,(R Z6106 u75 75),Z3042,Z3042⟩⟩,⟨⟨Z926,Z4210,Z7770,Z926⟩,⟨Z1731,Z4842,Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z5416,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3293,Z6382,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z6614,(R u1 Z43 1)⟩,⟨Z1148,Z4396,Z1148,Z1148⟩,⟨Z1966,(R Z5105 u14 14),Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z5606,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,Z3850,(R Z6839 u68 68),Z298⟩,⟨(R (R Z1357 u74 74) u92 92),Z4595,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2165 108),Z5198,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,(R (R Z5968 u68 68) u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z722 u74 74),Z4048,Z7540,(R Z722 u74 74)⟩,⟨(R u93 Z1527 93),Z4782,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z5338,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3074 u64 64),Z6158,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z969,Z4251,(R Z7842 u64 64),Z969⟩,⟨(R Z1787 u39 39),Z4863,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2524 49),Z5453,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z6420,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R Z6671 u64 64),(R u1 Z103 1)⟩,⟨Z1200,Z4451,Z1200,Z1200⟩,⟨(R u103 Z2013 103),(R Z5125 u14 14),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2778,Z5669,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z335 103),Z3879,(R Z6876 u68 68),(R u103 Z335 103)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4671,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R Z2241 u75 75),Z5223,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2993,(R Z6012 u68 68),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4144 u14 14),Z7610,(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1565 29),Z4802,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z5360,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6220 u74 74),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u24 Z994 24),Z4280,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1828,Z4895,Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z5500,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R Z6500 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3722,(R Z6712 u64 64),(R u1 Z206 1)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4508,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u56 Z2044 56),(R Z5145 u14 14),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u103 Z2829 103),Z5723,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z366,Z3990,Z7146,Z366⟩,⟨(R Z1437 u12 12),Z4724,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 Z2285 108),Z5258,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3018,(R Z6058 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4179 u14 14),(R (R Z7722 u64 64) u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4821,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5381,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3207,(R Z6280 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z1019,Z4326,Z1019,Z1019⟩,⟨(R u108 Z1858 108),(R Z5068 u14 14),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2604 113),Z5532,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,Z6546,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42574 ok42574)
