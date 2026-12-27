import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s37279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 8560226075896518934540) (lf 57349)) (node (lf 90068884478223274941366282) (lf 6346391609265000529936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 9371765736944066543656) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129425576) (lf 698136016963354636) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9740205152083120300036) (lf 3449251) (lf 140753863868472) (lf 9740205152083120300036)) (node (lf 64325255864357) (lf 109960827043856) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879364) (lf 136350985551916) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 112434528969722038816768052) (lf 138005084798996) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5435957257) (lf 954870333990141982) (lf 5435957257) (lf 5435957257)) (node (lf 4362575925) (lf 954863187030343734) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 7896125296833490157620) (lf 6241820749) (lf 6241820749)) (node (lf 16712130793) (lf 114359611818040) (lf 16712130793) (lf 16712130793))) (node (node (lf 88253503491431971867082756) (lf 954868679756505152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 9371729702649489375262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 9372062992111659581512) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 1099008061853302892) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3391829) (lf 1108015258624950292) (lf 1204359)) (node (lf 1062952877763674276) (lf 7527028265980833103888) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 9150503887250951602216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590604) (lf 1130533258238197772) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112709673787531) (lf 711647910458277904) (lf 9076843028238220197958) (lf 112709673787531)) (node (lf 65424767508519) (lf 139647641436176) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134471) (lf 7896026214343152943150) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040563618382004) (lf 130852286480406) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47830836371463) (lf 13087604776) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564735) (lf 1144024266984898632) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 105565330604086) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719085) (lf 1130517868833275972) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526037914533249156) (lf 954875276826345539) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 9298023791147809767454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 136353669906516) (lf 15906709733) (lf 15906709733)) (node (lf 3211543) (lf 639588113840177160) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 1044925280483213348) (lf 2483200005)) (node (lf 855780147877691534) (lf 9371720687753653223440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999913480043151502) (lf 6715425585324827770924) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1135037413527748780) (lf 891797947900542990) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7527046286980976582794) (lf 1116971880478695440) (lf 1153056760375722092) (lf 7527046286980976582794)) (node (lf 66524816023607) (lf 774711505353801768) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745097) (lf 112161863598126) (lf 1745097) (lf 1745097)) (node (lf 136905775538391) (lf 1130531060825522212) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1302559) (lf 1135001672419401772) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 1144050655263965304) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 136351656640566) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099734106302) (lf 1130531063107223622) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6715398561535624495238) (lf 14362894422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 9298275992726942973982) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 85221546491912) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 891803990382395400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3211631) (lf 8560226090190170095654) (lf 2617434119)) (node (lf 1369119578441187344) (lf 7084369458605781860368) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 14027399313) (lf 9150449846254446313516) (lf 14027399313) (lf 14027399313)) (node (lf 16577896691) (lf 137999715434516) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 1335452) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 963864888726962220) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 7379517383576880857140) (lf 2056413) (lf 2056413)) (node (lf 9150697582724241866934) (lf 1044926383417786406) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1581201) (lf 1135002771931029550) (lf 1581201) (lf 1581201)) (node (lf 1728707) (lf 6715389548831227346974) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 9150548936441364922432) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 1098992668690514000) (lf 3187075) (lf 3187075))) (node (node (lf 2751766537) (lf 1144050657881211000) (lf 2751766537) (lf 2751766537)) (node (lf 13758980235) (lf 95668786282536) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 108862053597192) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 1044943972181000200) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 90119) (lf 3260743) (lf 1153051256375050252) (lf 90119)) (node (lf 11745452171) (lf 7084261372214724771856) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 9150449844055423057960) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020815994978472) (lf 738675560435449868) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11476770955) (lf 3391869) (lf 9076689904751377694788) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 9298077826646756917264) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 9372062976718496792620) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 90170355646486) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14026940557) (lf 13087522846) (lf 14026940557) (lf 14026940557)) (node (lf 8389107765) (lf 1144014371380248630) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 9371864822732938641460) (lf 16980386013) (lf 16980386013)) (node (lf 17249018089) (lf 129752774836280) (lf 17249018089) (lf 17249018089))) (node (node (lf 99517413531813) (lf 12885426211) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 98966650126366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 9298113888429124780108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 1108015258960576620) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3490135) (lf 891803990382395414) (lf 1335435)) (node (lf 1062952877763625100) (lf 9150341744470226436112) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966988999) (lf 117659019165736) (lf 14966988999) (lf 14966988999)) (node (lf 139104127639757) (lf 1107970729880502284) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95117487743109) (lf 819734300642795536) (lf 1153049061915164752) (lf 95117487743109)) (node (lf 93696104730989123407855654) (lf 756691609286148126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650887) (lf 9371765740242601426990) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 747687708499165220) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044239291965458) (lf 783720904101576748) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8523358271) (lf 1135019266753396812) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 7896107283534492270646) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131228) (lf 1130533261996294212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811120685952419553314) (lf 13690830915) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 40136939708425) (lf 9150503881753393463326) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 123159664394326) (lf 16443613413) (lf 16443613413)) (node (lf 3326231) (lf 936826793187459080) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 8707800041680603316260) (lf 11074117765)) (node (lf 1071961176664227982) (lf 95667175669776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770662473870) (lf 9297969755648862617644) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1648378493627318318) (lf 1130531059349127182) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 17043571204107) (lf 1143993478645571600) (lf 17043571204107) (lf 17043571204107)) (node (lf 66524816023593) (lf 918826693429919784) (lf 66524816023593) (lf 66524816023593)) (node (lf 2040033) (lf 116559910174766) (lf 2040033) (lf 2040033)) (node (lf 140204444672183) (lf 1130537657895387172) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960982613777399822) (lf 819750794189783086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 6641584558137745408030) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 109964048269376) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002361) (lf 1130534361642156102) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8486322024707295297670) (lf 1144031966183538774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 7084324435803647606824) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 10402037768) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 107756703383560) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3342703) (lf 1153049059096592422) (lf 13355835527)) (node (lf 12282405043) (lf 100065222246416) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 109962706092076) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 138001863180308) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745353871) (lf 138551552606332) (lf 11745353871) (lf 11745353871)) (node (lf 2056381) (lf 1144008873822109740) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 9150404814656219037748) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 1071947981182058534) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 303139) (lf 12080144436) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 94568603549726) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 9150593972437638709312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 140754334384208) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 774704907478728720) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 7084360464600666636328) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196222757368004680) (lf 127553751547912) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 1098992666072973320) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 8560226076996030562318) (lf 548883)) (node (lf 59926403964965) (lf 86871082516496) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629957) (lf 109962437656616) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 137998104985612) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3506557) (lf 1153035866970128452) (lf 1155085)) (node (lf 1098981675319574692) (lf 9298113855443775946768) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134705007206597) (lf 7527082325669036064814) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028021) (lf 107762541953046) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 115460667555987) (lf 1135014319085289502) (lf 115460667555987) (lf 115460667555987)) (node (lf 12953559197) (lf 12886179904) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 123157382692916) (lf 14832803997) (lf 14832803997)) (node (lf 2089211) (lf 134150821412920) (lf 2089211) (lf 2089211))) (node (node (lf 125906229469349) (lf 1135012667535679552) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 100066161770526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258181) (lf 123158993305676) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 1099009161364930670) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3318163) (lf 140751447654422) (lf 1089541)) (node (lf 7449468967) (lf 6641602564839673528336) (lf 7449468967) (lf 7449468967)) (node (lf 16040730767) (lf 136350717116456) (lf 16040730767) (lf 16040730767)) (node (lf 139104127590573) (lf 85221680791566) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552868493) (lf 918813493921341456) (lf 1153055658985029712) (lf 112711552868493)) (node (lf 104465887019174) (lf 864778000343236638) (lf 104465887019174) (lf 104465887019174)) (node (lf 16711868629) (lf 105564793733166) (lf 16711868629) (lf 16711868629)) (node (lf 69826975260759) (lf 882795697320525860) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 253979) (lf 918828892922937388) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 1144030864054665300) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 112162400469046) (lf 14967038111) (lf 14967038111)) (node (lf 9335178535360133824700) (lf 1130537660042870852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059377319) (lf 1135019269370642508) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 117658348077086) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 136354475212896) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 107756703105032) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3260777) (lf 1153035864822644772) (lf 1105927)) (node (lf 4362461225) (lf 6715425569931664982032) (lf 4362461225) (lf 4362461225)) (node (lf 53331750395921) (lf 7822239236948668891180) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 1130534357884059662) (lf 16040943791) (lf 16040943791))) (node (node (lf 81604190059559036492267526) (lf 107213927710764) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11511308769138242404392) (lf 1116985077034582056) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761939) (lf 117659421818926) (lf 761939) (lf 761939)) (node (lf 140204310421687) (lf 91269867438118) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12953313437) (lf 900815593925050414) (lf 12953313437) (lf 12953313437)) (node (lf 140750441922748) (lf 7527028273677414498334) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821457) (lf 112163071557696) (lf 17248821457) (lf 17248821457)) (node (lf 141304358969537) (lf 1130538759688732742) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 57727112241189) (lf 1135030259721961539) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 94569274638376) (lf 15638077641) (lf 15638077641)) (node (lf 15638257831) (lf 16844505096) (lf 15638257831) (lf 15638257831)) (node (lf 3211569) (lf 134148203675656) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541129293829) (lf 3309941) (lf 1044942872669356088) (lf 22541129293829)) (node (lf 16308953267) (lf 7379562399781945344016) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 9298077842039919706156) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 138002668584980) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1140973581) (lf 810734798842003486) (lf 1140973581) (lf 1140973581)) (node (lf 2056383) (lf 11678220334) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 7822284277342989189172) (lf 1728667) (lf 1728667)) (node (lf 1693419988264583272) (lf 1107976778201088038) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1351843) (lf 12214255651) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 6641611579735509680158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 138551351017536) (lf 1876163) (lf 1876163)) (node (lf 3391749) (lf 1130534363923857512) (lf 3391749) (lf 3391749))) (node (node (lf 57728185999369) (lf 900805697045331984) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 98967321215016) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196222757367775272) (lf 130852286480392) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3440961) (lf 1108013059601661960) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 936838887815544852) (lf 1204357)) (node (lf 59926403915789) (lf 6346436645261274316816) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 7822338313941447966760) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 936833944040112140) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 3441023) (lf 1153051260133146692) (lf 42334217707533)) (node (lf 134153036538020) (lf 9298167898639304491024) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426780905495) (lf 9297969756748374245422) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 114359611818006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243039678052057092) (lf 900827139132686376) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980091061) (lf 918844285615964232) (lf 16980091061) (lf 16980091061)) (node (lf 9298167940976408625308) (lf 7379562420672666271798) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14020088513050675347548) (lf 17181925432) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125905692565637) (lf 13423370312) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512007) (lf 7822284265248361283614) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 9298276018015710412876) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 140754334629998) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 7674593222366639472676) (lf 4630585349)) (node (lf 131403384971431) (lf 7822194185559232315408) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966907023) (lf 6641611587432091074604) (lf 14966907023) (lf 14966907023)) (node (lf 1135037413930598572) (lf 85221681070094) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552966797) (lf 1008885487811190800) (lf 1153056760107286632) (lf 112711552966797)) (node (lf 135252682399910) (lf 10604478494) (lf 135252682399910) (lf 135252682399910)) (node (lf 1761481) (lf 109962840309806) (lf 1761481) (lf 1761481)) (node (lf 113039213253971786519461942) (lf 936838892849070116) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1269899) (lf 1008900880973979692) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 16644276344) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 123157516910646) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 140754334285892) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127004935774343) (lf 14228676692) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532530700077023300) (lf 9371954882630858309662) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986815079) (lf 138555109113976) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 936838887815544840) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 1044926379994841126) (lf 4764803079)) (node (lf 3020234769) (lf 98965710602256) (lf 3020234769) (lf 3020234769)) (node (lf 1513262256791027728) (lf 9371765739143089799212) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114718383) (lf 140747891392526) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387271) (lf 112163273539660) (lf 96216999387271) (lf 96216999387271)) (node (lf 1007677) (lf 864785696924631084) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 139649654702126) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 891803996086911014) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286289) (lf 11677491246) (lf 1286289) (lf 1286289)) (node (lf 680003) (lf 9297915704756752678942) (lf 680003) (lf 680003)) (node (lf 843877) (lf 9150539929242110165056) (lf 843877) (lf 843877)) (node (lf 1157564759124213952) (lf 1130531063778312272) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 31338833174537) (lf 16912449603) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996939) (lf 6715398561528040243240) (lf 5167996939) (lf 5167996939)) (node (lf 16577781959) (lf 10402332680) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 1044942872669356040) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3277175) (lf 140751447654456) (lf 9740205138888510980100)) (node (lf 31339638579221) (lf 9150449830861283524624) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 9371900847131911159852) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 138004547862548) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5435957263) (lf 864777994370547742) (lf 5435957263) (lf 5435957263)) (node (lf 1400987) (lf 918833290499686452) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 9298023803242437673012) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 107762541953080) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351717) (lf 1116999922186387510) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 7527055295275178770462) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 123158724870216) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 1130538761970434152) (lf 3547567) (lf 3547567))) (node (node (lf 127554691580068) (lf 1116978479159509008) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947084) (lf 7896026211044618059816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899561) (lf 135250333057032) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 7674485122781442850828) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 9076734909961325903884) (lf 90117)) (node (lf 11745468587) (lf 6420178585559972954128) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 7379562412976084877352) (lf 130305886871693) (lf 130305886871693)) (node (lf 1049465172316979368) (lf 85221546557452) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1006739467) (lf 3187075) (lf 140753998102584) (lf 1006739467)) (node (lf 64325255864341) (lf 7822338300747308433424) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 138550008840236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 112434676543674628493180980) (lf 135250333057044) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956877) (lf 963857187447791646) (lf 9731956877) (lf 9731956877)) (node (lf 4362575917) (lf 12215091254) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 112162266251316) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283625) (lf 138002668585016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88255274378863047984037892) (lf 954870336271843392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 6715425577628246376478) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 7896161338824648720460) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 1130537662727225452) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3424597) (lf 140753326931988) (lf 1335431)) (node (lf 1062944631225090188) (lf 7822176171160722800656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027415751) (lf 9298077839840896450600) (lf 14027415751) (lf 14027415751)) (node (lf 13429788191944845590572) (lf 1071941932861472780) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293049483) (lf 756694357259911184) (lf 1153049061244076102) (lf 95118293049483)) (node (lf 65424767508503) (lf 9298275985030361579536) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650899) (lf 100067235512366) (lf 16577650899) (lf 16577650899)) (node (lf 9150688575524852891828) (lf 138004682096662) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47832447049751) (lf 1116999921246863400) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 954875281658249292) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 9150449851752004452406) (lf 8523604055) (lf 8523604055)) (node (lf 141304224719069) (lf 1044942876092203076) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526040113556504708) (lf 954875284275494988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9371810767442782191646) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 138552693194836) (lf 16443580645) (lf 16443580645)) (node (lf 3227927) (lf 936825693675814920) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 7674728330355460833316) (lf 4630683653)) (node (lf 1071961176664260774) (lf 6641611572038928285712) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071971074081079438) (lf 7379508371979579588652) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1957999) (lf 1130512367651176462) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 1116999919636250640) (lf 1153056760912593012) (lf 7527046286980775231620)) (node (lf 35737953542185) (lf 783718704608559144) (lf 35737953542185) (lf 35737953542185)) (node (lf 2040021) (lf 9150503890549486485550) (lf 2040021) (lf 2040021)) (node (lf 136905775538359) (lf 1062939682415673380) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 34636696838159) (lf 1144008871808360492) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 1144052854287220860) (lf 12819226783) (lf 12819226783)) (node (lf 193520556818512) (lf 138550679928886) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445881521099733975230) (lf 1062958374113345606) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322024707362447522) (lf 1117010368419266646) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147973) (lf 6420241649148895789096) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 137998104625160) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 936839987327189000) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3244399) (lf 9002947947960004640806) (lf 4764917767)) (node (lf 1369129474045837328) (lf 7379517363785671557136) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 15101206673) (lf 9298023798844391161900) (lf 15101206673) (lf 15101206673)) (node (lf 16443662547) (lf 91269867290644) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911367) (lf 1278019) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548467) (lf 11544002604) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 7822239241346715402292) (lf 1810587) (lf 1810587)) (node (lf 9372063017957162926262) (lf 1130531060959739942) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1843345) (lf 1135014320159031342) (lf 1843345) (lf 1843345)) (node (lf 1613893) (lf 7084324430306089467934) (lf 1613893) (lf 1613893)) (node (lf 843811) (lf 9298122889031309770816) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 1130537660848177232) (lf 3195139) (lf 3195139))) (node (node (lf 7046766629) (lf 1144052852273938499) (lf 7046766629) (lf 7046766629)) (node (lf 1925323) (lf 9150368779262130241576) (lf 1925323) (lf 1925323)) (node (lf 66527500738633) (lf 138001997414408) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 1107994367903711240) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 7674584203072756809742) (lf 155655)) (node (lf 15772016811) (lf 7379409277394614468624) (lf 15772016811) (lf 15772016811)) (node (lf 130306960662733) (lf 9298023796645367906344) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 747682759690207244) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3416479) (lf 1153030369411907652) (lf 11476787339)) (node (lf 134702322573477) (lf 9371864802941729341456) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832804037) (lf 9372080991117006307372) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576181) (lf 91269867290646) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114358941237388) (lf 1116979577060089886) (lf 114358941237388) (lf 114358941237388)) (node (lf 8389107757) (lf 918839887569453120) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 116560312827956) (lf 15101304989) (lf 15101304989)) (node (lf 1024123) (lf 138004547862584) (lf 1024123) (lf 1024123))) (node (node (lf 95119098552453) (lf 12886237248) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 9150395795362336374814) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9371900864724097204300) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 1130538762238869612) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3359067) (lf 936856480001851414) (lf 1597579)) (node (lf 1433647) (lf 9297915697060171284496) (lf 1433647) (lf 1433647)) (node (lf 16040730823) (lf 9150548923247225389096) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639725) (lf 140747891376140) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112709673787525) (lf 819734301515366416) (lf 9076861048134287851600) (lf 112709673787525)) (node (lf 93696104730989123407855638) (lf 774706007795662878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 7379562416274619760686) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511255) (lf 1130494776941264932) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777044238822162438) (lf 878297596391964716) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309023) (lf 14228357204) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 109963377180726) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131196) (lf 1071964473856475204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811084653856798556166) (lf 13691805772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 9298077834343338311710) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 136353804124246) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 140747017928712) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 8781587017975575740452) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 9150368766067990708240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 9371756731943835041836) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182190) (lf 1062934733740933134) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 17043571204103) (lf 107212988186654) (lf 17043571204103) (lf 17043571204103)) (node (lf 11511056563710617616424) (lf 954855490448949288) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2040009) (lf 9150539919346505515054) (lf 2040009) (lf 2040009)) (node (lf 136905775440055) (lf 1107975678689460260) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 999903581552459918) (lf 878301994572759086) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 6715371534432717832222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821469) (lf 9150485886046581620800) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002337) (lf 1098987171132375110) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 7379472340983537303592) (lf 14027399365) (lf 14027399365)) (node (lf 16040927463) (lf 8254554120) (lf 16040927463) (lf 16040927463)) (node (lf 3195179) (lf 108856349229064) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 9076861025044543668262) (lf 13356032135)) (node (lf 12148170899) (lf 9150404794865009737744) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 7822338316140471222316) (lf 5704933395) (lf 5704933395)) (node (lf 16309182643) (lf 108862053597204) (lf 16309182643) (lf 16309182643))) (node (node (lf 6420178585566483398790) (lf 139651064234110) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564851) (lf 810743600907714606) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 9297978767246163886132) (lf 1826971) (lf 1826971)) (node (lf 66528440393785) (lf 1130534359494672422) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 319523) (lf 1116999922052169780) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 9150359766565317345310) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 9298167925027583557696) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 1062977065811017832) (lf 3318163) (lf 3318163))) (node (node (lf 3825541129) (lf 810733704497758224) (lf 3825541129) (lf 3825541129)) (node (lf 59928551710789) (lf 7379508369780556333096) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196222757368004648) (lf 138004279394312) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3350935) (lf 1107999865461932040) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 9076734911060837531662) (lf 77978150488493595035746308)) (node (lf 3020201997) (lf 9150296708473952649232) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 9150485872852442087464) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 882790748511567884) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740152582155) (lf 3539325) (lf 9076843027138708570180) (lf 24740152582155)) (node (lf 134153036538034) (lf 9371900831738748370960) (lf 134153036538034) (lf 134153036538034)) (node (lf 1098999269653364932) (lf 7822230230848925761582) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205941) (lf 138001863180310) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801122323) (lf 1144001175226966046) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980123837) (lf 1116998271174115392) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 9150593965840568942644) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 138005084799032) (lf 2056435) (lf 2056435))) (node (node (lf 125905424130181) (lf 1135014321366990912) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 9150404802561591132190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 136353133035596) (lf 7047258149) (lf 7047258149)) (node (lf 3326223) (lf 1130537662861443182) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3375457) (lf 140753058463766) (lf 872488965)) (node (lf 7449468943) (lf 6715389541134645952528) (lf 7449468943) (lf 7449468943)) (node (lf 16040681671) (lf 139649252048936) (lf 16040681671) (lf 16040681671)) (node (lf 130307497500845) (lf 738675560569667598) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 954842291477438480) (lf 1153056758496673872) (lf 95118293049477)) (node (lf 1107989974220161190) (lf 900806797362266142) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1761493) (lf 9150449847353957941294) (lf 1761493) (lf 1761493)) (node (lf 69826975162455) (lf 891802896575283236) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1286299) (lf 918841537910636588) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 14362574934) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 9371864823832450269238) (lf 2089183) (lf 2089183)) (node (lf 2089087) (lf 1107993270875504708) (lf 2089087) (lf 2089087))) (node (node (lf 96218610196615) (lf 1144026468625399884) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120437257) (lf 9371909846634584522782) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 138553498501216) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 108856348950536) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1153049058962374692) (lf 1006706695)) (node (lf 3154452497) (lf 7084360451406527102992) (lf 3154452497) (lf 3154452497)) (node (lf 53331750363153) (lf 100067101294636) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 1098963530759962638) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961376916589078724614) (lf 95667980976163) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 516157) (lf 1134999475544096808) (lf 516157) (lf 516157)) (node (lf 761931) (lf 123156980039726) (lf 761931) (lf 761931)) (node (lf 140204310323415) (lf 137999849816102) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302673) (lf 900815587818102830) (lf 1302673) (lf 1302673)) (node (lf 565315) (lf 7822176178857304195102) (lf 565315) (lf 565315)) (node (lf 1843409) (lf 9298077853035035983936) (lf 1843409) (lf 1843409)) (node (lf 141304224751809) (lf 140750777180230) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3825541159) (lf 1144037459110920259) (lf 3825541159) (lf 3825541159)) (node (lf 1044949476249747652) (lf 9150359772062875484200) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 90170355646472) (lf 16577847527) (lf 16577847527)) (node (lf 3244337) (lf 17180327944) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133315338245) (lf 3162487) (lf 936857579513495608) (lf 40133315338245)) (node (lf 16308920467) (lf 7527136352371890192400) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 116559775957036) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 127553751547924) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44531361898509) (lf 878300893987373086) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466539) (lf 1116988375569465390) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 8265006135112823734324) (lf 2056395) (lf 2056395)) (node (lf 1693419988264583224) (lf 1130538757541249062) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 6715398556030482104350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 139650862661696) (lf 1876131) (lf 1876131)) (node (lf 3416479) (lf 1099005862830047336) (lf 3416479) (lf 3416479))) (node (node (lf 128104447402149) (lf 954848892573876240) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 7379517376979811090472) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196222757233557544) (lf 138004682096648) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3506497) (lf 140753058463752) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 936839987327189012) (lf 1335429)) (node (lf 95119232770189) (lf 6420223621556246741008) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 7896125290236420390952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478765) (lf 1044920335097200652) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 8560226107782356140102) (lf 9887652990688889487364)) (node (lf 1499191) (lf 9371954874934276915216) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 7084369475098456277038) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664330421) (lf 127553751547926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981059645083369476) (lf 918841537642201128) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12684992669) (lf 13423050824) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 7822284278442500816950) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 891820488761327684) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6641602578041397330052) (lf 1117002671837872200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 7896071241543333707806) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 9372062994310682837068) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 1130538762775740532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 105015105872015) (lf 94567664025616) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040648847) (lf 7379481350381815316524) (lf 16040648847) (lf 16040648847)) (node (lf 1067481769849749676) (lf 137998239203342) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6346382602072256233604) (lf 10939924496) (lf 9076870070726705397868) (lf 6346382602072256233604)) (node (lf 1107989974220161190) (lf 1116979579476443166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040023) (lf 9150485876150976970798) (lf 2040023) (lf 2040023)) (node (lf 113038991888536552793096246) (lf 936838890701586468) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14832345229) (lf 11544059948) (lf 14832345229) (lf 14832345229)) (node (lf 17114341567) (lf 16912711804) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 9150593966940080570422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953199) (lf 936857584546742342) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100617059360903) (lf 1135023662652096579) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101424440460528091144) (lf 136350046027806) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047274567) (lf 139654620758136) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 1098968476816801800) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 140748628885542) (lf 1543626759)) (node (lf 4362444817) (lf 9150395787665754980368) (lf 4362444817) (lf 4362444817)) (node (lf 14027432137) (lf 7822284272944942678060) (lf 14027432137) (lf 14027432137)) (node (lf 1144045712696983726) (lf 140754333843470) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671497359) (lf 116561320050772) (lf 10671497359) (lf 10671497359)) (node (lf 516123) (lf 900814493943660588) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 9298276001523035996206) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363734) (lf 1130512369261789222) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1581213) (lf 13087653934) (lf 1581213) (lf 1581213)) (node (lf 1614019) (lf 9371702681051725103134) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 9298113881832055013440) (lf 876645) (lf 876645)) (node (lf 1157564758855778496) (lf 1062963871671484496) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 57728185999399) (lf 16913031292) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328511995280900106) (lf 7379481348182792060968) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781927) (lf 16844783624) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 1107993268392067080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3309943) (lf 1062977062656868408) (lf 79791760605864921497911300)) (node (lf 64325255864371) (lf 9298023783451228373008) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995510293) (lf 117659287601196) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329300533) (lf 130852286480404) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1140957193) (lf 878307491057238046) (lf 1140957193) (lf 1140957193)) (node (lf 2056363) (lf 12080873524) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 109963242962996) (lf 6510321749) (lf 6510321749)) (node (lf 16712130805) (lf 138001863180344) (lf 16712130805) (lf 16712130805))) (node (node (lf 29140078370853) (lf 1144014369366499382) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 95668115193886) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 136352864600136) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 140754334580840) (lf 3383707) (lf 3383707))) (node (node (lf 15570641062) (lf 1134992877669023760) (lf 15570641062) (lf 15570641062)) (node (lf 100344827939109294114897932) (lf 100066832859176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108474212521) (lf 138005219033096) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227973) (lf 1152999579327774732) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 1153035863212032012) (lf 286725)) (node (lf 11611234443) (lf 6641539514444890226704) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 7822284270745919422504) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 137998104690700) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5033287691) (lf 3219847) (lf 7674737355146901635140) (lf 5033287691)) (node (lf 64325524299797) (lf 112159850332176) (lf 64325524299797) (lf 64325524299797)) (node (lf 12544308438262509879316) (lf 139649520484396) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028083) (lf 138005219033108) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114908697059469) (lf 963877533244899358) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389140541) (lf 1116992773615976502) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 9150503893848021368884) (lf 8389369933) (lf 8389369933)) (node (lf 17249018101) (lf 127553751547960) (lf 17249018101) (lf 17249018101))) (node (node (lf 88255274414891845003001860) (lf 963875879145463872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 7084360459103108497438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 116561923440716) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 1108015258624950299) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3359063) (lf 140753863868436) (lf 1597575)) (node (lf 1062952877763674252) (lf 8264898028930557345808) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730827) (lf 9371864816135868874792) (lf 16040730827) (lf 16040730827)) (node (lf 13429720636300764741676) (lf 1098963530625744908) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112710479093899) (lf 774708755769425936) (lf 9076861042636729712710) (lf 112710479093899)) (node (lf 65424633258007) (lf 9372062961325334003728) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967038151) (lf 9150404811357684154414) (lf 14967038151) (lf 14967038151)) (node (lf 9298262528114529304756) (lf 138005219033110) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256632915856606773254) (lf 1144006672785104936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592303) (lf 13691486284) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 9298023804341949300790) (lf 6376054815) (lf 6376054815)) (node (lf 141304224653533) (lf 1130531062973005892) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368103) (lf 963882476215304259) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 7822338308443889827870) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 139652204838996) (lf 15638241477) (lf 15638241477)) (node (lf 3277079) (lf 1098955282677071880) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 7674737337554715590692) (lf 4630814725)) (node (lf 1071952929991475342) (lf 7379481334988652527632) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978771065159822) (lf 7527082324569524437036) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438291503) (lf 936833944174329870) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7527046286980976582788) (lf 1134986279256612880) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 66524816023605) (lf 819747501627588648) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711950537) (lf 9298077843139431333934) (lf 16711950537) (lf 16711950537)) (node (lf 140204444672231) (lf 1071946881670430756) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10551816850382935736334) (lf 1144021519279570988) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 6346436652957855711262) (lf 17114325167) (lf 17114325167)) (node (lf 193520556802128) (lf 139650191573046) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445881521099197104318) (lf 1130533262130511942) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486285992611741450374) (lf 1135024762163740739) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 6641602578033813061672) (lf 14027399367) (lf 14027399367)) (node (lf 7986798663) (lf 85221680726024) (lf 7986798663) (lf 7986798663)) (node (lf 3260711) (lf 1044926379994693640) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 9076734924254977064998) (lf 4765048839)) (node (lf 3691421747) (lf 7527091316375616405520) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 9371810775139363586092) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 16844783636) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480967) (lf 1597596) (lf 10671480967) (lf 10671480967)) (node (lf 1548459) (lf 1116987276057837612) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 8264961099116549947444) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 1062940781927301158) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1843393) (lf 1144009971319988270) (lf 1843393) (lf 1843393)) (node (lf 46734412161093) (lf 7379472335485979164702) (lf 46734412161093) (lf 46734412161093)) (node (lf 876611) (lf 9371909865326282195008) (lf 876611) (lf 876611)) (node (lf 3219847) (lf 1107999867945271376) (lf 3219847) (lf 3219847))) (node (node (lf 31338833158153) (lf 1144052856904466556) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663115) (lf 9297942731852075089960) (lf 1663115) (lf 1663115)) (node (lf 57731139051561) (lf 114359611817992) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309881) (lf 140750776483848) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 936826793187803150) (lf 548871)) (node (lf 1417261) (lf 7526983229984559317008) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 7527172394363048755240) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 1130494775330652172) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3441021) (lf 8560226106682844512324) (lf 13624270987)) (node (lf 134702859460773) (lf 116557896908816) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443482325) (lf 7084360467899201519662) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028069) (lf 137999849668630) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675923) (lf 1116999920575774750) (lf 1543675923) (lf 1543675923)) (node (lf 12953559221) (lf 954868684588482624) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 9150539922645040398388) (lf 14832804045) (lf 14832804045)) (node (lf 1040507) (lf 130852286480440) (lf 1040507) (lf 1040507))) (node (node (lf 125905692598437) (lf 12885450816) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504451858498) (lf 9297969747952281223198) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315726437) (lf 117661435084876) (lf 7315726437) (lf 7315726437)) (node (lf 3162383) (lf 140753327317100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1044942872669356054) (lf 1597587)) (node (lf 3154468879) (lf 9371702673355143708688) (lf 3154468879) (lf 3154468879)) (node (lf 14027382927) (lf 9371909852132142661672) (lf 14027382927) (lf 14027382927)) (node (lf 130307900154029) (lf 140754333827084) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293082253) (lf 900799095143424016) (lf 1153051260938453072) (lf 95118293082253)) (node (lf 135801968418983) (lf 810734804814692382) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 7527136368864564609070) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511223) (lf 90170355810340) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256777044239291965446) (lf 810742495423397932) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341879) (lf 1117009266290393172) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 9150485880549023481910) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345000124) (lf 1130534361507938372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120682653817520134) (lf 1117004870861127756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 116558836432926) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 138552827412566) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 127550328307720) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 9002947946860493013028) (lf 13221798021)) (node (lf 4362461229) (lf 9297942718657935556624) (lf 4362461229) (lf 4362461229)) (node (lf 53331750395977) (lf 7084369473998944649260) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 1130533258372415502) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603766799) (lf 107213659275304) (lf 25840603766799) (lf 25840603766799)) (node (lf 11511308769138242404404) (lf 963862689703706664) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1117015867253227720) (lf 9298113871936450363438) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 136905775308983) (lf 140748495478820) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302685) (lf 864786790262095907) (lf 1302685) (lf 1302685)) (node (lf 17248559295) (lf 7084306415907579953182) (lf 17248559295) (lf 17248559295)) (node (lf 1843421) (lf 9298059838636526469184) (lf 1843421) (lf 1843421)) (node (lf 141304359002305) (lf 1130537660177088582) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2751782949) (lf 15033172035) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035269) (lf 7527046293573482151976) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 16844488712) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 114354578456584) (lf 3309867) (lf 3309867)))) (node (node (node (lf 108862792384647) (lf 3195253) (lf 891820483057057848) (lf 108862792384647)) (node (lf 16308936883) (lf 9297978747454954586128) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 112161729380396) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 138001997414420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 774706001822973982) (lf 1187857) (lf 1187857)) (node (lf 1564843) (lf 954858788983832622) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 7379562419573154644020) (lf 1728715) (lf 1728715)) (node (lf 66528440295481) (lf 1098969578946330662) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 352291) (lf 900827140072210486) (lf 352291) (lf 352291)) (node (lf 55530505150469) (lf 9297933719155262193694) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925349) (lf 9371954901322555981888) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 1130533264412213352) (lf 3326211) (lf 3326211))) (node (node (lf 7046897705) (lf 819740903752515600) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162629) (lf 7527082322370501181480) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 129752774836232) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375425) (lf 140751447654408) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1153035863346249742) (lf 1106053)) (node (lf 7315234853) (lf 9297870661063897497616) (lf 7315234853) (lf 7315234853)) (node (lf 130305886822541) (lf 9298059825442386935848) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 891797947766325260) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740152582149) (lf 3359103) (lf 1153049061109858372) (lf 24740152582149)) (node (lf 134152566751396) (lf 117657408552976) (lf 134152566751396) (lf 134152566751396)) (node (lf 1761367) (lf 98967723868206) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 108862053597206) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801122309) (lf 1144021518340046878) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058221) (lf 1135012669683630144) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 138550545711156) (lf 14832738461) (lf 14832738461)) (node (lf 2056427) (lf 135250333057080) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 918844288233209928) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 7379562407478526738462) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852630117) (lf 138552156323916) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 1108016360619688046) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1108015258624950294) (lf 1409359877)) (node (lf 61026049777679) (lf 7084324422609508073488) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 9372062974519473537064) (lf 13624729743) (lf 13624729743)) (node (lf 139104127393965) (lf 747682759824424974) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 954870333050617872) (lf 9076861061328427384936) (lf 112710479093893)) (node (lf 135252682399922) (lf 954849992890810398) (lf 135252682399922) (lf 135252682399922)) (node (lf 16711950551) (lf 9298023799943902789678) (lf 16711950551) (lf 16711950551)) (node (lf 69826975031351) (lf 1130512369127571492) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302683) (lf 954857684640227372) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 1135024764311535702) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 116560447045686) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902529118) (lf 1130538759554515012) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338443943) (lf 1008922871206674499) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 123155906297886) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 139653010145376) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 114354578178056) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 9076861023945032040484) (lf 1543577607)) (node (lf 4362461201) (lf 7527082309176361648144) (lf 4362461201) (lf 4362461201)) (node (lf 1513254010118275088) (lf 9150404810258172526636) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 140203773452463) (lf 1130537656418992142) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961448974183116652550) (lf 107214061928494) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 499763) (lf 1144006674798854184) (lf 499763) (lf 499763)) (node (lf 778315) (lf 136351119769646) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 882796796832153638) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1581215) (lf 954870335063883822) (lf 1581215) (lf 1581215)) (node (lf 581699) (lf 92369580261406) (lf 581699) (lf 581699)) (node (lf 2105569) (lf 9371864829330008408128) (lf 2105569) (lf 2105569)) (node (lf 1157564759124410592) (lf 140754334302278) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 2751782921) (lf 16643981379) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 9297933724652820332584) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 91269867290632) (lf 16040911047) (lf 16040911047)) (node (lf 3309873) (lf 891820483057057800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134926016521) (lf 3211639) (lf 1044943972181000248) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 7822284257551779889168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 9150539918246993887276) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867093) (lf 138004279394324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973577) (lf 819741998096760862) (lf 1140973577) (lf 1140973577)) (node (lf 1466523) (lf 1135002774078980142) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 105565196386356) (lf 1663131) (lf 1663131)) (node (lf 1693419988130267192) (lf 140748629696550) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1400995) (lf 12214362166) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 7084333437505344225310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 9298276011418640646208) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 1130537662458789992) (lf 3449251) (lf 3449251))) (node (node (lf 11342758052) (lf 1008892088102420496) (lf 11342758052) (lf 11342758052)) (node (lf 100344237589254090412032012) (lf 7527091329569755938856) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915977) (lf 134150821412872) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 1108015258624950280) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1044949469739221012) (lf 1597573)) (node (lf 130303739076749) (lf 6715371526736136437776) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 8265060171711282511912) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429613) (lf 1130531059214909452) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81000834017446539126980612) (lf 107212853870608) (lf 9076734941847163109446) (lf 81000834017446539126980612)) (node (lf 31339772796951) (lf 136349106503696) (lf 31339772796951) (lf 31339772796951)) (node (lf 12617996332616565440534) (lf 7379517380278345973806) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513108) (lf 138004279394326) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 30238650327059) (lf 963877533915988008) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091053) (lf 1117002669220626504) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 7896071254737473241142) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 1130512371275055172) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113757855906) (lf 1144024269602144328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036103) (lf 105563719991326) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 9372081008709192351820) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 140754334679156) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1153012775078117412) (lf 2483134469)) (node (lf 131404458746023) (lf 9150359758868735950864) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040845455) (lf 95669054717996) (lf 16040845455) (lf 16040845455)) (node (lf 1135037413930401964) (lf 882790748645785614) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7526974222789667537028) (lf 9664225296) (lf 9076897092324469669996) (lf 7526974222789667537028)) (node (lf 35737953558581) (lf 1134993977985957918) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843413) (lf 9298059828740921819182) (lf 1843413) (lf 1843413)) (node (lf 113039213249465437307715638) (lf 1130517866685792292) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 14832607389) (lf 13087637548) (lf 14832607389) (lf 14832607389)) (node (lf 12819292335) (lf 17046929534) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 9298167919530025418806) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358887647) (lf 1130517868967493702) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127005875364007) (lf 1008923970718318659) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532530700077023240) (lf 138549069316126) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274535) (lf 139654889193596) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 140748494503944) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 7674728331454972461094) (lf 2617368583)) (node (lf 4362412049) (lf 9297969740255699828752) (lf 4362412049) (lf 4362412049)) (node (lf 15101206733) (lf 7896071249239915102252) (lf 15101206733) (lf 15101206733)) (node (lf 1990771) (lf 16844505108) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 117660831678550) (lf 11745239183) (lf 11745239183)) (node (lf 1007679) (lf 918828892453175340) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 9372080992216517935150) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363702) (lf 936839992360697894) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1843357) (lf 1116999921649516590) (lf 1843357) (lf 1843357)) (node (lf 1630403) (lf 6420241643651337650206) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 9371900858127027437632) (lf 827459) (lf 827459)) (node (lf 1157563659344150720) (lf 1130533262801600592) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 57727112241161) (lf 17046683715) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679563) (lf 7822203205952626606120) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 107762541953032) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 140750642249736) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205152082650513412) (lf 3342711) (lf 140753058463800) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 9371810759746200797200) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 123156845821996) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 138004682096660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361882121) (lf 918841536971112478) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056347) (lf 864791194482769974) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 9150485879449511854132) (lf 6510321741) (lf 6510321741)) (node (lf 141303956300009) (lf 108862053597240) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 29140078338053) (lf 1144021519950659638) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289221) (lf 9150368773764572102686) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 138551887888456) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 1071986464089030764) (lf 3178761) (lf 3178761))) (node (node (lf 15570641060) (lf 1144000076923781136) (lf 15570641060) (lf 15570641060)) (node (lf 114912724082885) (lf 9150404808059149271080) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 17181138952) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260741) (lf 7674584201973245181964) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 9076861010750892507148) (lf 548869)) (node (lf 15772000427) (lf 6715326490739862650896) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 105564391079976) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020816129196200) (lf 85221546573836) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9597722763) (lf 3375485) (lf 8560181070686570725444) (lf 9597722763)) (node (lf 64324987297813) (lf 9150503874056812068880) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916741) (lf 9298276000423524368428) (lf 14295916741) (lf 14295916741)) (node (lf 136905641320629) (lf 17181925396) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14026940559) (lf 10603749406) (lf 14026940559) (lf 14026940559)) (node (lf 4094074925) (lf 1135007172125491254) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 9298077846437966217268) (lf 15101305037) (lf 15101305037)) (node (lf 16712114409) (lf 138004279394360) (lf 16712114409) (lf 16712114409))) (node (node (lf 88255274414894044026257412) (lf 1008911876090257472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 7527082316872943042590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 9150539935839179931724) (lf 1597603) (lf 1597603)) (node (lf 3326217) (lf 1108015261108060268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3424599) (lf 936838887815544854) (lf 1204363)) (node (lf 8707709974640019669132) (lf 92368640737296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415695) (lf 116559507521576) (lf 14027415695) (lf 14027415695)) (node (lf 13429788191944845393964) (lf 1130537656284774412) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 112711552835723) (lf 878300893047848976) (lf 9076843033735778336848) (lf 112711552835723)) (node (lf 65424633159703) (lf 9372080975723843518480) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577716439) (lf 9297978763947629002798) (lf 16577716439) (lf 16577716439)) (node (lf 9298276040562678857908) (lf 17181925398) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10256777031044682629126) (lf 1144021519011135528) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592287) (lf 1117004868243882060) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 9371810780636921724982) (lf 8523603999) (lf 8523603999)) (node (lf 139104664527069) (lf 1062957274601717828) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88858040197222780681601030) (lf 1008918473160097859) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 112160789856286) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 9372081013107238862932) (lf 15638241445) (lf 15638241445)) (node (lf 3293463) (lf 140746883694600) (lf 3293463) (lf 3293463)))) (node (node (node (lf 78582687194285503361908741) (lf 3309923) (lf 8560226089090658467876) (lf 78582687194285503361908741)) (node (lf 1071961176664260750) (lf 7527055287578597376016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978771065127054) (lf 98967589650476) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13503584176538450182190) (lf 1044920335231418382) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 1171471) (lf 1171471)) (node (lf 66524279119913) (lf 900812294920405032) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843401) (lf 9371864819434403758126) (lf 1843401) (lf 1843401)) (node (lf 140204444672215) (lf 1098968479434702884) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551960982613777399830) (lf 878300895061114926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 6420223629252828135454) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 9298276005921082507318) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 1071965573368102982) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322021408760414342) (lf 1135024766928781398) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035271) (lf 6715389554328785485864) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 137998238859272) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 140748628738056) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3309935) (lf 1153035864956862502) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 7822239221555506102288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008921229187940496) (lf 7527172396562072010796) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880275) (lf 107762541953044) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 136352529350776) (lf 11745222791) (lf 11745222791)) (node (lf 1548443) (lf 1135001674567352364) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 100067638165556) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 1130533259983028262) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880251736208) (lf 878307492533633076) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 46734143692805) (lf 7527046288075924013086) (lf 46734143692805) (lf 46734143692805)) (node (lf 942147) (lf 123158187999296) (lf 942147) (lf 942147)) (node (lf 3227907) (lf 1130538760359821392) (lf 3227907) (lf 3227907))) (node (node (lf 57728185999397) (lf 711654512695427088) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 9371729708147047514152) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 138002668584968) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359035) (lf 1044949469739221000) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3457353) (lf 140747018272782) (lf 286739)) (node (lf 7315234859) (lf 7822131135164449013776) (lf 7315234859) (lf 7315234859)) (node (lf 130306155323533) (lf 7822320299542938452008) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960523) (lf 85221546852364) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 9076734940747651481668) (lf 7453250302387237781643)) (node (lf 103366241173668) (lf 9150539902853831098384) (lf 103366241173668) (lf 103366241173668)) (node (lf 16443416773) (lf 7379508373079091216430) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028053) (lf 16844783638) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422740499) (lf 1134993975838007326) (lf 3422740499) (lf 3422740499)) (node (lf 12953559213) (lf 963875883843240000) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 117659824472116) (lf 16980353237) (lf 16980353237)) (node (lf 2072827) (lf 138004682096696) (lf 2072827) (lf 2072827))) (node (node (lf 99517145063557) (lf 13087801408) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 7527091324072197799966) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852597349) (lf 9150548943038434689100) (lf 7852597349) (lf 7852597349)) (node (lf 3211535) (lf 140754334613612) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 1044949469739221014) (lf 7158066364012550996100)) (node (lf 3154436111) (lf 6420241635954756255760) (lf 3154436111) (lf 3154436111)) (node (lf 16040845521) (lf 123156577386536) (lf 16040845521) (lf 16040845521)) (node (lf 139104127590605) (lf 85221680775182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479126669) (lf 900827137522073616) (lf 9076897076931306881104) (lf 112710479126669)) (node (lf 135802505322663) (lf 819742004069449758) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430150857) (lf 7822284274044454305838) (lf 14430150857) (lf 14430150857)) (node (lf 66528440148023) (lf 137999715598372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 918828887084204067) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1135023664799907924) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 7822338321638029361206) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513899808129212) (lf 1098986071620747332) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120685952352403462) (lf 1135019264605519939) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 9150539910550412492830) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 139652339056726) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 91262015422472) (lf 3440927) (lf 3440927)))) (node (node (node (lf 107763146522757) (lf 3228009) (lf 9076734923155465437220) (lf 107763146522757)) (node (lf 3154485265) (lf 9371729694952907980816) (lf 3154485265) (lf 3154485265)) (node (lf 44535388905489) (lf 7527091331768779194412) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485231) (lf 1071941932995690510) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25840603750411) (lf 94568940011564) (lf 25840603750411) (lf 25840603750411)) (node (lf 11511308765289750364200) (lf 11275567144) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778333) (lf 9371900848231422787630) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 140754334023716) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671595665) (lf 900815587817930787) (lf 10671595665) (lf 10671595665)) (node (lf 17248559293) (lf 7379454321087469649950) (lf 17248559293) (lf 17248559293)) (node (lf 17248821469) (lf 7822338327135587500096) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969569) (lf 1107994370387132486) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 22542605918217) (lf 15033983072) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012101) (lf 7822194198753371848744) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 10402054152) (lf 15638257863) (lf 15638257863)) (node (lf 3178801) (lf 127550328602632) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133315338247) (lf 3277173) (lf 936856480001851448) (lf 40133315338247)) (node (lf 12282388627) (lf 9371765723749927010320) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 9150503889449974857772) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 114359611818004) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564827) (lf 963865988238589998) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 7527136372163099492404) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 1130537658029604902) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 417827) (lf 963877534855512118) (lf 417827) (lf 417827)) (node (lf 97926681115943860034904130) (lf 9371720695450234617886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 136352327729216) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1071984265065775208) (lf 3350935) (lf 3350935))) (node (node (lf 7046766601) (lf 864776900026302480) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 7822230227550390878248) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 138004547862536) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408193) (lf 1099005860212703240) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 9076861011850404134926) (lf 1138821)) (node (lf 7315234829) (lf 9371657637358869921808) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132676) (lf 9371846801737359360040) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1130512367516958732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42332338626565) (lf 3383707) (lf 9076861041537218084932) (lf 42332338626565)) (node (lf 1098981675319574692) (lf 123154966773776) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003799) (lf 9150395804158429397038) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 138001997414422) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243022085866012676) (lf 783718705078321192) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12685058205) (lf 1144019868938387520) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 139650057355316) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 138005219033144) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 963880284506996808) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 7527136360068471586846) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 139651667968076) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 1130538762373087342) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 747687701855387684) (lf 2483101701)) (node (lf 96218744414351) (lf 7527046280379342618640) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 9372080988917983051816) (lf 16040681615) (lf 16040681615)) (node (lf 1135037413930598604) (lf 1130494775464869902) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552835717) (lf 963849490866397200) (lf 1153055660595642472) (lf 112711552835717)) (node (lf 135252212596902) (lf 963857192145567774) (lf 135252212596902) (lf 135252212596902)) (node (lf 1843415) (lf 7527172397661583638574) (lf 1843415) (lf 1843415)) (node (lf 113039213253971786519593014) (lf 936838887815544859) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1269907) (lf 963864884029186092) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 15033663584) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 117659958689846) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902398014) (lf 140750642962500) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100616656707719) (lf 14227767363) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 9298167906335885885470) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 9372081019704308629600) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 127550328324104) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 936839987327336486) (lf 2617319431)) (node (lf 4362444841) (lf 7822230214356251344912) (lf 4362444841) (lf 4362444841)) (node (lf 1513262256791060496) (lf 9297978762848117375020) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16040911023) (lf 1107970730014720014) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387275) (lf 109964250284104) (lf 96216999387275) (lf 96216999387275)) (node (lf 499739) (lf 819749700650844204) (lf 499739) (lf 499739)) (node (lf 680011) (lf 138550143057966) (lf 680011) (lf 680011)) (node (lf 140204310192311) (lf 1130511269750145062) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1843359) (lf 11678277678) (lf 1843359) (lf 1843359)) (node (lf 614467) (lf 9150341752166807830558) (lf 614467) (lf 614467)) (node (lf 17248821457) (lf 116561118134336) (lf 17248821457) (lf 17248821457)) (node (lf 9482770506747171569856) (lf 1044949473161969744) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 7046766631) (lf 16644595832) (lf 7046766631) (lf 7046766631)) (node (lf 7181279307) (lf 6641611585233067819048) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 137999849668616) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 936856480001851400) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 1044949469739221048) (lf 9740061023700435124228)) (node (lf 1482805) (lf 105562780467216) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 9298113870836938735660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867061) (lf 129752774836244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361898505) (lf 878301993499017246) (lf 44531361898505) (lf 44531361898505)) (node (lf 2056371) (lf 1144009973333737518) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 9150449850652492824628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300021) (lf 140754334040102) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 7379481342685233922078) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 112163608428616) (lf 1990887) (lf 1990887)) (node (lf 3457285) (lf 1108013062084804712) (lf 3457285) (lf 3457285))) (node (node (lf 127554691580068) (lf 10470162448) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827885064449117683724) (lf 7822239234749645635624) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835915945) (lf 138005084798984) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 140753863868424) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 140751447654420) (lf 1138823)) (node (lf 846771849111306380) (lf 7379454313390888255504) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 112161460944936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 1062934733606715404) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 711647908310794256) (lf 1153035867104346182) (lf 95117487743115)) (node (lf 31339772698647) (lf 138548129792016) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 7527091332868290822190) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513076) (lf 129752774836246) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47830836371475) (lf 11275624488) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091037) (lf 1135017067730141256) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 8265006136212335362102) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050138345532) (lf 936856485035114564) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412490009117514285188) (lf 954875276826345507) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 9150449838557864919070) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 123159530176596) (lf 6778560549) (lf 6778560549)) (node (lf 3162391) (lf 140754334695542) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 936838887815708708) (lf 4630618117)) (node (lf 131403384938639) (lf 9297933711458680799248) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065159878) (lf 9297942734051098345516) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298226494919463764140) (lf 1130511268139532302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 13087408144) (lf 1153055660864077932) (lf 7527046280383705464964)) (node (lf 66524279136309) (lf 1144001177240715294) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711852233) (lf 7822338317239982850094) (lf 16711852233) (lf 16711852233)) (node (lf 140204444672243) (lf 1044925283906158628) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 990895282651873420) (lf 1116987273641484332) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 1135043456009207928) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818524) (lf 9371954895824997842998) (lf 193520556818524) (lf 193520556818524)) (node (lf 9445881521099734106334) (lf 1044943975603830854) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875298439) (lf 14362001475) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 139648580960286) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 85221547401228) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 91263223513096) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3162479) (lf 7674737338654227218470) (lf 4764852231)) (node (lf 11215908652483279650832) (lf 9371756716550672252944) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14027432081) (lf 105564659515436) (lf 14027432081) (lf 14027432081)) (node (lf 7986913395) (lf 90170355646484) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480971) (lf 1277987) (lf 10671480971) (lf 10671480971)) (node (lf 94905178124558540946620442) (lf 954857689472204844) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 7084369478396991160372) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968232630) (lf 1130517866820010022) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12953297041) (lf 1135002771930857507) (lf 12953297041) (lf 12953297041)) (node (lf 1663171) (lf 6641602572536254922782) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 117660629778496) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 1071971070926241872) (lf 3162371) (lf 3162371))) (node (node (lf 3825541157) (lf 17047249022) (lf 3825541157) (lf 3825541157)) (node (lf 15772262603) (lf 7895990182247599030312) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 138001863180296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178809) (lf 936857579513495560) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205152083120300038) (lf 3424633) (lf 1108015258624950328) (lf 9740205152083120300038)) (node (lf 31339638464533) (lf 7896107262643771342864) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9371954890327439704108) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389300) (lf 134150821412884) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5435957261) (lf 954849988058832926) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150015983770) (lf 918834390011314230) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 7822338320538517733428) (lf 8389402717) (lf 8389402717)) (node (lf 17249018103) (lf 138001997414456) (lf 17249018103) (lf 17249018103))) (node (node (lf 55528894275589) (lf 918839882200670272) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 9297942726354516951070) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 139651399532616) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 1130534364192292972) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 6198817656675055681552) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 9297978760649094119464) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425608) (lf 17181925384) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293509) (lf 140746884055052) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p37279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fe8ff87c8a3d70a7c377828322e647aa910c015004a16bc2478386a43f481c03e521d9106486e3be807ca43320c43e352178ba61cec8e092158afa196a909c5ef242346b4907d17f1095483611881aaa41718e4904c57d0d39481e3c387eb101a46b2439c28302351f7e39d90508d730d541c7447d8dba193c2c442cda04e413c15184951f7201540b9835d1d7a3ae429687df0062012c80c8ffd021a128425d84b3096e04ac3d287a90f4e21943f588310f0621f43f282cd0b5e0e041ee84f70a2619048f7828f05c20ad488581cb01f601da166d0191d76413414a865f0dd60a0c6868d130d761ae4166847d0b7e147c19491608fbf14b4813904f054612547dc835d1d7a3ae425084bb096612dc1c1838707ba16bc2d284f7209a411c289865f0dd616e40f886bb10e6220c3ef82d106921d7482852058cc216bc2c451fba3f247ec09550d386b6434a901c03900f9480615391eaa3ff1fac42a85eaa3fb00dc0198ffca3f7479440451f98b8a12641c951f7a3ba01648fac85323e701f415cc8310f090ade15b82eb057147c62d187070c0945d60b49174a3df1a741368640a3d705ac8f551ed8f861e4643b8790a3d716f403081aca3d305ac086829f035a479e09587c523cb21943d24299831e0a5614c82e30529442e035910aa2330d1488c51e3879a16942ff4c49860a0c041818c488f371b243cd46a782e201240cd46a187ba1102320c6a70ade1a8231ec6410ada18f28f0c6770cf2356a8efc447087e023407551dd8b7617ba8edc5b30345476604380baa3af198434f433f867e0d0c0e451d5867a0ac28e9c585005d47462b5856d0cb5473e3f58854a39b220c40191ac843316ec2de905e830705a401e82190305472e33091c0a393021c07551c7810e02fa371c6610d451b7e36f85770dc547160b985db0391470e19b911c8fbb22043ee51c18ba61cec36e51bf810e02f28dec139026602f28ddc46f0cd946e6442886c840b05d4102802ea36f1cec32d51b5a35a464c03f519580b246528d9c2a1035946c60118588a35f17248d6c355072121be1aa806507251a0e2ce81870d061ee4432886ea35709a417f51a985ce0be410f51a782e6175c2c451a5835a468e3fa877ca343468452e867514ad468633b86791521467e03d87b58f6a4676442877e909f213c3e9c8770fa5466e2f681ab23331fd4425519791061f3a8cac355072201ec8c9c8032323220c3be518f876e0eac6f1518d840609028c5cf1304fe3a02411c481111a220441151898cb203ac22051878b121c4c33384f6a30b0f3c2ff48898b9618023b9c8890ee6460e41a853e90ff223437987758eea21fa8c0c35306e50e361aa838ca2ff220c401517d89c613d420c517b82d2060a38dc70b0e351c663858718a2ef1c4c8bb517986a616441d88372a2ef198c27b517584fe164c0208184a2e70b3c3df88830fbd022e101808b01d545c634d872c818b14c40a540c18a6e0d1c3a240178182005c062516f8e2214bc36b8742a2db1a5c344858889a70c2c30f871e87f720ec41e87f287ef0fdc26983faa2d71c3c287868f0e6145a619d8744a2cf127c881d1030f5d1cbe289872ea2cb0f8c38a85330c9a1d1417686168ecb1c3c396872f0cc216a42c4476380261d943b151638e221afc3a184e50cd945862a0873922bf2254419515d868a1d1a8adc5a5070145662d381f30c05455e2db85f0a2ab164c0c1479b86821d023b5c76b0f35454e25483a08913122424884f6a2a314e40b3514f811608dc075514d84e20bfa8a5c35d078e173c1d0514984d20aca8a3d12f0fc12c9e593809915c91d1e38887468fc721943f1514186b645028a2c35b02e20134017514388da13da8a0c38908b60e1a89fc5ab08220e0289ec50d09ed44ee4428796a273220c42f5137861a059a438c76b10e139467288e4f09ed44d6897884ca26716cc0268384a26320c43ff512f910a1ed23dec6610dc11dbe3b787bc811f04e4047512d8baa1774121512b8a0e0f7422e8418a24f062c0175121885a449a3d5d1210f5544a632182468ef71eac3bd88330a81449e2158246a24b1c440e485d70bb61d1a891c1730391448644b8832a23f03a488ec203048d446e8828540a2331c4429986590e89445e0b985dd039144563fd878b90ee1e2a3ccc7990235444e432879890b721dc42d51118cc21a72887c70f0e5d443644287f8a21717740e35109801a00042cb862506e6216c43b87faa20f20cc412c897104944168688834905320f441451038eea209a87dd0fb1746056c55f50fb82aa43ea880c7ff10621eea87fc513083d43f618790e6a1f7053458b47418e221d0287cc7f9110a213287bc329066232aa87ac67706121c72879c203048543c62e685fea1df080c319818d044118262b586dc8c0f181c2b58608a1db0aec875c2f3049543a60ba817705fd439e1018224a1cb2a0412d8c68a1c71c3c18e86350e61438686a834aa1bf062418a821e8fb3222c3ec50dd86be0d8427b50db88d2121286cc26921af080c18a82fea1ab43443f750d38b5e0e1a420c7b30feb220c3df47798ef21fd23b0c761108215a2868c88b1111433e3f690cd912e1eaa865c89b0f6320f43d84895912e2252864c3150441151644a88970fd9150e0988521064e051a267c545099e150a863c61705f213da862c3e3087d) (ReplayFast.packedGroup 6 0x9a418c828e871f409c7dc903f208a0e3c924903f00a248c49159255a0720764925c07d234648ea924c051204e492c81c85d106aa48c48f88079209a1dfc3c388850fd61fe440691f9209e1c04302858b0b4a410c9248374a49707642e4922ea457019c915438f8396409c7dc903f00a248c403e878510621f1c91d903900ce402c07a838ea4770a7c91e438f80a2409c1aa81cb1f7248c403e87870fd620348fc904f0e021e1441887c70efe22143cb903f2032043491d811b08f20e3c0e58051092a13340ab81631416048c531923d036e40e291dc7010b9a0a0c91d41c983923ee2921c173221549068f680d4a47f129c32f86bb24aa1f2291dd04d0b4617fa919c35b070d465e8d68ebd81aa1e444034eb98ff22214032923a8abf465c3df42d191061e7a0e4d04705a2490481f81eb246207242af85591d7240e402b807d0f0a20c43e391c103593ae691f9243039205cc9158ebd1d72021c21c84352466497a91fc1c9248648c42e7835d0b160f2432383a10c0a413c813849503960154151807d0efa220c3cf923e846f0d6c0258236a487490c82281c900b21564918921ea0a30f7422244a782d6129a0e4d0510e120722920c0fb1ff948de3068624a46b043409541c9a486072402a9026839348c403e81c924824112919c35d0b4a012c1e18385070e104c017847109ed48ae07a900aa44f15e42bd802ea44b0d5415391f9247a486690c880a839307248278059227e200c441877d246246d602c807ca27f17148d641c9839244fa3f2c35d0b42012c1e18237882a0e120e4d231236a40fc07a900b046e016403e817300b20d542e687870fd620343f281c9047e412c2e083908fcb1e1441887e50efe22143fc83550536492c919447d8b4a11f211bc237227d487629684f6a3830a7c8134237846e46d681c8057244e217a8c8d1af243a200a8a9c47f209908de11b913fa08a191e1ae85cd0792454a11bc1732092173402c8237038a191c42fd23100f9191e11587870fd621a407a900b047e412c306834f8b82192211dc5c1235908de07680f501f6402c7fe9231209217348da866920a201640b98ebd1d72155489f81c9045608dc11f823b05fe412c1a7860d0b821d6c399864700fa464442f51b5a0a201640b9913f039248ac36e91c10456202c399904b106218342e088670c8d44fe02c829b0362409c8e4814100fa1df4441879f246a0492168d04705a2490c89f51a58ba2180289fc55f0ab24894827913f207240fc02b82a1234946ce3df88830efa01fa89fc5d1236641248da9237227e411292fd05120861c0c2cd904ca27f0d7475e8eb907921c1c1d0904d0a5a1284258859b2086456c89f840109ed489691291b4a4bb01648d6525b8d7e16228d9d1b50b2a46ca8dac58b24b646d2157c66505fd0ab615682af05fd496e2e783c90bfd49662ac9194a36b411402c8559236948de2ac923685a3490c16852578786180a92ac7eb10f9494e44288430ad149462e2835523f2126440586bd106221ea438c5a1039618020e3c173038d1ffe43887fea49f1dfc03c524d8e124142921c1eb207d48ee40291aea4730164913807885a3411c92182d0a3674134381905090db05ac02b84a78b8e46ca040c6110c7501fe03f8001010111f61e185fe86e70d4c01c837485a30b4481c903f208a172402c922f204d0b4682382d1208a48c4380923885a340fc82385d102e60b4491d904500b20d542d0923100f61dfc3c38785110a1fac41887f910da20343ea924d053607248c2904306ea0dcc23c83e7247208ac14d8ebd1d7211f482684a72456414233fc20d0c75129e2be865d0c7618dc106871704be0af433f447d8cc211f4370869d06c20d7c253872709ed49368228059246201ec3c288310fca1dfc44287f924760d54919923888fb198492386e10dba11f425383450e8948ce91885a1059e09dc919904d05064062919c661246548ee822903f00b248c403d87870fd6203491d8059246201ec3bf88850ff2492e2e892310dce0d542d0918520860dd41b9847907ce492c82786eb209a41443909209a41218da925c5d124620d542d086e7230a410c1ba847920a2491c826924988fe4062923c6610e421a72168d04724860b42922c20b05fd46768ce87f8a487409c02a807f24831df4441879f0b9e0d741e483a10952413c8139241054640fa920c5cf06ba0f241d0902700aa125491fc12b246b043480c42d1a09241148238059246201ec3c288310f8e48d414d923d2072174416886e70f0e1fac4068355204e47e482792370b82412c828873b248206c4300856f247d49061aa865b0afa48fe1c784950db548ce3518479091e48ca91ec16b0b9206b291ac2d10dce0164918807b0f0e1fac434880d06aa409c8fc904f246a48ee8d790388fbf1f7c82542d1a4620b4491cd04f0b8a4652919c37520850b46919903900b248c403d878510621f943c387eb10d220343809235053640fc1688349246e170482590510aaa1cec3ad5237a462465291ac5d102e60d540e4822b20a248d42e0904b0e761b7c24a838ea46b0d541c984950dbe1ccc39d904b0c1a191a919c0592462489c03d5231806a4062917c16b053e46968d2807ea45b08bc0d5522b86aa1b848e08495209617041c9522980b201fc913c7870fd620348d752258dfa4142911d2110bd1)) (q (ReplayFast.packedGroup 6 0xf6a3f4c8771039099e44282668ee322143b84789910a1e223afc8830ebd15a642485688faf211c2b447cd908a15a226cc82b09b11f2e41684d887b720441ed477790260f6a16fc7e905bd099e3eb826684031f3410047718f960802023c777008d1d9e3b8804680271d9c009475f8ebe004a3b4c76900251db63b68012a3771c842d4920a8477017c11d51af80ca48f219fc173067d466e0b891daa2eb1c4c8dd41838b32060a8b7c065235d031609a80c48e5f1c3c39741e783ce45d28b4c71122d1456e1ad915aa2b317448ac514f80ce453a088c137022119b6389866c8e7f1c4439f47438e221d0a3a2c7110e8907160b981c4838705cc0e1413f826604fa0d1c171034506860b881a0833b05c40ce419f82e2067a0e0c17303810e0e1ad838287130d6c1c446178e2a185a396c70f0e591cae387872a8e531c3c39443a186ba0e8213ac17704e911de1b08476833705c40cd414b826a052a398c70f0e610e161ad838487030d6c1c048438a66210a8b0c34122dd030638880c0a22f01ac88b513386b644ca871c51321c5442e2048384a1b30bcc17682b2a04f156c32442298eb61a3c3ac41ad8b7a05ac81381ac8447088c1728228a09f137c222504d81060352821c1d7208508de2d58236a0970cf486c47c98fd61f22823c1ed0bd941161ee841c905f174c417504382d608c48cd503fa33217b281cc1db0dda129c813d1990bdd406690885eca01713b42564fb98a6a3aee1ee843e9d6f120441a882191162082440c47f06eb0d4c1ba485582d606b2417c73b0db51fe6077807a8f3f16a4923478d8b7646b23c2c00300f511ee01a807c8723038401742cd82d648320e4c2cd09760b341c890471f7240642658035207e1b9c1ae81c903de409c02a847b076a410c3c683a10bb2177482782b705462fea23dc35d039207bc03e87870f0a1fac41888550f8e455c23d904b0baa0e8223dc1c900d601a481c924d20150b367dc81c908f60ed482183a30722411c0f7903f0f3e12a482790270dda0a8c5fe82cd056d1e7e7dc81c908f60ed482183a30722411c0f79019207e0d740e490270f1a0e842ec85dd209e0adc37682a317f91e360e4806b244240e48f5904c88f73ee48238391203240fc0e481ef247e409c01a81c903de015403e87870fd6215423d904f0dda4584609447b806a07240f7805500fa1df4441879f0f1a1e1c3f588550efe22143fc810d07163aec75b86a90bb241148f49039201605cc8858c1100d6071407a829b078208ac0958125208614941a9859106ea0354234847b010a209e24d84d9104e22044175161839207bc8b05045839216f40f787870f0a1fac41888550f8e47a4822524d8b7a48b291fc4b90952304c376904ea3d301a41ae81c907420f0421d90432096473e2c885b70bd94116916900a87230e4482248038b7648421c8cfb900b207241d785bb06aa200c1c851c1a1f247728b0c1c90782410c2c883a30b7217b2824c787239e17b2823c1c90bc207f242fd1cf0f0d210e32c915c900707241d781ef1006220c3be885e8fcf01dc10b878504c220c43ea47bf8f7e220c3efc77d00ed10e621c84f68c9703d403b438f8c9215a4430888510850e1e03091e88393411c926838f207240fc7dc8057070e411c0e4806924c6168c826864b209e216480c464ba08e1684824856f207e409c1c79039053e402c0ec8057070e173c25486db0e661f7c0b585c3046a18340d687e70c9507261c79039207e3ee482383870b9e0d740e483a3074212548e09161209a48c4323904ea463076402b85c70dd648fa8b0c38703920e8c82385cf071e168c0fa86048f2f147c8b0438fa4c23ee4823838700d6409c02a903f0c8e413c15185cf03920e8c1ae83a1246212540f592630b1616942d185a12086413482483530cbe1bac007904b0876402c07a80770efe22143cb838f2031003e2df800ea4c7411c1c381c90746173c2ff485985061bac8b944e7910a2162223c3dd09ed0e1e93083868887110c2738446a4c34934823525f8b3611fc340517383b20a848b984a6a3cf03548a9c8830f19218e43b88629ffb085c2cb83f3246d21f62af826090eb0a9c24c91e724790e1e1c3904490e719243f3c7c90fd621a23d2c21707e602721c7c5a3209a1694821915300860e3a1c3c7a5070e3ee23d4c53321b90e1e81c903f00ca07241d19047075207d482185a50c0a17348278387204d1e967dc90470ba2497c0e4479d912e1f9c16f400f8c1a1aec43a887d110a1fac42187a90ad2003c0954387854612642e281c90746411c1d4923103d6410c1ad85a50f3a0e1c02590191ffa043407d812b00ee1e9443287828f3b0a8c2478873209a1e7432f86eb0fd621f435d525f8752410c8c2c5a5230921ce23c848f203241341c7c10d10e507260e4838f00d601a48058fb900a240e481f81d9204e0a7c92f447d8b9e11f292fc16b01ea08bc03f91a3034d0e3e0e4838f208d48b60b581d52459495633086daa2a716942d19153208549262d08080a45715648d651fb8f0e1fac40686b88f3303348ca438f9f724114813838f207e014491883cf099612e4260904324aa48c481f835500a2174480c810d0f32413c24c82a323f51e6680c903f249248ac3fe904d10ca0a0c23f8798a4934064915904d0b3611fc1ba522b8b461984351869d0dc2) (q (ReplayFast.packedGroup 6 0x4062959c421216a3fd402c90bb0b6e4bea210cff50842040485580fb200e124484b803925da10b485292b32176170402c92fba596487a97cd1cd0f6512462d283cd25a5108697692cb21763fd47c58f870842429402c849125660ea480390970066408497d877f0efa44bc3fa82cd20d6019c97c90550426060413f907ea5f73fd4803803300ed124685d8421214a4b2c248929f20d5124624890972176108485285c11fea4bb49658f8b1f0e019c97c9055006e465297cc04d25594b4e0258864892342ec21090a50b823fd4965843580724652210cff50842015481a4421a1764bb421690ab00d2173c9658ff51f163e1c810803500ee1df43c087f505a21f4c166906b086a0e8c21083b3092a425c25085a5206a10e4086812b09160a6c919912300960134115900720aa084c1304435a1764b2c7fa9021006a01dc3be87f5059a41ac3c087e90efe44bc976842d215601a47c58f87086a425c96990070922415402492ac8923167c961907e886b1e043f4877f225e10b485580691f163e1c2d283c3218e10d422a83e722b644cc967921d20aa012c2489007217a167496252ad83e64ab221cc43508710b362e182cca5db405c976907ea5ef01ec97ac45525e71fa43c052ed9fea4bb4978c03520414bb697690071fea03d485d805325964bac3bf877d225e1fd48bf92f120d6174497990a507924564860905525de4b9485e52f3a56608ea978c5c310894b9614092e4a5df168c38185fea5db3fd407a90bb0466014c96580330106479c975c0771fe94ba61f392e78b3e460296bc5c3006603bc96b52e58b3a0612971c5c125c30ea48d6523b8b3e48ea96fc5c125bb00cc07e919487bf0f7c30b514784d20ad23dcd147059d046e3dc811aa5673fd495983a90096425a96dc70321814b662d29096a5af08d496ac07b234606aa969cff501f60fbc22a52d1885a405a8f3d1e70ef9220644090bca59f0f0c1c252cd8bba07128c9d19323594ace7fa83a3075a0ea495952c980a64b22965d07f03d63fd2964c23b2327464c03c52c7875617b2939d27320d54b1601e821322f54b0e021827f03094b06030829f10a94afe2d881a0a57b09a419e82b4909f098442785f0a5770c5487352b98b4e067a95bd12f109a17b290ec46d24394ad6400876f030949d693a85eca56742ac84b85a510c94ac62e585fea55f167c8bd910106e94ab62e885a72557071c0e281a12096067a954c5b303414a9e1768224a54b16cc0cf47b9a2261ee2912c5bd24494a8e1d183c12416425a950c5bd03ba06aa210c3a3076e431c85a441b8836137c210529f8b9201941189154a38316448e091f6a24b08fc892522da45a47da94ec10d02494a6e3428588a5330f9c31b4819807e0fbc40c481b8a7e1f2c41a481988aa206c40c910d22fe48aa2adc55b25113af602f823b04663af294bc269051d4a562ed81c48d771aec4088850a2eb09c48ba529384161622948c4e509da1112947c33f250d4a36088802ea51713ac27a8440a51308cc32452138b76164490952878a6a052a942d1f707de17ca416c1d3105944562cb8083007e085c04e911523014a0e2e585a10c014a061f691788be717cc22a527f8e0646ea93ec3dd082d49ee1a082fea4f314243945225a44a483293bc6610dee20ba93ac84b24e745fc8b752718a0e105a937c611107949b62c786ef0bdd47de01f91f6a4d7166c1ba5269a1f20dba885c8970f86156c8855267845e06aa928d25101a945c61179170a4cb212c2f55241a482069a907d1ad241e17c253fca63024629fa931c5cd0df2495281dca6902462a5281bd03b2082075c81b52618ab24602928c791002517ce3f487fa8be317cc2ac85f0a49b1fa422a52478b96180a91fc53702950f861f0808ea47b3acc75a84f6a1db0cf4876523b87de4602915d22b230148c62d08602a45f1c1c249522da1f2482a912d199241548669058591008621348868374a41b017411785bd0355482e2c885eca40b17541d051afa43246ba8fcc7090bfd47de1f79178a3db017c8b95155a2aa45ba8f5c58f0dde17ca8f4c5f90e021c1c3368588a3b713942768440a2e745bc2e4822f22a945c606a91ed0355455640687c9035540ee0f681d3207544962eb81c4a08f136c823510b90c6192287ac5dd0741431e2e783a0819f033c3b1504789be1102821c3af23ed40e60ec922e8d0705a434148978b7a410a445c58d208d22162de90389107015c8b9487580ca21d243cc06324a121de0b9912490d71c54863486586b6442a42cc053249921261509230908f015c42c484580ae48b241ec35b240920ee032922490630d548fc482d80ca48ea415c16922a9134e38584d2903b1c3c8b84145826205120a4c1310291061e0b48186830305a40c0418582d206121b7c35306dd0dc61a9837086ef0d4c1bb41478262051a0d7c16b035d069e0b581a687270d541c941ab82d606aa0d4c16b03511cde38687368e6b1c3439a48178e1643d238ec70b0e390e561aa83948e3f1c2c38f47398e1a1ce23cfc6f70f3d1fae41e883a8edb1fac3b647938fd61e4a3c3c7eb0f0d1dde41887768ed320c43b4480b9062202a3d3c8310f4d011e4358046902b21ac40b480f90d6203a3e5c88b0f950b7e44582de8ecf222c3b348139116205226cc89709b11f6e44b87da9023219443c43db90ee) (ReplayFast.packedGroup 6 0xbcc110529d8a0619d438e48998de61dd444c5257866e091a85ac6b50e6d42ae19690a58d5a1cda414c829113541fe2d8819c911f223c40a83f8a0d715f431b50298d520ad27e0c1b104813ece2d3819c9f5f40a47d9806500c63eba7d9d0291f8201847d9502980aa015c02c9028a0ab167c962502183be4b127fac5a524ad1ee697282810f7122062d192d28c97014c32543fda5861ed403f423d9fea4bc444083fd047a10ec8528ff5086242ac1d6929d25964c5a440c3fd047a10ec8528ff5086242ac1d6929d216a4084965877f0efa44bc8bf916f235a41ac2ac81f320aa41fc01b888103094c5e080807aa61f040403f52fb8b9206aa975d2c501f6467a96dc55903554a761fe823d253a3fd285ac23d07fa3fd485a929d80b24a7285ac23d07fa4a747fa92f11fea42d41d785bb240e4b2c03e8ff4a24b00dc07d919f2619408611e83fd0876408285dc5bd0b2617b2810d0bb1fea408482a803707fa08f485e906b00ae4b2c90d912521494b4e2e587030c014b462958742a24b449485dc23d07fa3fd421d90a5075e42d41fe85cb2175408611e83fd1fea40841d1843b214a0ebc85a85cb0b4e180a810c3fd047a408494ec43b214949ce42985eca0433fd4810803507fa08f485e906b00ae4b2c8c8526b88fe49aa892c3fd047a42f493950c18b660f2c96950bd80ce449284bc57d0d4540d614f82caa02f020c0d3900781a23e2e08e87629f131df43fa88589f0b1e1c03f456d8092067a11ed0171fea014c11e906b204200d483f81d90ada42ac07b8077206a033e3be82d10fea1dfc0b592c1053e04342b081a7019e4a720c0c27f030115b68108ff520fe08f483581d9006a405c02983fd01ea01dc3be87f524ce17242b644138b664bea146c1e10b3a0a1c03b87b5030908f611e90b5202e0ff42eb828d212e41fc2099055079e4562209c88108250a3611e90b51fea405c07a8053051a42f483f8ff500720ff40f592eb0efe44bc97290550b4e45640f984cb11110a3611e90b5202e0ff42eb907f051a07cc82a8413047a42d414681f320aa41fc440c27f20410a361fe85a305191c8e0f981a08ab71c1c2ff44139fea07ac01b80f500a601dc3bf912f25ca42f43be917f030a15642cf909708264bbc86044139fea014c1e183a325a10a3696d8888847b405c209855b1fea07bc07a807f0efe44341fe85d71f163e1c11e9021006a0a3482a80490e4606840cf8f8500d622042dd90a49f0b071482581c69103156c7fa806b232a4292146cff50ab607bc07a807f0efe44bc0f3907e847b3fd407a9007010640847fa81ef0ab601fc3bf912f200e4c3482a8033221a0ff42eb872311020a3417082ed047a08940e28015033d0a362ad8ff5200e00cc39183fd0bae0a3484b804d033e0c5495d822503860bcc15a428d8ab60ff42eb8f8b1f0e16441ba847f217a0a3414582ff056a08e40e14881a21a3fd401987230f120674413c20d01351c8e2c585b30b62220484b455b9fea0ebc2ad90a489170ae403b441387fa4c3c852842b07fa4c3c852855b1fea405c02981ef01ea104c84b803900f60ae442990ab0be216443bf910d23020fa41f383750a021e043f4877d05a23e147c58f871f1210cc22c85390a321c8c2458161094a408481a907f1abe0434160812a8e472a041cb8a948a3314742348826891711e40ac90210a3211fc85e87232181104e1fe930f214a01ac2ad8ff5202e03d47c58f87078243d4540842b08661294085841309164c560258382a62703d48ca443581ea10d2987cff5075e16ec80b805301ea481c98753118dde00d4821530f839601fc7fa455b87fa156c7fa530d8b264b12984c5b3009a0e22982c5bb075e00dc96cc593090d4a8e0199194a1773fd41d183a925b2180a2b6c42b2149156e1db842b215510862be856d0d450ff685d92cb084242d42ad900707fa4a8c82a92dd8b2616dc95b92c48ff300cc02987f8a5474c2415c885307fa156c80390bb084242d42db92cb1fea482c2f69305212e162c2c790ab009a42f496e848f214a4a8c919530b80ae0b32984c3fd0ab6401c9658ff5260f03ec03f530587fa42ec21090b50b6e4b2c2f6920b0b16163c84b90bd0796123c97dc04d24654b468d690a4890f412403d4429a1f246021fec421216a40d41fe90550b264b421fecff50746108485a83b721560ebc85283b5212e3e2c7c385b3226601341fe84052466121c21484f6a5a3156c8038421216a3fd41db90ab075e429496880332596015403b8ff5084242d41da9097075e42941db90ab0746156c803803325963e2c7c3877f0efa44bc3fa818525f64c14983842309494c1e202848b070216bc810828721794bee21090b521763fd4035806925f54c167fa8421216a0ebc85283b721560e8c85d90f5085a4bee8359303202d129625284a109ed4b467fa80ef25a1156e21090b525963fd42ad83a3076e0ebc1da90ab214a425c0258409260244cc1c1858b0b5e415423c90bd006e408481a8287021a046e08d8184a5670f9c8c0455ba5f64b2c7fa92b3202e014c03e92b3202e42ec21090b50b6e4b2c3be82b92272214c2ad85eca567040c95990a52176108485a842d215616dc9658ff502022a0497e92a2a60708d49505301877e4b4a97fc5ed25fb214c15c807ea5f74bc47fa52b39fea4bc495952ed8b6e)))) (q (q (ReplayFast.packedGroup 6 0x1694701828f0b1209fc32e892d18721d842df86451c521b4462553a98b6e17b41d183af1c2a43d488b8e031c0e125414d805524694bb611980f104c147368b98ec51be24bb4711803101f6078450c81830f6e1eec3c591cca72f0fcc5e651cd8572388c07d91cd020e192c72751cda39a388a976ce230062072c0c187b70f761e2c15c8df101f624ac8e6cf5f07e221ca495c1cb09ea13ac27184f10c9601dc7288059085a3d1a439c09d001201da2afc2e705f2089427a81370266138c09c9145083e157c7958e2307e6085c56e455f89c613d409c8137228a107c46782e705f20894306855f1256384c6e0859710e6382c0e285dd0ba2385470d83a900b207bc976487383aa21ca495c21712560fcc636492b842e37744958ed5038a174479181ef17a124ae11881d51785157e09c8137228a072c4958217239a377407d93971daa08c42e1805704c2157c0d55397839604e409b914503e63be479185b7272e222c9d3c85f260d4e5e17782f507460ebc78d911721ea4e4e25482b4a39b085c09983f315b924ae0e5860d027204dc8a280311c2637042cb88731c1607cc7078e1b076a16dc9c9888b1c322134886928090e708c42e1805710e606aa467c2e705f2089409b82ef0272233c9cb817102f245149d0802f239a4e9c10b892b1c46382c121823112b54e9e1ae82f902660bbc70f8f7d1e4e3d0c9d382431dca08c446a53a78b8200fc0e581f31bda3dac07d83a9274b01649ccc07b10be482a8e6c2e705f208948e6539785ce0be41129173239b04dc09c93a6a2e745cc9cb8e1ea2e7084c10b8ec2926324c4119822f1dd124c627a84eb09c613c471a82311ca124a609c813508be03aa467c2e705f2089427a813705de138c09c9399119e473412093a5275205c48a2802f083e0d744948e0b1c02384c70a805d22e60ea46e04929842e24c449453a985de0b9c17c82252732473412088cf09ea04dc27181392756085c9d48929005e0d6c20f893192620fcc76a822f1c794eae7058e011c1208bc10a8928a7530b9c17c8225119e085c49d53a5a73204dc09c93a5042e4e9e49e93a6a74304dc09c93a0a74b072c9d451cd919e0b9c17c8225273213d42718431083a47340e593a52753382c0e681d71c124ae470d53a5826e04e410b8931273e0fc48a28edd039a07228e6c43b086204dc09c93a5042e24c49cf83f106b6451476e8f3b005e07242e480650ae6060c1c287b3074647329d2c431026e04e49d28e09042a24c49cf835b274f24ec01753a5886204dc09c8171228a00bc9cf89aaa747468c03d53a1833e05c42b8802e92670c9c1a54931826e04e44988933005d4e7e9cf83f107da384a9cfce1907e63c7a9cdd39b039a07846ea539b9d5207546e948cf85ce0be4112813702724e6c0178e1f02e23b0c1098133119d4e6e17382f9044a4e647728e1f09ea138c1ad835d083e3c9c7a1803f0b9201949cd8ec30426167c0e6893322f60fbc3d98f5b0fea499c2188e4aa7373b941ae8f430b920d6c793803f0ae2067c0e58ded01f60ea48ca5399826e04e40b9802f06b60d742b893991c3e3c9c7a1803f27363b0c0cf81cb03e637b47b580fb076a4e762dd9194a7374e6c0f08deca7370d6c793859f007e0d747a18ded07524e6a9ccd39912554ade95b882aa73701649755399842a24f2495c57106ba0d6c4958217127924ae7098e151c12165c0cf81cb03e6370470d8039076a01642dd91f50bd924a609b8139125624a40175397842a38229cad39503de37029cac139026e451470985b702e64e4c017835d1c2a0e9c92e8dc0a72704e409b91451c2600c46e083b50bda214c15c939180fa192c02c8e01085a385240ec50f063220723f8c1b103f51f763ee87f0a71f0824123538d86b60d7c20b538b8d161a642c453898a3e42948af853ea70f15dc2b586a2a14b0cb485253858b5e48cc9c1c0b5027d4e060a4937f8f5614fa9bec895219a0ccc1f281490c86031c224537b8a5a402c22453798a3e14845d1433986720d1c3ad537787ba107a846d08d1fce0ea484d537587660ec47f95373a1223f741db9094a6e30c7c39653518a2e4d429b7c1b303e94db6296839d08910926363852f0e85091612482ed04894dae363884289a713f488d84d2a6d306c415b53678dae0ad2696cd2d19fa0b046704d2d858a0af4696536583624d8e86c8242a6c30d143a2535f8bb6070a9aec4ff102d4d6e23a81108383019c0e043e58666149c39c408f87ca023a9acc30b163d4d5e2d6819ea12f16a484b863aa42b15dc90a46678cce11da894c0c722514d562d6819ca6a716c42d68730a14b147c8525351863e443a9a7c50509a54d361cf8442a6971a4439653498b5202029a3c1bb23a94c8e2919322a68b0ca439b5343861219f438e53298a120c74295874b0682443c3a187450c564ca204fc0a9013d4cfe10180dd0cb24cfa9a0c203267f0d14123533d83120a3a99dc5d10bfd027e04f802ea67306240fa53378b5648ca99ac6a9056d4cce29390aaa6631424396532f834a0aa23d7c7dd0f5d4cb60e191170ca6110a995c5d703854ca62e98764a64f225439c532588e20442991c6ab0e6d4c8610f85ad03414c7e0c48290a63b0e6c2c4531b8cde0a4a98cc067005d41ae2b7906aa62f0ccc39b90cb02914bc68bb86a29b571ab435a8daaa597) (ReplayFast.packedGroup 6 0x97c1bb83f1273e3d5c79d804d03de07243f3d30d0f760ae421d864b1c890dde12f84f509c6107400480fb042e098c46782e705f2089451b810b0fce085c4978c6706ee10ec1e9492f876e10ec79f4377809a10ec7598f3f069f078498687bb05724c1a12fc4f509c610740048217119e0b9c17c822518da016407d83f1273e3d5c02681ef260a0722004c0fb04c6233c018825f0b32078496287bb05720d3c5b381e10b324b143dd82b90f6e1e2c07d8217006201dc0048053013a0fc4497434f84be098c467842b069e07842cc92c50f760ae42e580fb00620ddc5b3c05900ed0dde27182e70e6207842cc92c50f7644c410b803105f208947a5837710e71c247a9437789ea138c8c2841f1e360fcc1bb8c6f0cea31c21a7c1e10b324b143dd82b90f6e1e2c07d8217006221cc0f0859900620fc41a78b6707460f341e192eb00b23cea5b3c3e7091e456a497ce450fcf10ec79d434f87e616642e5939f069e4bbc79b434f83c20e8c1e392eb00b23c6a12fc2630b9603ec10b88cf00620b9c17c822509ea04dc271813904be0d3c0e581f5228a169c0c7841f0fce213c1f9939f1df23b5402b80770efa1fd42538f330df221761e885fe909f04cc56e47e789c613d420f813315ba0fcc77c8f2f1cce0a0c623455fa33a01ea1a7c25f042e0b9c17c8225069e4e6c5e8434f84c60b9c17c822509ea04dc2718139228a169c7d9841f069e085c7688ef903aa4e5a1a7c21705ce0bd40f587e684bf085c13188cf05ce0be411284f5026e138c17a81390abe07ac1a7825f228a169c7d9841f0fcf0a4c5e692d307e63cda12fc5cb038a08ac0e381eb01f6085c17382f51d123b343c088810fce1f4c1488bd304be0b145e2434f8abe098c2e580fb042e233c018801b003a0bd427881f3125e38cc1a7885d0106213c3bf8789013a0fcc75891e923c524be0f580fb1d121e04218843b0fd2072475983f1075a115242ec55f04c6172c07d8217119e00c4719834f0106213c3bf8789013a0fcc75891e30fce1944891484f83d600c432547e78dce07ac14d8e890f061f8c72f82cf05063b343818ec68abf157c0f98eac8abf098c07d8137027242f4756914522b20e8c71c8ef908af0fcc88a434f85ce0be411284f509c6107408581c907e228da131c34f08ae07ac7078f0d09c613d446784eb09e221ac17c82ef04c6090c1a7845703c207bc0f587e7083e091c018801b003a0b9c11280fb109e21741f9855e90bb085c06e8a36909f213c79185971ffa0fcc1d4885790ba44c48c0484f8b820d5410b860d0ba23ab477c85a70b2e3ff41f9858910ae24bc32e87608fcf01347564457869e233c22b83630c461e960ef8dd888af370410b82e705f208941778263048e37c4306822b09ea138c20f8ddd1ffa0fcc42b913901ba1f9c51b434f84c608ac467803108ae1e941a78623042a16648bd87b3227237c4115860d0fcf19242e082f905de37046f080ff224237921a7c2f904561e941778df10c1a370407f8ffd1bca215c8909139069e37823d2cdf11b82085c13087d109ce44bc7fe81830c4737740268dd288af0be41778263048e08ac46780310c4645cc22b859922f61ecc3db91390fa6098417c82ef0456040407d8e191c46448430686490b823852311c2f905de098c12182470456233c173822509ea04dc2718139228a107c311810101f6386471186272242183470a85c100b219248d6880b10cd188e09c8137228a08ac01886230f4a213c3f386279c260ea4313484f827204dc8a2807b0efe1df43c0910d22fe1f4c13082171c26380c2cb926b230238949cf93951c3607cc2e887d587a247c23d2c22b1c463cac10b83f3179a063c0d881f3188a313c7868f6f057e0ed44274623827204dc8a280090c4601fc3bf87890faa388c3d28f2a8fab01543068e071d22085c1f991088c47016400486270c463cac7a383b30c8b10b47af46279c2638541d9842d1c31188e10b82610fa2139c3c48ffd013a157e78d842d273d115e01884f509d6138c27891731c1203ec13087d10faa1e2415c80770012016404e923d07e210b40e442638abe188c61c86451ba603ec17382f9044a233c8e6860d22e613d42718139026a3a243bf878109ce1f4c3f492ed04c60984719832501d6041c20e81c907e2115c5b3862709fe4c2e29093809d1303ec018807700aa3a2272cceb107523aca61ccdd303964e6c0f781c50ba23afa311c55f0c46072c9cd81e103c607142e88de88c47166432282e705f20894467855f239a18348b98139026a060c3db885b0fa6189497683f10c46379461c8dc48c47191417382f9044a233c2af91cd0c1a45cc2cc81830f6e216c31283f10fa64bb431187bb01f609841318231261603ec8b988cf006239649d4c2b900ee015474c4e5985ce0be41128a3b020e0d2438b84f509d60bbc17a844908c2118c87a911726ce1d6472c530b827204d471a8edd1873041c075464585ce0be411288cf0abe47348b984e309d613d4278886b006238246e0859903c245ec3d987f50c8a4c2c70546458c1a38242cc803103c245ec3db885b0c4a44bc42687bb05721ecc16881690036007417382f52752386c2e891231c1e1914709939f06a630e43b0865d0b12168c71282910502311a61cc5c11c2a10b4496c64b1c0119167078e0902d2006c00e82e705ea)) (q (ReplayFast.packedGroup 6 0x163c7588ec70796101c22cc48f07010fa60f78e090b2600dc1a78e150b76016480c434f83de10ac71185b7272217b2097cc6903de002409793bd069e36fc70c93b5277e0e2c7048593006e4b143bf8781057244343f488530bda16dc2dc8e231cae12a490283c10876384c22c845502160dd427d83e90a322a521a7cc69069e31bc27a84e3027204dc1a79145083200242d6817118d24ef40f7835d005e2b1c308863b03164ebc5134ac798d24ef41a78139026e05c41ae802f09ea138c8a2841903de00249428f2b274e16dc8ab85ed0dce163c7978ac7182213048dd8f36958f16b40c7818b0c7615f42ba86a3098212cc1d0434f98d20d3c63493bd277644940f785e1039247dc5638ec4a3ef072463493bd277644940f793070efe44348fb8eb107824ebc540512583de13d427584e309e248f489293c180aa3a52637c033277a07bc09b8139228a31bc9d2d39d1e3531be0198c6f1e7616ec9d24c6f98de47da563c5b7245a3ac41e0813303fa2b1a942c1ef274e473c9428f5ea77f07bc9da835d026e04e40b885ad228a00bc70980311c064b143bf82b9221a214c93591cf2416389471185b90b7a18447148e0b0cc2469a9dac137027238549da85bb00b24514709803927314ef608080fb1c314eee0198c4ea76b382470a930580b24c129d6c0f501f63802634d3b5275a37c42db8c691bba37049dd8de5276248b29ddc3c5085a37c417c82ef1b8a091c1198cb8a76b4eb46f88dc11bc24ecc6e293b7276a4ee6173813305de04d4083855306a2059a9dbc4f509d610fa9dacc691bba16449d68df11bc24edc6ea81730b6e002409b8139276a37646e481ed243211fc4908c1108f237d401784cb23754ede0328896a76b16dc0e591cf109645fc8d680631b9d4ece04180f11d794eb69d693b183da37629d6c0091bfa31a46ee8dc10bc213d427193ad1bca10641f780ff1aee2a141e993af8876042a9d6c03f085637842dd93ab1bf216ec308859108624e7c6e286e900be37d48d685a90e42201431b910d25654eae30885d30e7610c432d8dc50456020c078805f232d4e7e218921300be371296ec1e3261931a66e0800905f204dc1738139228a087c6e9821303c64b746f886110b560d6c09b81390c7631a449d837b005d4e5e6fe87210c714e562158f1aa723214c15c92c4a5a7101c04052c5a7224b1272bc1ef1c523b2c89292dd00b2014c7ca8f4f0876395a962c07f260e040470c5227a44e175c2e98ef0a44f3e542ed8ee8a3cf18448d351e39e9e3d4c3cf8f4a870b16ac1c251bb8e420be417391bb0c82474e0ca821ea39b04dc09c858323a544562d583cb070b101c1c2510983ca01f2824c2a112d917ce12f85f2a04304dc09c92269d13116c3014c718c161d82637c8010f0e4c1a42ec5a110b930e600d801d0b420bd4278892d8c2217fc8f48602919f0f3c17384e3080e478c12f863d0be71c243964009801217cc6f647d5818e4a2a2f9c00905ce0be411288cf0be63c9c70f803101f624b47b581ef076a30e46378f4308763df42db922d0fa931be1da8c4f83de4e7261cc00905ce0be411288cf0be63c9c0188e1f125a3dac1da81ef01f6392c3fc877f0efa0ae488687f510a647dc9068f5b1dca473c7be8c39085646547a14c398b7216ec7c38f4309520f1487a492d9e4e03ec5b3892d07520ecc7a18f5b085610b47be8e4b1d3e020c119805323ce2b725b3c1eb1e1124b6793892d1d86169c73b8b670efe1df43c1910d0fea45fc3f1926b1f0230e46278f4322de3b940f985d1033a071c13b8f0918cf0a6c16786e70c01313e2d385cf0e0e0f243238605047a07cc77284a71e1130e602a8e9e96cf03ec5b3492d83c241543dd82b9260e192c1d483b3125917ce70f8031009a45cc7618ded1cee078407d85f316cf3a7c56ec05500ed24b67258f430fab10b47ad45f383c21dfc89781811e11156e3db878b0be60dde04180f10139098e27a84e306ed002617382f9044a00246e0821709ea138c1318377883a37941f88c6c84c7002417382f9044a370410b84f50266138c131836307e6107c56e4263919e098c0048dc10062188c0b4855b085637841aa87d50862371404183768fab017c2f9c4311b89156e2cc8487a04237621bbcdc90f661d7c0868dce84bf168c2ad400984c600241bb8e15119e00c409b813908563864080825f228a384c9cf8597076617cc8c0425f80120ddc70a8263119e00c4704859903c2097c3dd82b9087624b21bbc00904c6233c01883771c0203d42438e1b0b96122c3ea83a91c2646143848e2a8fab00c407a84871c36016403d877f0efa443489787f516ce1f540f98e0b0b92499a5b3ce090b32097a3eac031026e04e48a28e131c06165c8c0926b273e1f54712448b83d6383a1bbc0310306121c70d84311c320eb41bb81cb03aa42f4705437780b201ec8ca877f0ab217248978e0b217a07cc12fd17322f638220c1c10108623862004c263119e00c407d800904be0ddc0c184870862391a243c0590b1a07bc1d785bb090d060e02c80fb00622d9c61c8f23009a3afc0f0818309161eea61cc0fb0752115a5b3c58d03de0ebc2dd90490ff10dde018842b1e7e07bc1bb877f0862192c72043778b1a13d409b84eb09c613c409c910d225e060c91e91451e360fcc1da918084bf002413188cf0062) (q (ReplayFast.packedGroup 6 0xea42e085d1235a180c40681cb0f0e4b12313c0810012156c24388af08b6168417c82ef1f66090c12385d10bfe452c083842d22b204cc87286271cb2084c4f450e5a1ca29c28a5c2e705de1c241a84fb381020024457845b0b4224a474485cf229612ec2ff4e8989ea13ac2244e5783aa07ac7684e53949229dc715c24d1475233e7a58f910476394a457c3d10012168431d863d0aea4a12452c5c1232921ce715877f225e449479b48418ec2383c77e8ef91d5a01642cf92ea8ec30784341c1eb1d59156e2d084070c7615d44674487810237c46e0800905f20bbc243863d0ab6375412185c31252371404180f100ba45c4305c1d31bb1156e04080090b423704243863d0c7215d422d8603027204dc00485a10c7216042bf802f03e6013a243cddd1be2168417c82ef090e156c12185a10ab637541188dfd0e4237640b88ddd09c613c46fa860b0d06063c6e4849308fe0a0c6494683826e04e44ad802e8c170b9c17a82931f65156e17382f50ba207cc3008fb30d220a4a243cdf11ba61e942d08dd30ab6121c1f3863b0c16167c10981690e2e00fc1a982e705ea41543d98dd91bfa1c844208df505221d8414085c10d0637841b283c7188521063908df50cbe37e437e885c8ab7374c2da85d10b9e37549cd8de10462019482a8519908206aa243c59f090e167c01f87bb22624b4c8c0408180121844452851910e61684040863907ce47dc72b8e89039622bc6e08dd31bba084c82a803d0ab522be00486110b4218e42e588af25a70e8c942c5ff0be70b9c27185f2a3fb00dc0198e08915f00242d0808108b622ba744c5cb1d1122be00486110b42020431c91f702e6172c17384e305ea13c42ff91fd0e5a1bf433685890862117c9d688aea3fb18e434289990b11395e2e581f31cad47de2e582e709d60bbc2718c6908b617fc3a4872d0df21d0a892c1e120a921ce00488a50a32026c70d8de91e4600cc07d901910e63afc82a859f0f760ae482492eb0ff201648fb504987524122439cde90b5a21cc892805900a647de79f91bb8876391a892c5ad01020f9c80c85191e4601ec3bf910d2302156421591951e7d395e0b882e705ea4e840ce8dbf803a4e2c14948a58012026c17c82e7043e16b443988a51b7e395c70d504988563cfa72bc139026e4514791842b1e7e0d4c72b901983d63c1272bc0fb0066016403d877d22a645fc3bf84311c8e465435c808301a6158c3b1811f1d3536fe00482e705f2087c2e58dbf0e0221726dfc5cb0012184427582ef1b7e1d0c384885c9b7f172c6348c6f87a24562634c2f905de196c2188240914b026c00482e705f2087c2d68873114a37a2495cdf9275637f2452c5cb0b5a05c430882ef05ea13c442e83d10e02180c8ac8df91bb20acc8f490491ba921ce09c8137228a0e8c215812f1bd2172c3f3c5ff07d31c246fe412f874604bc1d48f3f0b9621cc2ff412f87463c8c2e585ff0e123cda04dc00905f204dc1738139025e026c1f487b7228a087c28c47b788561e2c1da83af27291e2e6f083a71bb90fa6004809b0c2204bc1d182f9026e0b9c17a84f10272209c1ad85ab228a087c1f48dc11ba63794109803d03c64c341d580ff0f6e37843c585d5087648146e2810b09520ddc45283e70b120e0431f86890cd90fa609c8137025e209c8a2809b03de0edc1d78e1923fa07243f38f3a813704bc09b813901360fa48a28827904e0ed41db8f1e904f37941d88ddc87d3026c09785e107d237046f88dd31bca084c0f1930d075603fc3db8de10fa6098411582311baa17740fe81c487d307bc1db93bd1c3247f40e4930d27521eea04dc12f0746002417c82e707d2087c41383b5075e026c7048e131c2a00dc2d58407070210b4701848f275a380471280530519026e0f782e705ea00cc07d8c4f01363b147958213261a16ac20383810f7639ec24782b91f220a5c4958183850e2f1204dc2f905de10b412381330136084c0c18e32813703ec01981ef18d21e2489792dd1c66020c04d4c6981f600cc3bf87d115ba4bb47184c4f81f600cc0f784f509d6138c278923d261a1eec15c8add1d29209e17382f907d2087c09783a300120bd46e08df11ba6084c0f1930d0f6e1f4c9768dc5085a37841d38ddd0b56101c1c08dc9091e37d414b8287188d0fa609782f9026e0bbc09c914507d237c46ee83a71bc210b46e28247046604cc57843e9827204dc8a283b5075e3c6c2168f2b05f204cc177834f848e38f40c1c23315e104be63481ef025e0fa40c1803301f60d3c627939d104d313e1a78c69025e0fa40c18139026e45140f782f905de10b489093070efa0ae43fa82d110a60f146378e4f00a6216477485dd21ea12546274c6fa39e32e41198e3c989f393c73d8ea110b20434774812b0536448a563c05300aa38c2413c139026e45140f78f471e364e9c8e7434f98d204bc1f4818301f600cc09c8137228a00242d681ef0c220d3c9ca8591086210ac72080830ff21dfc886878923020f9c413863a869f31a409783e9030603ec9dd4183827204dc8a28e13069e060c711434f827204dc8a28e13007216440f785b7239e0d3c4258e1522fe49720c1c039085638540c18c4e8a3316ac969418383064eb21f4c12f18d207bc00483e9006603ec28c912502660f1458d45198b760164982807b0572214c2f6920b0b16) (ReplayFast.packedGroup 6 0x1ec3bf910d24b246021bdc059006e4bda03cc09b01020aec3e8800909ea0be417384e300661a0c0bc81e10d82087c03c84191e36492496f8f2a80f301e434182e705f205e410f884f06b60b9c17c8179043e02049de800901360aec3e885a1026e04e41bd802f02e6160431c884503c200cc76c8f5300ae1c84975859d1e950dee17382f902f2087c099837b15b521160f0803300b2121a341c08101360aec3e8800909ea0be417384eb09c613c4422821f247a1a0c02c8033277a168496f807b1d8a1df4308924922fe327a422c03301024ef4004809b05761f4427a813709c604e48a28419108a3c6c56481cb03e63b6477e8057187701ec3bf877d221a1fd48c08371094e166c23c91e2959304cc5648a1983d63bf2422c08100664ef415d8059108a20343c3807b039607540f584f509d610fc22090bd1da1211602c8081027204dc8a28033277a026c15d87d1108a07ac03d877f221a30ec0f98a18987713d404084e308320aec510810b09ea13ac8b791ad0ab210fc8c090bd1da928668b791ad24c23b52422c059027204dc8a280331df2493c886922a80f30204004809b05761f44109807918763ab203cc0790efa45fc3fa8213041a0204004809b05761f442d081eb108a286496f8c3b1d8a18449248c9f8c7245f4637916f1d5131be1ad85cb026e0b9c27182f509e204e40b991a7005e0dec63785fe9877083427a813709d6138c09c914508322c66924843e9433084c10684f5026e04cc27181391d66451420c92491e8e0b3476c81f31591211615d884480f30aec03c884580b24f0203cc03301024ef403c47d19c3637a47ab8f3f277a21141d684f5026e04cc27181390fa23afc8a2841907a62c623e8c059075a00cc3e8484580b20eb4019813702720fbc79191451d7e1f460f08487a4b24baa15dc08101360aec2438de90fa2386c09c8137228a3afc10981e106ba05cc0178e73277a00c474d8add0efe44bc0c08f048fa3026c04084871eae37a49de8e1b027204dc1ae82bb02e600bc0188f2307660fbc3e88e9a8d830ecc4229124890f04e409b835d057605cc017808100120be417382f509e216842438611234e28640f9821f0c7618e48be837b08fa43d436086850cd928662d0835d0c22469c2ee84f509c60bd427892431fea4a0c36184190cda1a1431b47d180aa11549798078890f0f2415d91590576121c09c813706ba05cc027802e8ab7149c98b44878102002415d82e705f204e409b9145043e121c9de83c321ea12541ae8173005e00c42ad8e091c0607843238e291c0e01540868add0efa0b4409582a31c1d156e27584f5088a156c3e7d1170f030bbc17a86238c8e0ad22adc0dd078604e409b91450b42177451d821323f23b32243c139026e0d740b9802f228a0d8c6e086230426372417382f51bb20a3c13f8c468577020417c813705de04e42438a191b8237946ea80ff1f22156c1218df10462170c15d91451ba600f410982610fa21f3c8979139204e45ea15dcdd51bca370427a82ef09c60bd420c8ddd07de191c6fc82bb1b9e0a9c64f455b8ab60e8c04084870b9e0d74744878122f9156e04084870b9e0d7427a813709c604e461d855b228a10648dd455b8012121c61d86110102168427a82f905ce138c10f855b083218ea61dca191baa02046e0848705f204dc17382ef0272090c6f8823123ee45141e1821f1ba6084c61d51f79bca370427a84e3083237741f78cc09f232864305c60b1ba9286672b8081277a121c2e7835d09ea138c50c8e0b00ae3e443c084190c4e01ec3be87f5059a388c8ddc3c91d11452e03d91a305993e4650c80811c320ecc3c08e12943328641ae84870b9e1e041d1803301024ef427a84e308323a247c890e51dba0ecc76a50e580ae1efc1664f919ebe0ecc7954e898012168417c813705ce04e4308863b0c06087c0c58171005d286604093bd090e173c00485a106ba13d417c813705ce138c17a84f102721e0420c8a190c2218ec31b821f02e200bc2c4818b250631be342866d0dfa1cb250cc0330b9e286402b807b0efe1df488687f5059a3cac73d926b1f220f2412f4a199dba3b541f792f500fd2116880923a8f03121c09b8139228a156e2e781f51fe9121e040809b05f204dc17381391c3637a47ab8ee101f607542438f6f0ab63c8c8a2821f1d7e07dc10993af1431156e2438f6f00ae075407d803307de0ecc03d877f0efa44343fa91810ab221148dd448780ae075407d8033026e04e411882cd0f861f1c3e982b904c201ec10983b31d7e45147914459885a391a040c09b090e37a422c82f901020bbc21682470ab6386c72380831ede08cc02980fb006603543c887810c95156e0e581d5259a3b8222cc09b090e37a470d8081001204dc09c8f3f08b23dbc79f85c11bd203ec0198f23075201648c944598b564514203855b079611622adce731d7e016407d8033051a3dca243c55b010213d427584870b9e1122243c55b05f202041738487043e00242d08c6f1d113ece7058ee91db24ecc71a4c6f82e204dc09c835d078e00bc0c58602915f168417384e30c06181c2ba87070e121cb431b4627806600e4709455b82720b9c17c8487043e02041778135020e03ac6378242890f00242d0808105f20bbc2ad8487115e116c31380fb275a384c711842d125200e470a824300b2))))) (q (q (q (ReplayFast.packedGroup 6 0x37b40288e4b01ee3a7c06781191dca1d7c7b585bd20723c223afce9f1c963b9417c82ef05ea0f0c1208f09056208bc14f8c9c819f046477280f31c3e01241d1875f00a237b41d683b707663d0c7b58f271d3e01a49108e4b1cee03dc01a881903962b740678f089033169c17382f5052606823afc0f31c3e01240b8813702724514017835d1e4e0e947a14119889613d4275811900ce1d7a3e9c1f100fd04660798e1f009205c422584f5026e13ac09c802f06ba11040798e1f0272012422584e309ea04dc8a2841701fb040c8de40f3812203cc72587d31bda03f40798e4b089602440048057034a01a408c47d589824c223e9cee500ce01e2079cded018e112c27a809109d603cc03c875f80d61102079cee503aa0244079844b09ea138c20e83ad076e0ecc7a18f6b1e4e16949678015001103ce04180f300a63b9474f80330ff21df411780d182d6454c3fa81ab034e03442b0811d0ebd1f161178a468f23149c0a4478f875a24ba32ec82727323c7a305cf5f059a3b7222bd0cf06950fc603592cc84c701fc42f888a842f0eb496f41199dca3a7c7a18f091eb617241d69038807b01e401e8dc500ce37546e78dd9053e370408c8ded042e0b9c17c822505ea0bbc15880931466041c6e08ded042e098a08cc079007a37140338dd51b9e0bbc17a860b1bb20ac414f81190307375417c82ef1be2090c1188ca28233046403c826107460f440c142cb846221f416642618b42008c01282f509e2172c49641839bca046403c803d1b8a373c0338dd500d237846e0809300a220ec6fc85cd0e02461440c8ddc823301e401e8dc500d237840338dd50b92373c6e08093004637a40eb8119046237c40c18de5075620ec9168df91bba174c1308611107a37d42c7927484c301e401e8dc51bd2060c6f280671baa075c6e084f505f20b9c27182251bda107410b83f103f62f320c1c079007a37140338dd50126370408c823115b504666e280671bd207ec0338dd503ae01440348de10b9206ac3e187d3030637b400a811904c100f603c803d1bc201ac17780c705f209046ea822f0596373c6ea82ef05ea376415881d3053e2f62165c03d1bc2072c03c806b1baa3704041809300a237641178dcf053e49020c1c21704c100f606384f509d60e2c220818303961f143c782331be20d546e08083012601e400a82f905ce0bd401e81f31bb237a416585b3222a0f2c91082250526068a165c5bb071637743c584571bda4e7c376892a807b01e46e78dc100a2374c6e4803d042605a40e5810d0ebe1ecc0c08dd88307370417c82e70266060c10f8dd304261e9456041838716031c27a84eb08821f143c782331be208ac99582cb1bd20a6c2eb80791b9e0e2c6e08093004a060c6ee878b08ae37b430885ad0cb6469c399865d0da221e46fc42cb80f2005401282f905ce4ae416582248307370403c801505f20b9c17a9115079648841128ded1b9237d410b92a51ba60a5c3d281828f1f01e40498dc10f8a373c41681bb0faa01443c787908233083408c478f9b9e0d54041805108c2117c06a878f10ea227c3b1810d1b91227e01e803f1ba644cc6ee48758716158c0b491971ba644cc8ac878b1bd11e461aa8083026a3724086803b01aa1e3c3c88763100e158c44f88a902460e523eac38b0fa920b603c8dcf06aa3704041809300a23724086803b24a204cc46947c58716031c03680788597184417782f50b424a0c8d386c30569046610993571ba5024e04980f101ea3702049c0ed00f2024c6e08e01277a01a40338e151c16381c0ea8e0f105a1f143e387e30572383c0288133026a154c0b383491c0640d401a828300fa38941d183a92442384a049c0fb1b8a03ec03c80671baa05ac0348de106aa373c07f8de501da014417c82e702660bbc17a81350aa64ee40b38dc91bb20ac41a4810d0076074c14f882d10ea1f043e28df922761d8c3f180930596046456b828308f208943cf8df495b710c46f848558f4e1f1c42a8253035d2b2602e9170909f0d7421f48458d9a0ad23e8c4f509d6138c2788e15042648f2243ce47045e3b8215dcea9045e38ca097c7490e59026e17c82ef027204d4075843b048502061c593b680f3020403c8de505763cec02c8ac9277a386404d87d109ea13ac21f8441025e48e476e90bd109e072c24381c8825f020415d80791e76379404d87d100120be409b82e702720e8c1d4837b1e3e451410f40798012026c04082bb0fa2168427a82f9026e0b9c275813900f20f9c42293bd159210fc2209249043e4514097884f15b60fbc78d8b19a4723b5256dce152472382a564c137027247f48a28626908b01e41f3809b01020aec3e8800909ea0be409b82e709d604e46e083ef1bba451410f8b1880f3002404d808105761f442d084f5026e13ac271813900f237046f088451ba6451420c8ddd007e0e949db86110c6e11046fe87211bea166c8c087f722fe45bc6ea884f83e642f2422c2bb010213d4275843f05ce0be40bc821f0012026c04082bb0fa2168430885cb249218e48be8c6f079e1b060fa860286f7168436040798012026c04082bb0fa2168417c813705ce04e403c83a3075a0ecc78d9145043e0dec7a386c18c22172c942863886f713d42758643087d01e604093bd057601e470a848b00b204dc09c837b1c1245143138e130d07) (ReplayFast.packedGroup 6 0x10d60e584f505ce13ac27185a1086a047403c803d0922173472b806b00ce122c308928324621bf437c872d0c6e192e22d84408917072c21a811d007a122c0f58f0c8917072c21a811d007a01e472b806b1432122c1d19158891717040e58435023a00f4245803300f2014404991928923072c21a811d007a12442e88e568ac70be41778067048e070a248c1cb0b4210d408e8079002a0684012803d02e20be417782f509e20ad44388e5700ce070c12386110b121a1c336411d8092047221ac7610f4a374a146c7ff24bd071672c8dd2823b16b410e819e8237103c8de40d1826e04e42bf8581005d033e0678f5b01a2046c1e88f6a823737b406880cf1eb6046c1e28f42823707bc2dd805902363c9c01c80d10746486c02c811b0ebe3c9a08dc0cf1eb6046c70f81090811046e0678f5b01a237b41e68f6b03de033c7ad80d11bda00cc1df8f4300b20f347b585bb0746487a068c0cf1eb6071400a84351e4e04741468ee501a2392c0348f431bda3a7c1d78f6b092216949108e1f246639dc7c08563006611e40868ec3039e1674143811a81a3034474f456389220be417382f5044a0a4c8cd40d1886a3c9c0e28015019e3d6c0688ded006e00cc7618e1f0b662192068c4351e4e033c7ad80d101da102404940d18ac6072c1468ee5086a3c9c0e28051002a033c7ad8ded0c96387c041822f01a21f7a325c49110ca16cc0fb45639bda10d479380cf1eb6158c07680ef0812387a2b1c0c7051a3b9421a8f27038a00540678f5b05f20b9c177824103aa08bc50d8109044a4a948b98bc2851b047421a8f27038a01440678f5b00ce01ac7258f431bda0ebc7b584910b4a17449108e1f1cee3e0401980ef0c0607cc1468ec2823b10d479381c5002a033c7ad82f905ce04d43258ded105a019c0358e4b1e863a7c08e80ed0212089470f80330ff2020c3bf877d22fe21f40d9856316ee2d941268161172921f65e592a522e5158e1aa805110fa1d8c2b1919490fb047c35c411d838a20b40358f4306aa3a7c0338e4b1bda192c21a8f2700a2033c7ad81350812387c01980ef0ff2020c50588ad143e1dfc0db8763023a298a416cded086a3c9c0e280cf1eb620b4725810700d2102474f8e1f006621f2416ce9f018e3b946f6864b038a01440678f5b00da20b407681091c3e08bc01987f9010603443be482d9bda192c21a8f27038a01440678f5b0812387c96b842b1ef9192e6f681ef1ed610d479381c5002a033c7ad849103960be4173822503c24ae476144359bda2d9c0e2882d1bda00e40338e4b01ea01ac7a1864b00a2005417c82e7026604e403d877f221a44bc21a85590b7646047b583e722b23b0c110917b018645ca21ac1c5105a01ac7a180671c96192c21a8dec905b192c0e28ded007220b474f887d9dca37b47a181d500a2492c784482d9dca37b40ea80390c96071402880cf1eb60be417780691c96090474f822f01ea01ec522877d021203440418e1e8c9737b41d480391e86071474f8025002a21d477280691c960144784851983aa08bc14f864b2346069a0e2c009019e3d6c08481c51ed6033c7ad84091e4e16444168f4308563df428c8031009237b476183b503d221f48c083e710f121f60678f5b08123c9c886884d239d14660e28f6b019e3d6c4168f4308563df42db835d08123c9c2c88137026604e405d8875005e10b41068ee502e2392c761805d046a01140e885188813012c20491bc905b07147b580cf1eb621e42048f27074e033c7ad887908123c9c1f381c51ed637b42c885bb007220b48c0487985f20b9c0998139017a005c0248220905b01643fb875fa2fe4b820e2cded019e3d6c00484911e4e04d401c875f038a3b9402b81d5105a3d0c1d485c922de2d3c8ca880d01da1f240d5822b019a4724725482d9dca07540678f5b05f204dc17382ef05ea04e41ae842d0856173c7258f7d049608d448b802f009247c47618e771f020a5c1438bd6838b1d7c0678f5b05f20bbc2e881c522421d7c0678f5b001212447938f4307522d9c608475f819e3d6c00484911e4e00e40e58e770ebe3b0c2cf8f0925861ecc3dd917f0572192c725842d08623d0c7be805925c51d7e0e580cf1eb612447938039026e04e40b8804903e600bc772835d00ae3d0c1d4919081e73ae497340cf8ebe392c6f6805301ee033c761803703c221e403d877f0efa3c24897917f25ca3e040798f43232a08ec35c85c51efa12547c392771f1903ce0678ec31bda00dc0f0875f1c9603dc029887900f61df43fa80f31c3e0be4416804b06b60bbc43a8ee5048207d4906822f17b60f0c7b548798ebe392c02980f7019e3b0c01b80f31c3e20b402583a3076e3dac2d292331cee123c1468f8090eb04dc09c817300d600ba416c0cf1d863c9c2cf882d01da37b41d988751cee0ff47844875819e0784761482d8896033c0798e1f05f20b9c08cc221023120662cf8045233e45ea28cc51922f51d7e06780f31c3e112c17c82e70442040c08cc4f50266138c09c80170176012c20b40cf81e6387c22584f5026e138c09c81710092046477280cf0ebe45140178f27082e0d748de8f4301da37b401c92388ebf37b408c8ee50ebe3d0c067810103aa48a23afc051019e046477280691bda392c74f80f70ebe3c9c01c822f03aa01ec3be87f5034e0a7c784475f80d2)) (q (ReplayFast.packedGroup 6 0x40443888a300f61dfc3be910d0fea45e47588ed502e2216401780690ff1228e09b813900a2015c01781711d5121c604e880508120404001835d10ea10d40bc81f7114601ec029887100f5228e067841507ce10d43bf82b9221a214c8bc90bb1da921c609b813900a2015c0178e350206228a204c00306ba21d4402809d086a04cc09c80c3237a0834076840910561eec15c807b00ae014c0818e34881346f407680cf027204cc061821d041a0d7443a84351d52015c2de82cb00f63b143be82b90fea214c42c920b08112016001809d019e00e401a8e67078208da204c43b0ff1000e04e80cf000610240188039006e00d440284151ccd201609981390186087472f4409886a033c0998139100a24b443880ed017a046c05d8a63041a08744008409039121c6496880510e2286a531c3e710fa1ffa50dc435019e04cc09c8f3b081e046c08280c31c82083410e80531d6601ec3da882a925b201421a8101125a1dfc03d805100b228660298a1902063902496c101086a033c27a813309d6138c2788139221a44bc50d892d22f20f9c061820d043a20ac438923c9437040421a80cf09ea04cc27584e309e204e42d584150712030c247820d043a20ac91e8ec700b216ec2c7807b10be4b1a496c435274920160678611086a00540258049143624b41f380ab100a443443e8f1b0ffe3ac408093049437012400a843509ea13ac27184f1041a02a4402912f105648f443880f5020238cc21881c8900b28643bf880500f603d4080878d1c8210c479d4a19827204d402c805700a63b64720823f01d524b6024804b086a04cc00b80ed125a24be3bf807e925b10d4067912f125a399c7588593030a18ec14385a91e5d24b688680cf10e239ac9358f4b090f16a431d44098ede20aa001c09d000603b421a80cf0266040420480590b76121c7af840f0236005c0188049041a3b14495d2f91055121e2dd8435019e04cc24387ff237a005c018804b009208347588593256d121e2dd8059086a48448e74409886a033c0998f471e76103c08d8409002e00c40248f1b041a3acc8e791351055000e04e8435090e05cc00188711e8e16dc49592fd239d24ae21a80cf026e04e478d835b009600bc3c7805125b121c621a939c90cb08340614807843a07223ffc40f082a3c7a001c173019e04dc09c8031000600e401b80350ffe1e3c75e87f900ce00bc1ad8e668f1f13d409984eb09c613c409c923d0f1e3c6a3ffc13302723cac3c78ec48ff304cc09c8e3d1c661e3e20a8491843a030a243c4870b7a027421a84911e8e1e3c3efc03123291e3e2488057086a033c0998139276e103c08d80c3020a08747278ec5006e1d867c4807a892316f402b84350462442c1664487813a10d40678ed9260a3aa4069c1fb0239027621a80cf00f2024c00a8051090e027403380d309221d847058ed91dd200cc96f807b1dba0ae442991150ebd1d8621a8079013a019c06980cf090e12443b0878f0fa300cc01a8e028f1f01e40288093086a01ec3be87f5254208c403c80510b7a024c75090391e191d8603c80510126386c7708f6f0066452a248c079002a1ffc24887df1e7d12461d7849081a702742188079013a019c24380930ec2034c79f8e1b1dc200cc91c40d3890e02743b08093086a46cc21a8487013a1d843c780cf0c2201e403380510046009404982e709c61f442dd9195235a189c01988070b56386406987e90ba621943b2929908a91f4621a8487013a1e3c067807900ce3b6474a92011e9e174c4328f528f1f01e403380d9012607ec51347618f1e3d5c1d78f3a81a7386c7038e0b1c520ebc41d409d890e01e40288025012610d406787610b5a1f4479f8e411c2a020c01984910ff21dfc3be87890fea454c9068ed91d2a034c06a822b04663d1c30885d7234e02740db861100a213d427584f1242a110445688710c6e12b422f845b14fd22b63088023004a0b9c27188a9913e21943b2489f89d60bbc17a84f10cda1c843a1409d819e16b403c80250c22469c2eb8023002a024c17a84f10342067c0e1820d013a48541f386d10c6e4e2c3364491876e3cec1d183b509223c6a3e8c07900a2024c21a87d1075e16ec95185bb075e481c3e98e0e90fb16448c047d19d36033c7238e1b00f200543ef93b31ede18440498051086a00cc03d877d22a645fc04187610b5a121c011802505ce138c418806d1eee175c8d387d1045621943b288718c2213d4275865b0c6e110422d86d10d9e117c53f80d290cb18448db47d1819e00543ef8051086a00cc03d877d22a641323b0c48700f201440498435019e47f43ff807b0efe44bc3b08f3f0fa220ac75947618ec2024c21a91fd019e121c3ff939d00f207dc0dc809300a210d48fe80cf090e1ffc03d877d22fe1dfc89780231d7e386c7238e9b20aa4bac9d988311e4616747b78f77105b49bc7b947ff80f200543ff83af0fbf1f7c1d68f568fff3cfc6278e148fbf0ebc1d491151e451e96719823b1d891d8621a8133159d0efe1df8384890f01e403581fb090d1d7e7708ee9239e3b5237cc3bf0923101c899448780f201a40358093086a124424389310df201a41cc842b0216287a37cc931076e10ac76e822f1c891246177807900d20be4035824102662b0a21ac0cf092210d40e5803d1bd204740f18dd2892310d4245c1ef2031) (q (ReplayFast.packedGroup 6 0x393a3dbc05701ea01ec3be87f522fe0b348b78f468ec3172c61c465d802a01e4024840f07a219723afc01500f2012402583a30c8a103c32ec1f5115d191632283a907663cea322cf1b075a3c7a069c2f905de090c03c8139026a4edc08280ea813b005403c8003019e13d427585cf013a069406983c9187211142cec1030135102616681ab0b8e3e521dfc01b003a168417384e30c22162432d88a90c6e02dc31c409d8006005417c82ef077e027489087ce813b0efc04e8003002a01e40248409019d12d62cf92c28813173c00a84f505ce13ac17a8647079230e4222828f0f02445c06e8409020239bc0e48f651d323c0422cc27f05463382204c13313e10efe04e80030b9e005403c80cf09ea04cc27580d31dba04041e48c3913e2040c22240d38b9e005403c8049078e102204ec0030b9e005403c8049019e0e8c04e80d3077e10260fa9230877f000c00a83a3218e173c03c80490062033c2d0843505f20bbc17a83bf224217fc4229116877f0ecc73781c90b3e3a647808add0f6a4b0a069c3b30746431c067843501da0efc0698e6e877f173c1a7c5a1081e17fc25a846681a701bc1d983a3218e12540e486470b3e3d9474c810d1e024b0c15187b305a204aa04ec01500f2012c04e810101ea191478f409d802a01e40258e6700060e8c0188435218e12543238f331d22015456e810d0efa0b4409582a31df1000e06782f902660bbc04e8003074608dc06983af076a209c78d87b71e5610b41a740d38006027406783a3046e10d479183b31eae034c1b1c1090235034e1d98f5707523cfc01c83a305f20bbc00a8459209239cc7b7842d1c8e091c029807721ca1df477082d121ea445c24a829b246a3a6a001c43505f20bbc09c81350006197477083631e7e034c00a83bf01da040407a8f571c8e10c412180ea877f17243ef40d3800619747708057013a033c20480d31d7d0d8e001865d1dc2015c04e83631e4600e421a80cf026604e42ce801500d20efc2048e4700f63afc3bf877d043a44343fa80c324ce0f9c930459d86ba000c04e81370272167475f867f82e20124017459d813a000c21a83631e4611642cf859d1ce51976001809d0cfe197422cc10101ea11647ab465d800602741b18f230cfe0d7443a80491d7e167c32e8e728cff0d8c7918039086a033c09981391e7e016433f8ebf043a012406183bf07ce1a0a33fc05906c63c8c01c8435019e04cc2cf8e730cfe03b408080f51eae391c2078431002e3dbc10685c125f245ea33fc59f0cbb10d42cec3fd1e0910261b18f230b3e00e421a80cf026604e41df807b10321dfc106910d2566030a1dfc0ed0202046c7ab4363886a033c09b813302720d6c2d5804b082a0e2406191bd041a08740768ebf006e0d8c770817310ea00bc79f805100ce01ec7238e9b0efe1df4897917f22f608ec418859d1ede3ddc913882c86c700dc076805700f61dfc897917b0b3a123c7b94003813a033c0998139000610241b18031007200dc01a87ff1cce030c33f880686c71024001809d06c60efc415835d071621d402593951e3d0efe04e800308120d8c1ae8435077e21d402580491e3e228c07a8645885a38f21dfc09d000610241b183bf086a033c09b81390c8a451433f81c91ebe3b742c986e28c8b3b5432e80571c7a03d4322807a8cff16ac980464592621d7a1dfc0cf0ffe10d400a805100d601a48de876101da0efc03d8ed51f1238f21b1c4090006027421a80cf026604e41b1867f0c8a005402880690ec2103c215811b018603b4106821d00f6206415d875e8ec31d8476e46458cfe10240018645105710ac76e8057086a10ac21d87619c8a03d43b046458cfe16441b184090006027421a865d12621914029875f01ea01ea3afc77d05721fd442992a10ebd191671a86450dc7015c44b465d818e026c32280ed020a16dc76e80570cb919fe2048003013a19fc49680ed06ba21d40248435019e04cc07a86e3109a214c886912f0572298c03e8017158e0834216882b039124b621d842b10b303d4722480581ea38ba33fc003081210d497e867f1cde473c2158e7a8cff10d4001835d10ea027402492fd0812033c03f877f221a44bc531926b100a184421581c91ec220ac2d4867e900b0d7443a804905f20bbc402824703fa0fc2402c0c70dc7473c322c4f509d6138c27886451ca11026001809d086a2014204804b0092216408086e30876228c2c892fd239e3b1473d83fd1e19228e75885931e5616dc97f46e380960404024835d086a033c3718eb11cce38f42c9805300f61dfc15c912f10a606142f682870b7216dc7978f3311463caa371c1010092006c21a86e310e33e1440046e3886a24bc21a92fd225e16441ba8479086a033c90585f10b721b9c4388e5f1d06061413b86791cfe16a43714871886a17c4373920b0b72473c2c8837506ba033c93588711d8a3b2c76388a38c2219842d491a690e344bc23c85910bba0d7421a80cf05ce138c0c283fd04ee3c347888f150c2219043cf876490b3040421a807f013a1024024804b0036201400184350572214c42c88710572214c3bf910d06ba10d40678ed50ebe398c30885d524d6482c77685b90b523bc4330858890e310d415c8853217521667588ea90ff316442de85ec88132014001835d013a10d40678137027221d420483e7082a) (ReplayFast.packedGroup 6 0x4e476c805701fa05e410e878f018600e477e83e7187503f604180811db2015c79d81010066027406784351d66034c78d841501fa4a2a069c03700f61dfc88681330272206406992e6810700cc04e835d10ea0dc42ce835d013a21d4041805700a638d2041c2ef06ba027443a82f90482211409c813706e200bc0b891cd0066000c06787e5086a020c0d38e3d1daa3ac4117803712a2245c03d83970bfa1df479b87f5105e499c2e38f32834f05c400180cf0fca0d7404e8875086a00e403d877f0efa44343fa81c3034e0f9c973918105764b6a0d3c435013a0d7443a8003019e1f940b881c3007201ec3be87f505de0be412085cf0b4204cc09c80c3041a1b0440c83970576245c0d581a70bfa171c14d86e11d95070e09981391d52070c069881886e300cc00180cf0fca0d7404e8875086a0be409982ef027201440348845048208ec4988083043a030c1f383fd007201ec3bf877d221a1fd41b89181073211e42ac927f03563bd21fece911daa3cac77c85c320710e6601c91810ab2166c0d58eec8477008c2e7835d0b42184432d858907321f3c2ff4083908a08ec0418f1f0c1600e49d1423b826604e47628f2b006e206403d820d0efe030c88692e8810704cc09c8083041a030c1f381c3059a49343e141c39d523b5401b855f25cd020e1658ea910323b52019c083086a02740408079012608ec0e180510046009406780030b423854019807b0efa1fd494580671db20b347a386110b9618dc2c4882d07f90f0e03c85c1100d020e21a809d010201e4049823b0386014401280cf0006168417c82ef10ea01a496782410216189c03d877f0106382c7038e010a32383a041c2f505de0ac409a83c31daa3a2c71a835307de020c4588a0d1f1629921e1c49107863a4423e8e3089233be471c847d87de1f121e1c2ef05ea0a7c28c82b11c7a0fbc532423b80a2009479d8e1910ea01a40198edd1d32391428c8f00838745f41f3807900460094049809d019e000c2d082f905de08ec0e185cf10ea01a4120810b148a24c4308865b0b121f3c23e41c380f201440498081086a070a11dd17d07ce01e402880930102000c21a83c30387385401992f68103070c3e880808387033c001809d010203cc01b8039071613d427581c31d6210543af91bc8387033c001809d010200e421a81330272087434180c30176105476a91ed020638f2079c037007204cc09c83850c4e3ac420784908103016404e8003086a033c0998139038603cc0408385081e046c08280c301da083410e807b0efa45fc3d288191c7a08ec795408181e60202341c1f3023903ce0e1838b019e000c2d0843509d6184442086370c720f9c2078415041a087405886830d42216442e81011dba03cc3ff485d80b2206458c4859827204d411f806701d5211608088588d0701640e48eb102021a0a420c09d0386033c420838b09ea13ac084875e908304cc09c80bd0c6a02ea415c025236116162e586110b0616148e6882d100e0ff4230811a83870e2c04e80cf0006168403c8025004621040e186110b9616242e08067105620b463483fc905b184417384e3113e1cec3b2482b819e000c04e838b1082070c2e085a10c2218dc21883cf22f9170603c80230b42172c01286110b1213d417c84eb05de1704120865b0882116c45686368b8301e401185a10b960094308858905ea13c42e09283105619b434386850e4646a431c482b804616842e580250c22162417384e30d7e1bf41fe876508b618da325c083200d170627a84eb03e646a432592488387016421a809300f61e0c3f1877d22fe1fd404e80cf0006168417c82ef1056091c41685d1232a15642e08e2325d61e940f98723038609dc6338f0c908301e41c58003019e201c04080cf00060e2c03c880700b210d4049807b0efa1fd404e8385105620b42e8805900f61df48bf91590f4a1dfc897838b10824b9412f88ce905b0e2c7d9893125f520ae049807900ce48e48ca85c11dd1201e01180250b420be417786110b96162430185ff0f9e196c1fe8431100b06cc12047cf89d60bbc17a84f10d7e1d0c977866c87fb13d427583fd0cb51d7e08184408be74604880917a87fb039c22043cd89ea13ac2a984670212041c03c826108910e161e68384877f08740fa40d387ce219204ec01500f201240258031000610d4067809d01a60efc2f9875f07fa01643e78805100e01f43db877d22fe1e92403cf2b1c7a03d49644805806239ec40288a48f9f3c3471c85c126251ede25a91f30f750ff678d8e6b1d66390477e859f01ea0ff23afc0cf000602741df801500f213d4275843f081e04141e8875e8be7174400a807900960e8c322885d081e17cc31e80a90ebf154c23343bf8006034c2e8809d002a01e406784f509d60efc11f844107a230e2069c75f013a005403c8049009600c40678003086a0be409982ef1daa3aa476c80590752034c2e587b7077e3b7412080dd020201ec40c877f041a4434974801681a7005403c804b1daa3b641d480311dd2034c2e093131c691ede00a80790c22172c6348659077d1d7e02b81a5013a005403c8031019e000c21a875f0cba1edc2e583bf04561f3c3ef8f4f1e76171c08092d48fbf17248aa47cf819e10d404e8003034a1d7c3db801500f2012438081f525051ede0d28031002a034c3db8e41253e)))) (q (q (ReplayFast.packedGroup 6 0x167c04e400380660d740018435019e04cc01e808107460f141e483c11bca37a46ee8591013621d401880491b92374c0698df50b5203cc041884d239e17b46f885b90c22469c3308df881074434897917901060f9c106801681e7000c21a8081074600cc1e08ddd079237a41ae809b10ea00f46e480491ba603cc6f891cf109a44bc08d40f3800600f4019835d086a020404d8875015604dc0358173013e033c1d183c11bba0f246f48591006237240248dd301a64d246fa409b878237741e48de90b220e8c6ea92251b8a10ec6ea83a31be2225c0308dce8103000c01e80cf05de0bd40408de91b9e026c6e98683043a37541bd8dd905620a7c0c1409b8006026c01e810301e503f615a911681e7000c0678033013602046f480f3007a13d42758dc501fa0dec22240fd9b9e016c06782371bba01142cf835d086a0834054917b10ea1ecc6ea87f524ce0b342e38df11bf2098432340818006026c01e80cf046e0204084882681370204001803d019e08dc019809b1bd2069c413409b807a0d742d085cf013621d407e86c08137173c01e80150092431c1a786471bf2374c6e48dcf05ce0bd46f28dd90f020a3c151827f14a2114c25b8ce48103000c01e8033019e0b9c17a80811bd2373c08580690206191c04d8df90d0637643c08dd31b920a3c22c410b807a069c27a84eb02161d84222410b9b8a00f40d3835d09ea0be409b84eb05de04e443a8dd5048208bc4a8802f04c21112040c003019e00f411b8ddd00660d7421a85e1021621d40408dd5020648946e2410b8b2200540bc884d239e17b46f885b9240a12a46fc4081800600f41ae8435019e21d408540338006033c040803d0066069e20785530212119a019c003010200cc067803d046e1e2c6ee85911bc216ec21a84f509d63794963884b22fe10fc220916f020621646ea4179a25e01246e48dd30237079c6ec410b81fa07dc60840338066000c6f440fd826604e410e80ba81a301943ef409d808a17ca040c3a30066000c21a80cf007a37846f480d107a6020402584151baa46f48f6809c81a316ec001803d07460f2c6ee80d1000603ce084803c81a749ac14392b481a31644067840f086a04cc08d8017006201241068dc91ba6020c95787bb225e11fc898884d1bea17bc2d486e71bfa1c84068409d82063712040cde91bc216ec0b983a3086a033c09b813302720f4c1ad804b082a00bc0618051041a08746e48dd3008224aa019c00301020f3c1e88435013a00cc94585cb019e184400183cf1bba00f41d18435026604e407980d3043a012408180ba81e700f42d087070c0207d410e9396813b000c04083cf1bba0f446f0803d0746033c21a84f509d61a0c1f4809d01a610fc3308dfd105e12bc3cf40d39bb2374c0228df525ca1eec898926b1b9102761aa80031bf2171400183cf1bba033c01e86831ba601142cf85d102e60e8c2d084351bb20fa404e8dfd0e420344400876f096a3722068c0450b3e4b9c1ba83e708f2482204ecdd91bf2374c0b482e705ea13c41488df50cda1bac32f828125ca25ac3d98c710b11020606785a1000602042e887e68103033c2d080d3010200540288003086a033c0998139007a37c46ea8237059a377401987c1081e44bc061820d043a374c041c0450b3e45ea040c4350006033c03c8237010219740194081819e01e411b85a1000610d40689021250a18dc20780339bc237946f88ddd1baa0e9494f4003819e027401980810006020c2e883a30b4210d417382ef22b2180c2ff92850e120d44079805100ce06cc07e809323fa46a4729810b070a0714439807681fb0e8c11b8645081e0f32079c3a300f2034431b8237081e1912041c0cf000600cc04083a30b42020c069c5cb100e0dec30183bf00f1020e04093b7006602040678003013a0e1407e8083086a03cc06983a921ca3b6207ec0ed0236024a069d0e51da9020e7a383a9075a3cac88a8f5e8103027400180cf09ea0be427582ef06ba21d4040807900d2090411d844506ba027443a80cf0006173c01983a30b4217fc04187091de9020e21a800300660d7404e8875010201e403480cf05de0be4120823b01e616842e783a30bfe24c403c805101261c043df840881030d7404e8875010201a42ce408180660e8c067835d013a21d400185cf0b420be427582ef04820204308823b0cb617fc38486470e85020627a84eb088a033c04e8362806702740678003086a0be409b82ef027200cc079808106ba21d41e3842d048210ac4988951005e01441b182ef05f20904498894f12a60bd4049807b0efe1df43fa915301060b347058e351d16192c1588c9c810713d427584e309e2388c7748e51202e3a82040c0cf0006027401980f3070a020421a8f1b010601e4049805100f61df43fa80d300ce3b6416684311e8d034e275808109c613d427880cf0006027401983851e36020c70a80f3012610d403c805100f61dfc8979125247a1e0c3f1877d0fea16841e18f47059a3b642e881f30e46158c300827705361b9c1678efc810710d406781330272103c08d8105018603b4720821d00a6034c759403389ea13ac041843f010602040678003006603f43418eb30ba205cc04e85a1086a18440bc8f1b06b610542c485850c6d05e679d810101a6014450c40fd8102020c79d81010066027406784350266) (ReplayFast.packedGroup 6 0x1b0a70fc7152489195e32886570b1107fe44a8e1f0e1a0cac09890cd112a1e4415280c70f3a07fc12342a5865a149c2b182a5028d21d638988749cef012414a4e73848e09042eb81c6825f0c64348812e9cdf14348a14c718a2e04cc9a88c710c220302735c6910e92182a733c515062e4e0a304c6610c121a72414c8290935398e23a84f69cbf0c5c6344e598d36060272bc2931ca245dc34e4445888a110c1f1931c8adb39442b6828e9873225461c4e51851e16c41494e4f8d5212b2725c3f509ae1202723c6c90569127e35784690246127a722c5db0db9390613487609c7b062414a4e398a6e4372700c5cb1c0138d6357846907d314941f44e258c9a3892719d1c9002a46fa40cc8191acd38c6179828b044131c638783c1018214dc2e98c709c5f313c1104dd9862a06546ec4e2b8e9a0d42714c5330e8a1d0c32688069c4b194c9c54e2383d607bc0ea90589c3f190c1f2471b8e36359a70dc315115937a67f981e31f79122e24593b11bd1386632c88430bb6227a70ac3a71fbd37761998ddc9c2709a41584e0f9bfe03d472d4e0b92a24a1a704cddb03da37aa703c3dd0891380e27984489c0317343a34dfd811647241124df58a5a10fa0e8c1d11f8d37c678c8f7b03e237fa6e0cdc11ffd37b62e686dc9bcb11dc27b41c58a660d3c0e287449877149419984b5024630ea6eec203048243cc06386431bba1e426f0c19706f51c6e1a4871a9bbb432c1f24c9f868a327a6ecc0b3043d3726288813e83a33ef40e88ff296ef09a45bb904b0e2637226eac3050e39338636b87468e372cdc38d8831129e080c18c8517027e02cc670868b0d3220640c4828f044205dc31589cf0b12374c2074ce1863233826e9c5cb03f9373e22c8bb49b9309a4825833d0e2a1b0a6e2c62705291f0e18a87c3051d37060778fd299c3145c14a813f043a1cc264fc6550c9e22ba64ec3dd083e1f442094c7f8cae00bc1c8934c98fb082c467461787c6193430b4bb7829a2eda638d0dd0ec931be421889f0bb6090a634c18f051d319e1a286550486176c416471b8e3636ca627c72105291c6e38d8830881f0bac179840e9877432c0a34c39a052158a5ecc4dd09da107a449c25b18fd20be0bb88b08e370c54182882f166e20640c4871b029a0a3c5da82691a720ca44494bcd87ca44a43c8482f905e36d25e5c45902cd20be4a78203062a1c5c3888345158e2f2c09990e9115a206441789cf0312437c14a80b30b520e143278636979703b40b3894f122f196448b4bc38e2a081c17f4b77862a065c349829090e7149c4394893910e224c3f1c47d0fc51c6e18a81890e3522b605c88ac96cf065c349829496cb19bc0c0495181ca254238dc28f052a0e6433786190e352c663f383fc95b70cbc0a4439181ce0e42563c13704d6435a53fc1950529298e8339031053e41e250dc0cd065e1f7a50cc1c1265925ae34e829292a70bcc12148418a1a21024a8c0df005d253e12a8cd2926314cc3a1492f84da19b2146c28d0cb924b64e589cf0b1124ae136868722c5245e1a2911e919f0f8c30b48b184d600ba457c31521ae43a41368588915b145409f48078daa201a454c4ed087d227e121889f048d2296874929305fd228e02491d8913f019c0e3487584da0bfa439c0cd02910516091814490cb15bc2b586e0852f1f0c14b485d85fe43a41038588909f0d7c4274859832e088a422c04b071121061bc84169063096c63e482f862a095440c8cd303121e7a416c537068e1d1a413c6550b11206612e8c2e900f1b442c447ff840e0f7a3f3c6c910851f9619190e08fc71de41a547df8a4a05223e8c45b20891f3e18d80b921cd1f160918525028d1b0e2c486c3037a0aca3e1c2f3044d1b2e33892528d871b0c36585888f7f06240fe47a58a5a11123cfc20304411e5e3868796813b1c1404e448589f612123c7c3ab23811e2e2dd92c68f030ec49164777874e484a248c5af09211dc612a8e2a8edf0164970476186824d9a0c0c3170525010602081808ebf015c981426782de099a100c16d04011c8e0b6877087b70d5c1ed46c186ae1dda2b1c5270ac512d619684b4877f0c641df434f8a660d3a15dc50705751a0e03292fa8cff140c9a1465d808649aa325c1d72419191e03188308c8b183432444598a6a1162313c04d2549182e28b93708c0701ac87a45f3809a466a2e0c3450caa06d487945578aae119a2cec2690525161611983e48ac70ccc39b451986321a6c14944f58362475225ac523216912ae29583410e8512461c08515270911f629390cd112a051c151873688b30d0c074814a886b176425583a08823147c29f440f84d60e12204d36b07fb1d7488c43e9a2ce051a1e6c3dd0a26438c31a90ff083a088c2d7804d22821a6c0d043c98a7e0f1e8af873687870cf47e043c18a6e0d1c3a143bf8d221caa1ccc2f305c6062411043858486091c043931886f70c54965829086e30c540c492cb263d0d8e182929c869f194c362873e85770f7422e841c84c3019c8e241ad835a111211dc6350e5d0716326858883871dec0a441ada39201a421f41ab8d8a496a0d3c347247d060e200841109ed05e601b85932085046e02b92a0821714341ee921c81e704dc09c867e81a716a4904409d8e42026e2a88754810740fc0d5408188b61a8201ec29f035900ce347872c8063)) (q (ReplayFast.packedGroup 6 0x3efe18c938b0e61137e26d84de9caf147c1e44de59bca395a711ce231f8a075c0f68fbe9f8b388c7e281d31f9d379613582f704da37928d4c317105e0a4a8d1c515082d46560b89194815702ac017519f84d20d04158519b84d60442594c4ff09fa2ca2500ca0104ae43d250cc0671431465e27f84fd151129168cb8a4504ba094c6554a4594e209445225197943e2f6c12a8c0290bb0c5442e4c0590421202597c4ff09f62cba5e4cbc9180946560b981f4a32709345554a198a66286494a83410e8d16ae2d58380908b16ac42246d186821b447ca519186060c145735187824645ca8bdc7ab028d45ce290937f028d45c64038746a2cf1c44134927a9443114c2268a20852f0c54025829696eb2d745ba437b832e168c1bd5163874215dc23b51558b5a0a528a9c0671c25452e12d8b44946f291c1268a36a28b13fc27e8baaa28713fc6ea51358f8a2982892c4ff09fa354a458c317026643a445882fea1cb09745f24b7596c643945ba510b85d61d1a5a6c5770ad61a7226fc4df087d2d1e1958c9a9407280c5a6825504ba2d1a501ca03141209444ff4b4d96ea094c5a64b5da2162d7412a8a00a217093412d8a02a203148419381c2a1eb2d345b18259141143b65a8845113fd43961278a08a1c3115c0a450cf865e4c2a477c8fd11de4d3c48850cb96c20b045b54cb788a6114465b50c798ae31441b18c54a17711446064d8989fe13f427d8d88a16b14841939380a0b30a4c330896b9ca225aa82ac51d09352f26605830b179130262c185790dc130166048c05253a302a5e6c895219a080c19e8bcc9e870d3c2998f430c5245927a1c72f1e860b843a1504f8a1e45b43964f6183760ada40ccb37103244647b08311207f0cec1a850398caa1b82807c5b10d3d1ede01c87b69e77453c15647b580fa1ed48bd402380463cec2c44f5f836243641e14f4788ce110a6e0cdc1201d3cfe013802101d53cee415802b01d53bb613a82fe9d3f18c4346872a9d1314bc9b04dcf831e07d26dac66904e90aae19582aa915b1a541494819915a3a2440c4873866221ca6d9c33d1dd9367e83f93550e55272e18983351ebd24b61898032915b36d479d892d166e1c6c4568d9f207e272c6888db11a720c047a986ad0fda22542b18dce9397080c9a8860b0b520c7c38781331f160cf44e582ff04e2273c32b48ad9e7624b459b8d9f06361c6c6888db31b620c047a987ef21a2205c28288ad1b21367e4188f3a925b36d459b8d9f207e3cec30586850d1a4d441a48e9f0c5624b42fb81b503f5367e81c8f3b0e363cfc79d90390e36344469c83011dca1fb43f7889521a23d1c38d8d111b6619fc2588d9ea09b0c6c45650498266042a81cd03f1e762cdc19e81b106923a7c6ee90389e7f3cfc6885043873a01b281fc94f1e7540e60a68bb4a06f0c1438f503587da35da814c47502220bdc27b50278bb2461a810c6a90de5406628288169d97031c22147a58a5a3b2c3d24f3b9d12359a3eec0c71e7508ee18e823a855309941918ee50fba0aa26b4c18b1ad1405e18e86850e59401e3218f8a9fff0c7417f4ff588624112014c5ad0c6d008e014802301d53f7e1a085331f6619343a34fc18c5618c44034fbd861e0d427d9c5330b12201c32987469ad302dc10f4d3b8676347e3a883508cd719ac23a82749a270af47724cf3863a18d476c90e299cb347c6798d1319c9347e68f8d131a75347e6b482bf1a3d3e5613882b29f2306c419e8ddc9f1b136c8274f8b83620cf48794f879f0e03fc0808fa69f13405407a8fec9f0f401407d8fec9f031c4c13982fe9efb433444a8bcc825b0c047a94129825a002c0944f738d1e438a7b7c18b03f93dae21892869ec3253c6b340338a1e00ca7afc75306a13d6e0c580b704453d5e13782b49ea70ca47a7c2c506953d2e3f688952645344e15e82c11a2534ee1628d3a9e8f36d425a8da89e6f433444a879107ca031c79b4f4383561ca628987289e7f0af469c4f3b8d52190c8764f378c86092a799c3131db91ca6317868d0e5133861a08ce08e5f144c397872d0c5218bc94d4f2f866a0d42795c5cf0b113c9e2e682b69e4706c48764f1f867a06c478f87b11136158c1f286a90c864d8a78fc791018e3c6e78a83c292a70d0436487510e850a269b484f50e76254a108c21105113c5617984f49e2309bc27a4f0d8d524cba784c75122313c160dd82409e0309bc17f4efd8406439c1108ef98092169c0d04ef5818e3bc632c93409ddb433444a8c3905e62f32774c5a704453b96191834a979b0ccc5e647c586561f123d7c04d25510aae091852505561ebc0a34ee18b461a7a76ec33706a13b66112822100924afa76ad0371daa078c0f08fce9dab077c81b4ecd80920a3a413c64f104d226635688989d971124763c39708cd103e32b840e8c27184c2244ec586320a4a6dfc3191b7d3b0e3a691189d7f09a427a4ebd83220a5275cc02b003a02ea759c5270666051a758c3190d36143c398447d866611f23c8c3330f211436286841f09da124a756c1db1f8d3aa610480a507c13a862d385a305293a7e4188d669d37190c06382448afb15f42ba86e09d3316a431c471b9d121c6a74ac5db0dc13a46104808e9d1705d40b982429d13056c59b4e838a5e1d1a73fc3170ada37220cfc28f1ca2067a73dc5ad0c711a4e13486930d0e) (q (ReplayFast.packedGroup 6 0xebc02c81cb23ba47d477d8f130d4a063c0c48e111d1a49fa708c039109a214c88682b910fa01ec1f380ed01f603d470891c71c7547d690883af00b247d2352c5b10e261c3c80786a50dce11e493f90f9218148461d785bb00b2072c8d6880d0f0e01f401a8e68a3bb072c1d785bb00b248448ee52038e261c4490151dd8b1e16ec8ee926d1d1b1b9c74652038bb61b6a8f6c10125f944562ec84a90db543062c883b506e52b2610e863e90bf17cc026c04d05f60ba486046f98b1a163c7c18f630df23d323c2c5ed10be21ba2e1c057222a3d04215842d1ee239242e182cd01ea1f1c56482b90f09445694f91ed24063dc2860d0c1222a0892165c20d22ae16cc02b85d51ee249d470e93011eb204041655275a2ae17547b8820d00ae03ec1655203886239226a5c6ff1ef534666968d1919da0afc6a551af90763d5242bd1af10ad3cae38a871306ba3caa401c3af00b2200a8ffc71509e60bf427484e11e6a3c741ae90269f5f16cc389870f091e1a743828f9e9de71bb48ff886c9d4b173c0fd4e938e1e1b9c3748f13091e2d32746c9971e31329638787110dce026a4ced21f082525f60248e1d01de10b4724488580ae22124b7c42b1be525b61da9202807b015c1ae87150e261c440b891570b12162c2d8896d12de1b947528f9b0dde00f24b7c7130e2225ba4b6c7130e2225b44b7c6e51ef125b63898711076a3cd4372c4a90dc921261d783b51e3917f617b82f10562072c27484ef03f64a642fe85b50bee172c2e784ad1092265c7cf48499f5e0bc417b82b1109225bc17d82f104861c4476d8f49054225b24b7c2fb05e2090c4b78e8d0546126469b496f8e22129c15087c7101649d4751896d8462329465086ab1951212617d82f104860bdc1588ed31d1e3bfc78782a709324a5241dcf39075237fa2fec17105ee0bc415881fb0b4e4a6438a871309d213bc8ab858906ba12b441d87070e1217f44b6897d1de63d544b783a91d263bec7988499109125be6ed8dd1054212644b7483b89d213bc1ae84ad05ee0bc4158883b12da25f44ce8ef39bf63d441d48f34933b1c444bc82a1054e3a3a4becdd71db60ea476b483b86ba0bdc17882b103960e8c41d89971dee13a4277835d095a1c447cf82a112f325f44b786ab12f1265e38787110aaa1d5241dced31d1e3bfc41d8f1692db13a4277835d095a0bdc17882b10e2225b44cb899d0d6a3c5c779829f1d494a6638987110b9a1c0436e529584623282949cf190dda3e7a943cc8119aa09346b751eb8e2a1c4c0b891570b123c942d8865d1ee9455e38a871302e20d6c2d985888ff3455c76987f91df5455e1ae871509e61c4c17e84e909c205c48f590270b1216d42ea92871e5a3cd43769156a50f16448e785ef0dda3e5a8f5c5ad0b624a142de91eb1ddd4a16445926d1f0508be7a08f25075237aa041c5910b1e3cc202ec05d03ae08bc041527f8b220e9c8ee527b8b7a17ba93ac06309320e52937c3a507da165c8d6800123010a36141828ca4d728ec513825714ed020e2de80829dcb10441fd8ee4a4a30ca427f9250993f1c4464f5171867a45c2933c2c11dc944f61ee913c8f6b08540f087b4a3eb00e40f885bb23ea482a7fec2f505de0ac2437c05703aa01ea42bc5c910dd061e1f9803f10ae3ff2022c045030d498617082e30c060ac292fc5210a82457c2b1525ba4b62a042268a84a4b7114c2288d76878f147c1e35259839242c41409078a4a30c142088e57106a20fc8688779249f3754375834a90ff21fc6ea440f84da103a8fec69123f93d0e3a48f42925b1d4c4964741868a1d02926c4cf07f63d4a925c3e522be133a924c6530a6610fa1efc62907bd491631786970e61490619993229e9f0c047a7523f8e9a458291ec51d0a7d31c618f8c70893f149424f511f8686447a0bcc1e902f13a7e18e8e9e828b0cac0a251cb8dee472a748c0e11d2131f63288c7c9d170be4001861905ce08921c2ce8b070948ee293937ca3d317dc8f44f81826e3e028fcc51f23f214fa91ccb0727122d0a91ac30b0e3948c628f852116b548b69a78ad8a457132c25d83a0a45331949c48c4c9153173445452278a3e148428e8bb2a44b13a4220521f891e0a4a867c0cd219d486e28f8521142d0f26290833307912b6e0668ada9f4703d407880f91f453e8608080ff1f4145ee8bd8540a42717742c4520d989a30ec62e520981fe03e40808fa0a40f052407c8540908b10544224fcb9f920e9c7e5520583de07ac83ad071075241d214bc297070534be8528d2ea40315ac1d051fd86321cc21e3c3c70a8147e69938832a3ef147c9a24027804e006405f4a7182e229c28f9c5170e61478e1948796a3b339dc8df51cd89d213cc21f51c589fe13f461151c185e609a444f4dc9862e37228a5c33317cd43d610e82949c1338240f581ef1e0d353e36e84ac94e305d41104a0189fa13ec6a749ffa1ea27fc12e8a0093ff452c4ff4a0b941642d4538477780b21dda8cdc619000542ee23a919a950713f427d8a82944313f427d825d183122a645484ac943f288485d8a1ea37744cc1c085af05292d2e5a590a516ad46de2d185a7052129ce27d9388946f28dc53951b389fe13ec6ad4d618d5a1ad46b04a4f9482293c1268a7ca3630cd419b9116964713f427d8b22852f013414b4fc58f8a2c22718c3151c61) (ReplayFast.packedGroup 6 0x1a048dc884d03ae17aa03fc1710e261c541ae816b0b1217542da84e909c213cc17e90270f1601fc1d883b50b22001417d82f10e22379c6eb8dfb1be60e6c216824b1b8e08d40eb864b17be2f9c3fa86ab24c905ae03f83b1076a0e8c6f385b10b5a16441a982f105ee10b40c9805100d637446eb8def1bee371c2de842b1be6183411a816b1bf60ac403e416b82d6197c153856904c71f240d741938ad60e8424a842b085a16c42d6859106a637bc6fb8dc71be612a46e88dfb00b61ba432f800f0546376a03fc0fd00fe37aa07ec1710b4e3caa03fc3b300723d641d18f07000a1c4c178870f0e220bdc74e805500163b8c15881d9053e300403e8f7910da1f1c15c807712fa01fc37386eb0d563dd45fc85b109661a7203fc1d90e1e00145ff8bfd1106130c13b8bf7257e19f47ba407d8e261c442ec86e48017490c9c98602800b0bec17882f70bfa07cc00283a300161774301915700fe03f46f583b300fa3d6207ec3a30c060bec17882f7076a0ec403e8de680ff0e8c30182fb05e20bdc6ef8f25076e3c8403ed121095203f2005c00500fa17f40f98de31e820edc1da8f3d07963c72002c07d0bfa07cc0e5800503263bfc7a0800b00fe16c43108f4c80ff002c03f85fd03e601f40c98f4104c63cf477f8005039610a47a485b9239d10a638a8713234e22fc23089988017064c03e85fd000a07cc7a08eff00fe072c214800b0f7e11542f8885305721f4e3658e9688ab1c4c38786e70dde403c7a6400b832601f400285fd01f6385c02480f51c8603b403f81f31e82164401c81cb0346471c13b83e71cda46043fe880122261e1c08b800b12d910a60c9807d000a17f407d8e17009203d472180ed00fe07cc7a085911dfe00e40e585b1031a3d348e386ef07ce10a42f8419380fe098c00285fd03e6072c17b84ef02e20d74035878b0b6206340c984550fa603ec07a8e1d103e39223e9c35d01f603d443888030fa63c0a438c2f709de389c72a881f810e4a32401c6ef0be22134429910d0572197472e86cb80aa25b222ac1710bfa1e2c0c9818d0b6201fc131800503e6072c22a86cb039617f40f9800500fe17741ae80391d3a015403d877f221a47ac73a46cb8d961f4e74780551c22473c2158f0e8d9718843e982b910a6473c2158f9288ab3d6478186211ec501fe22a8263000a01f42fe81f3039605c478e8f211df63c943c585b11e621bbc2f88853057201fc07a8559885a38fa22ac26300fa17f40b885b30f160f2c79e4263800a01f42fe81f3039605c422a85b10f163bfc7a0810104c63c748ab85db1ea21bb497e85f084c705c42fe84550b621e2c03e82631e8a07cc7a080050202072c38a870f0ab20f9c1f7863f043a385a2acc591007221c48c042638bfa07cc03e817108aa16c43c5844b09e6138430c8263082e0f4c81a8f1c84c700142fe807d02e211542d8878b020207cc7a08eff0396455c2da826288ab00142fe81f302e2156436588030bba455c3c5858b0396040440f845500fe0fb415c92731e49207e7c2881e90bf3dd47928f791cea202e32f828c90071b2c30c8559000a01f42fe81f303963bfc4018f408fd300e494046cb8ab2001403e85fd039605c436587e90b661e2c77f8f4d02024bf493647e98d96156400281cb0fd216b47858803a3da4a123f4c6cb0ab2001403e85fd03961c5438781710f163bfc7a68f1d24da00e43c0884d1c2e44348bc83e715923d123c5c7150e260d7490946cb80fa17f40f987150e2605c47a08f6d06ba17743c54559800a01f42fe81f30e2a1c4c0b885b522ae15643658f411eda0d743c5c5ad0b111b2e0e585fd03e600142da915702e2156422587150e26040436585ad0b120d741e989988d973c2c3108f828ab3072c2ac86a59df63c9479881010c431bbc2f885b990a60ae43e945598ab20dbe01c83ed23021fec3f4810108a9001603e85fd03e6072c38a84f30e2613840b88deb1bb6378c1ae85dd00d6455c2c48ddf0b1616b42d8818d03220d4c6f78df70dde17c4426884b09ce443489c86a51be610ac6f3841725020fb4002836f0f161884365867d0b7237fc68286ff1bf51e2e387878b245636623c5c67d0c363112365c4e70d961882352cdeb1bde377c27984e10e1e16dc30686a51bce105c1f68d031b2a19f41b746a5885a4a246e3407d90be17f40f9807d1bd616ec6ed81cb0e221a946ef878b1bce200c4058853111649b46f78df7013a37fa401c07d1ba2217c2fe81f300fa37ac031878c8f1717f40f9807d1bd6164442f85bb03961e2c3c0884d1096370c886917f24de200c2d68dee900716ec38a870f0f1a49bc0008def10fa087440146a58bfa0e2c38a84f30e2613a41ad85b3234e10fc1e5c2e905ee0f2c352485f8bfa07cc03e8deb07160ba417b83a3074e463c6ef8de70d4b217c209407d871617f40f982e905ee1a9403e83a3075a08bc2098f5910bf123c149885e80fb17f40f986a500b23a34406878700fa00d473a4e8d9d1a455c2da925c9d1b17f40f986a500b23c9401c807d0efa3a348bf8059235a17146a58f7880fb072c03e4e8d80b21df48bf8e8d227e3de2746c0592406125435c4e3ba3f601f2401c3e70c7d1a962fe81cb0b760ebc35291570bb638ec401926d0be21bb47d78f9a9c7717f435291570bb60ebc2dd805903963c5c749920e8d4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13400287150e2605c42d3808300863cd42e689210b11020e1c587150e2624642c485cb2399010e2d380050e2a1c4c0b88043000a013401485a70e221b9c61991a50d5a1aac42b8ed68087248404e8c30805300041e580050052041c04d85a70052165c0418043000201340028217047a11e41ba88010f0e46d46f3423d8e261c3c383869c842f138427784931ec611fc613409b8052020c02180010796013400284e109de026c2d88493042e16ec11e83d11ec508f694090f906e5085e7ac8f7507da11fc60c409b805200041e580050136041c7ac409b805200041e580050136041e1f68c1e813716ec0418001009a1c4c387921908f211fc083402980020f2c38a870f013600a47ae41079ec61a743828f688137020c00083cb047a0e4c25f809b042e166c23f81a1020e3db204dc00507de306423f809b1ee912fe2dd8781010608f41c985bb009a085c1e8c47f24310e4e389870f0b621a7437387050e0e3dec3c78f8f000a0474716423d810600041e5804d09c213bc249839309d213cc1c5843f09d213cc002804d071615441e88441217a08f425f8c10847b0014178871105ee08f46158c350d521ad41598bfc8aa312bc60843d18b620e2c002871509e61c4c27482f10e220bdc11e86a907a2247461686ad17f20acc8d3843e87a31aa438a871305e21c4417b86ab0d5e249c60082b3234e473211ec5b10e2a1c3c31b87111eda498c11e439388f216ec90c43738b76482a10bc0051f0604747134107809a0014083811d1bde016401c83730202157a0d0c7150e1e00a2083c5a70e2a1c3c31b8e2081373c4c002891b0e2a1c4c17882f702e2169c2c485d10b9a0acc7778f9b05422fd2041c083000239c40d083cb009a001427084ef08f2124c0838e75013639920d0c00507da0fbc73c811d1c09041e3838711181a308461284af1836498c3558e84813716ec04d87811c09026e2c8804d000a047473c83ed24d2222a041c001079639c404187130e1e026c34e87051d0d026e0008e710716013400287150e260ba438782f702e23a0414985c50342007402485891b9a0f4c70282170b9639f2041c00505d2138438782f709de16b42d88e511cf23a0424983ed1832308c33e8bec8003020c000804d0136041c6ff8f190b7649b4425917f07263ce2083c09b020e37c204dc08307a2154423d86e70dfe3cd404d87771bf511ee38787110ea9026e78b81f11bf5020e1e881071ef2352c1e881071ef23c943898711010615ac36d84951d3a37ac031804d0072382471d408387a2041c7bc80011e0e3c9433780050e2a1c4c17484e105ee13bc0b88293092639d40d0828308fe00745f785891bd6176c0ec8ee28003000408385e31ee9000638880010b2216340414001813621344258853221a45fc15c80011e6237dc1c9c5bb0edd00068bf83d1009a0e4c0008e691bbe016423d40018b620134389870f0bca1a7423c837500021e322f2c7050df63e7a04dc5bb009a1c4c38785e50b620e4c2f786e701361a7423c8f391d0e010c1ba88010f0e37fc02c896c872716c42dd83d1009a1c4c38785e91e2e3bec73286fb00861a7423c83750fee45fc2f592031d1e125403183928bd73b4c0ee8dda8bd307c40ed8dd70b621c4c3878dfb0df61a7425992028bcb013478981ed0bde1b9c04d8f9c8b8b3054607867d17d516e6265809a8b673b8c35482f105ee3c1c15981d905422fea1e8c10707a216e400285c50b6637c461845c58dce0f442dc85c5009a3ce42c885e9109645fc3238ea68b73041c04d804d000a38242658c1087a31aa4083804d1ef6026c2dc86e707a1178e7bd85b98e0a026a2d9c6a9194a4a4a2acc2f70525026e387871101350f4642f8f06820f0f44083416b83b221b2083c107000a169c923804d05f60bc48ac8243182232e41298a80820f041c274838b000a169c9238e02813b17d42c4404d874602740b59133009a1564214883a8ad31c5438786368ab315641d683a91e4115666f383a51bbd01361d1816b2266013404e8de31e3a0ecc79e84559eaa10a62a8842882d7027402683a302d6104c1e58553235e10a6387871105950f2e00284f309c2106408e841685971c243aa416b813a0e8c0028607013a001427084ef02d61ebc917416b85d20bdc456409d813a01341d1800505d20bdc214822e813b01341d1800500fe1ebc209807f05d20bdc90f407f9092378c1d38dde809b05ac03f80fd009a3c9407e81710b661e2c77180050c4e0754165404d80fe0e8c1db809d009a07bc1e5404d88aa455c02686ed1d250136274835d02e2138438a84f305fa16cc81380050c4e01347b344558dce1c4c3888455222a3cd222ac6ed1df50f2e00282e905ee0f2c214c99d0f5d0f2e0028f2107963cc42148ed72486180c14d842b092a12a47968f350b6e17ac32f86ba885316f42158f2d0bd6212c3fa875f0ab10f2e1ae838b000a1c5427982fd09d20bc427082f702e216c43c5902723fe0acc77d8ed705422ff43828f38813b01fc1c583a30e2216341e58f210107020c794809d1e710f2e209848f0df1064e1508bfc82d701fc07e83a3000a37ac6ef87af082605ac2f2858f0bc637dc34a8c3082d705c403f8ddf0b661e2c6eb84e906ba138438a84f305fa409c6fd80fd1bd60e8c209847922ae16d400287af04ee123c6fb86e90cbe) (ReplayFast.packedGroup 6 0x26c22f1c1330a2a43722e2c4fd11b1170e3888e388b7b19e486d458b8b1641d47e745b9815e10622dbc2690b2d166e86a89328abf0ca42af4599863e04fa2cbc6911d89163613483411c8d162e7e583af076a41b22b4c35b06c21a6c28784928abf0c047a58f528ab31d6c40c42ab84ca0afc35782aa8aa31c3c099851721b9153e84c847f2045152645a895504aa260a1f7c8d911d215fc2b8801d06b600ac061863f11a24d3c30f8891213240243f583ef099d142e1948e5689e70c3481f44e1906a434433f44bf82b2239222ac4510a810f468af853a8797009400e91bd00f10f16099850b01390e4e4d9934f12890426084807886f326ac30f893c86ef0cdc8c64375866e43ca06ac8690f2603521b9c521065645ea1b7c9a30cea26b211ec529109d08c61da8e14842f0edc7ea41a182da05bc16f4187914e251c12a89668237132c4cc40db86ba0d7c29a80db0881041626089a281fb15242a790dc813b1c4429590dc810716643da407b8c221854123405d8ad615d431d405380aa00dc884404d8d36167201ec03d16a900fe37787b8807b179c5dd40399b6230bc2f38d7880531c6c512400b85ee4c6a002c4511b25000601484cb000200a400580050f5e13cc17e82e909d21384387803906f2379201cc0010faa00a617480010826123c00285590f5d002e00084b90966104a000c171000200e43c5858b007a03f4014800b009a00fc1b78f24807f00f4014800b009a00fc3f488010f0e07bc987403f801605c400080390f1616c407e8029009a07bc3524039807a000407e80290016013401c858d007e3b5c02e80571c7e225c21d8f2c807f002c01e804d0052000407e80390fd2443442681ef0ff100e67928ee30072165c1f6810106ee460201ec00101fa00a4005804d007a3ca47b680390b2200fc77381dd0b7a04043c2403f807a05c4389871500020d740418f7f0baa16242d88f8300523ca401c800b009a001485e803f1c9a0404029807b0efe443432e8e78810700f400080290016001417d82f10c86020c77383f1007e091c08080dd144d020e01e8f29000203f47b6859100520134371403f800203f4014800b08960f2c0f781a11ed90006014800b08960f2c000804d000a3c7401f8f4107a6020c7a2811d1c2e0fbc0f78c0c8107000478e803f1e82002c225802907a60f2c026800507da30340f88efe807f00a40008f1d0072002c02680050b4e00f47a2859707da46043fd885b007e083491b8f4911121c247aa403f80023c74005803d1e8a0fb40148039009a165c8c087f70fea169c00287150e2605c495c801d0b1217342e88f511db605ac77f40298016112c1e5800102e200a42d380fd1e3a00f47a283ed239a1c5438985cb13561622014c00b08960f2c01481a11bdd00f6005844b07960682014c00b1bbe0fb422583cb000a382460f400b8002002c0148deb01fa378a014c00b0052000401e8f410002115201ec0fd001600a4026800505f60bc401e80830b863b8a01ec0fd03aa0274771400b820a00a4005800112de378a005c0290016000477f81f11eaa013400285b91821002e0828029007e163421583c50bc2013400282f105ee3c3c0f8811b00160ac47518eeb17e60a8c01e411b8bba176477588851f2d041601482170b6e00fc2c6804d000a0bec17881051bbe07bc2f6884b0fea046c0418ed6823708c408d4105805200fc026858d030e085c2f080051c12473c4259139020a08f4115823107e2383211ec5b70c8a00fa082c04d0bc238248e7884b227200a410b85b7007e183400281050c9208ac11883f11bad0416002804d005200fc8e780390c86085c42982b9020a289c07a884b227216dc30682fb05e219242169121046208f2082c2fb05e203b4082886f00f6091c029823d87e238da10bc001009a3c7410b91cf10a60ae43e98de2842f00040f68efe807f000410b8f1d1e8a378c002811d1c2e00fc11e8f410b5a013438981ef01f60dcc8e78f4903420dd41f38edb10fa0dde8ce886e86eb479c22d891886e7001408e8e17009a4e9a11ec005023a385c2d6804d0e2a1c3c2b483e71cf608346f1823d1db6116c8ac423d81f6075402b886f0efe1df43c487f506ee0b3472184311e91085e02680050e2a1c4c0b8835d01fa085c7928f6d023a16b470e878b0b1200fc77185b50baa3dc41188deb03aa03ec02b92d4842f001417d82f1042e020c083c1d7020d085e0268005078a304204ec00501370bec1788083a2420fc2014c0011e7a03f47ac8f0303da020c7b180291e4201342f8884d221a1974738408380023cf407e8f5906ba3c8438a84f30e260bf427484e102e216c43c590270b1216d47b38edf0b223c0c0ed8ef31bcd00a63778f02800300041c591cd01060004014838b000a13cc2748441217a3b7c0e98f028107020c014800107960e2c002871509e61c4c274871102e2026c04e85a70b96162400e92b90ad2196c22090bd01d2085c77381d31e15085e178871107da26cc6ee88fc813b020c002821707da0fbc04e8f6d023a387210bc00107960e2c02683d31aed0276000809b071613cc27484410052001485e809d020f07bc6eb409d83ae00a2041c08301370e2c00091cc8107020c00290bd1dae00a40ea8dde810700041c5804389e64892014c029000a00040268c1107160f4a014c0290002)) (q (ReplayFast.packedGroup 6 0x56c01688e5078a273c2fa81330e2215c42c186e5027a06a429986590bc643742a885110d3a056423384cf0a9220cc41a90cd21a212e40d7867f030e060413482eb18121d0a0d7c9110df2231a0d4c02d02bf10c40d3413d805a23941e286e5027a0d6c84886c9078a273c2fa81330e2215fc2b885830a6618fc86e8551015a144434e8637200a42c485683f306de26c209ec02d11ca0f144e785f50dca0d6c84885870ae2160c2e18c710a221a74858813d01b6152423f901e827b1964016413b86763ef204ec509013903f6016855301fa15342e140fd8a560d7c1ae8441004a18fc081854d00f20272016c13b005a03f409e85790afe196c09d85351212277c321835d06be057c22085292496273a09ec8e50afe15e409d835f06ba04f40af84410a52273c016835b208e106432d85351212277c1998643015e18848fc84fb098226e20afc02d027615e42bf865b0ae20d7c1ad843d01ba1a948d185510c7104f609d802d01fb1b24472402d8af215fc32d813b06ba0d7c01685290882037409e84c709920f2c4cc89ab117e113c217899701f904f62bc8571027a0e8c26485fe827b04f42628998827b15c42bc84c70bfd01964bc86ad0d5e2722021c001044100b609e813b0af215fc32d8643005a0b2c4e785e50a6a010c32584cf10661ddc44a839300bf0cdc7de40438a6a0d741af80dd0882146c4e7804300bd00b609e89cf0bca15e42bf865b027614d4321835d06be00b432580dd0882146c02f815f119623ac19991f880bf273c2f2842880870cdc1a8815f061e0fba016c22f027a15fc2bc865b027608ac1ae81af0dce017c3ac86ff0e0a00b40219061214e426c83b85c900ca45bc15082631019010e115835d06b608640eb9085213a41cc82f85910542076c93d9199035100b62bc857f0cb60cdc09e89cf0bca15c431b813b0a6a190c1ae802d004a00741af8583047e08e4220804309d6146c29d8777061e088417f92ab03123d7c13a41d783ae0d6c832905720ba418c32f828d2035017e373835d06b6424484f90a90b22017c1c6906680bf16ec11f901500be488a1c6c35d213e075e11581d6835f08bc09e857f0af2196c09d835d0eaa427c85485bb13ae06bc23190b283af075c06841af86ba427c115857906be160c36d86dd092a14b414d838d088240c4406823f00c61f240d7906688c71bb483c422f939e1134117813b0be110be1ae835b2122427c1d390a8845f0e8c09d85790ae20d741ad85ff0e12424484f83a91fd904f62bc857f0cb604ec321822f0a3614a409e842f08c6273c22685350be21c1c38484290c161712226c44d1355118e2bc822f0a5210bc09e83a3027615c41ad875b0bfe17c4230d37526e510be09e83a30afe15e41178529139e04ec32d85711e661d4c2ff81610c9617c209ec57f0af208bc29489cf0a36196c09d85350c8610bc0ad8161027910be4e7842f02361d6a217cf33085213f427d8105132910a629f8833112a0e4e4ef91f907ca1e22188c319269508be38785790afe196c09d85350c860d741af84410aa203741e590dd0a12273c09ec64b139e0e4c0b3413b8aa6118c217822f02760e8c23385e3139e112c321835d06be133c419889511d6147c91d873906423dac465413b845e118c217813b08ce178c46b413b845e15fc2bc842f0cb6190c22d813d08b6273c225857f0ae2133c214863711ca04cc0a8831121ba1ddc09d90e68853273c2a8839382aa1974475413d845e273c231842f089615e42bf865b0c86133c4198835112a434409e855102ce0d0c7b5413d939e1914225857f0ae218dc23087850266437409d813d21ce0e4c1bc851f0e720b4c38f422f939e118c217844b0afe190c2b8870f05d20bec000822f0eb21e043af86450c6e1e1a117c9cf06ba0d6c3c7842900fe273c3c78429045e1d7c233422f8002112c22d8e0903fa08bc466478f8e1e15fc2b8815b0f02235c22d86370ede0fba3c0c35d1eaa0d6c41d422f8e1e15fc2b886370f0101fe03f822e88c710bc32184628f130ca447d446388be118c2258161139e1e24322c6450e1e17923c4c9df139e133c419835d06be1e5c91d832902a623ea230c8d708c22f2a3c3cf8f0f0a08841bc47859326478c4f247818bca05443b787770a821df628f852112291dde4198835112a434447783e5072627923b7c00105f60ba4110475f88b6266237cc9c71436258a372c9cf0bea1cf42a8875c8dc70c4c71546c986be0d6c28a80b908311aee82681668a6b0d741af853501d21102352c57f0ae20d7c1ad8eb90832106c340c5130c7119762e287970666232a325c8bf08a226aa2dcc5150b71191e1ae83610959191627c85c50266437230ac44b0c7d17d625f84cb098612ec38885390a6618842fa863f08ce178c31388dd0a3a185429e462789f6236a30ac7110a66178c41990cd0c4e1f1430a889c8c7f14cc1ae802506be00ac8c4843e8c4f1c442f188ca8c2b20cc86685330c2a286c47b895304aa23ea30ac6150dfe1b2488c894a8c2b210c4ad45f5899618840d385f50c4e10c430a462781821bfc4164621917e114c4cc4615933217c61ae835b0be242341d385fd875e3f5a2fac7090e020f022f8c35d06b64214118909a8bdf14f440a88388bd714cc2f143fb87f60d2a2f4c7110c32000c3d445c3826a170a2f2c4ff09fa) (q (ReplayFast.packedGroup 6 0x1c5417b84ef00ee1c1c7ce92e50f661fd40b58ef702e617448f481c680ef3c641ad803f00a6000417482f705960a4467482a31d4d014e78c86e700a609fc7cf86eb05963e72029c6e71e32000438982e90e1e1c4417b8f7b0dde4a4c7ce86dd0ad6098a01fcdff01ee3dec03b817300a63d543c580011d9e3c6401b81e5053600fc7ce85af1e720ed42d48f8f1d4e015404140f780a63d5402882f105ee188a029c00900ee05cc78c80011d9e1c5417d871305d20bdc0298f7b0ba216242d185a50b4246dc7ce883b1f1e088414082151885014e78c80011d9e37fc0f28037075e164c75380530efe44bc10c818480ef0bc417b82b080a30bc417b80510562014478c80011d9e37fc0f280370e2a1c4c27482f100ce06dc03581bf0376396c0a58f55105601dc7bd83af0b762f6c3cc8b4e80ef3c640008ecf1bfe079417482f70b4616948db8f9d10760a045f540519e3200047678dff03ca1c5438984e909de01440358f551d4e01dc7cf84ad054612645fc8d29037220ec1d7882b0b4a3dea03bc06b1eaa37fc0008ecf0e261c442ed86dd0e021b9c0bc8f7a80a301447cf807700fb01f47aa40779dee3c640008ecf1bfe07942e480770f8e03da03bcef70b9201447cf8f1900023b3c6ff81e5006e44c403b8f9d25ca1ecc3fa80f7a5823a9a03bc70f0e221bec304922104fe11e479c90c11ef5014678c80011d9e37fc0f280371dee014425387c1225e4b947ce87c705720a84753805300ee05a47aa839d01ed05a6910883a81ef3a9c77b805100023b3c01b816905f613a417880691cb6052c07b8f6908563e64125823512922dcc650811f01921da2165c0010e260ba438782f705950d6e0008ecf0e261c3c13b82811f3a1c1c77042cb851e3b8213fc7130e2237b2131c28f23ad08660008ecf04fe3a1a0f4c009044a0884043912683530194110413d80120cf4101826920962b1c09c8e8b1d9a00bc8a98f0481770cec74140ab85e60b9414740a1801202840554079801216b48f34065801203cc03c402580121b4441340098596242405d89cf00120b2c13183270a4212fc30a84cf106643340a480c70432002601280090d5207a2004c0650012277a08dc301057a3b92032c02504c6277c19480bb139e0b2c1ae83610966240427d8e570d5204f2016c30124990096016802513be02ec4e782cb04c6019448689050abe494447989110ad21332032c9df00ca00262ad80c713be02ec4e7826305961df49a2889b0fd600241ae84cf0896110a032c9c1004a01942bc85830db6277c355811b11860564473411b805a00944cd826313be02ec4e7800908a6133c41990cd0f2221cc063895d1e460974491402d805a1ec444d81a8805b046c1ad802d13be00241ae8791018e116c221435b8176273c27d82cb09822402016c0bb005a273a08dc0bb139e0b2c3be811b089615044198895035312e44e082630176273c4ef802505961df414689d68237009413189df065202ec4e782cb0972395c08d90b5121a1aac482411b80120d7476540db89f614fa012c025023502763488294804b06a426184bb04c6277c19480bb139e0b2c3be835f004a133c41990cd112a052404e80db06b625dc5e6823312b50d6e13189df0176273c44a91f70d6a056446e40db84c602ec4e789df098606a425d835f004a133c419889523ee0dbc35a89c0804b0e8c05d89cf04c600241ae844b01b60094313835a86df277c13180bb139e133c419889523ee1aa449e8977049a095c15b895b036224821afc2cb121106a6165890904c602ec4e789df074618842678833219a0ca4165877d00120d740a480c7117e0d7c7a380bb059606a435d435f927a096c131435b8886031c85a401390c6004a01dc5bf09ae183c24184810c92043432f886124a61d8c2ca803b07ed0cb6133879c85970534472428d8d564d12131c1a9131d08fe3ad881c847b42d411991f884730d043a2421980120d741af8218845f1d4c11d42198a66112210bc335228d07a6296864683b702b410f41d78a3e11520e7c3d12149061e3a69168827b14b4256410589fe48d207ec1d1039e07a483440db889a2662067c7730e3d010e17d804281870eac10b40bb8012154c11e406580ca25e44f086b5138502761f287390a462412016c4fd09f60412015c32d0f2d00767ee81db1fc9002604e802d0e22002429b802a801300b404e800908961854012801d1195027601680fd0012273c299864b06be0d742258441018e191406d8161121242d44c7402b8bc62392012c35f06b616e200ec02d01fa273c004844b0e220d7429986590d42178c06388d5065e4c2c27c90dd23364e32004c00903ae04f4016801d06be0d6c0158025078a027406780bb01861194938409d8a120274173910e804b2394016800903ae04f438885eb00490426084818721721bac83e41878dd21bbc8414109a102430c37690b6804b4d4409989cf0e22061c3d493510bea15c42c1835b0a221a7485f854f137100260eb81a9027a00b439e80090a961b9447240098e22009400e802b21ba04cc08480c3001104260998025003a0d7c1ad802b083e105c08480ba83af00b409e81d70bd1076e1d38ff283af15fc2b886810c7506be19d86e2819f1c44295854d0afe15c431c835f06b6437420f8187019d06a60ad88e4830f0de44ed413d91ca) (ReplayFast.packedGroup 6 0x80c43a85a9028e435c0148539030a2b1c07b80b705ee1a7431b857523821efc26092ee85ef16a419b830d06a21c8438186370f7e15d48e04185843a0a542d4872103261c143aa407b848e027c120402985420cdc1868351005201ec10e8c4e80f70cdc18680290542051c82590d7040643241cc8e310e620124871851702c201ea014c2a1066e051c86b830d21d2080c0148103a192065c024800880f746fc00f8e7280530a8419b8203061a21d40a38ac706a2087414a85a900f602c405b862d01ee061404f85cb1ba63b542aa802880f70a8410e82950b520cdc0a38203158e18dc308807b01ee040c05982f702ca1c6a17bc16513e90a860a3904b066e435c101830d21be087c0ca82f70542038473942f7861a080c10f8337028e4aec2d6887521d208548e1806706e901ae034806b0481051e18682f700020a3a00fc01f002a02f2040c52d072e0202074c457028d02be10583de812f117c8224013812e004c0ad8d2112e6095412d825d1946314c5fd831b015e2e441fb904d1a6102be101821f03163a440748343048e01e47c08360815b114c26740138026057469c815b1a4213fc27e8d431a6202bc1c98a688027056c690801318a6096c04bc15914d1004e0ad8d21029a2e44193815d1a7202b48268a691a6209542288ca32202025c0638d450026190c3cb43f782ba34e427e8451194614840ad8d21064e15048808833018e3bc444a8d450e72190c00943f386ca0eea1f7c65923850f4602887428797147406d43c58da61b3c02143bd8a422b6a1d3c31f0a2e4e0a05cc3dd063e145c31a90e301721f4424890fe8727095412d8ca318a60e4631a87ce871b147c1c4c4fb0ee619fa1b7c6c70d0a0d741b74079840601e21c2c203223a01e612090e700f2087a047c203014603840474097840619641a28711048e039c07083850e220d141018659048e039c0708389018e4cfc534911f17224464673838d209a204c8688d31012e34e43a5874f1a8640646a0438d864e1eb43f78149126614841628d390e9e35021c4c30119ce2c0c1c2cdd9053d035606a864886f312641de40139946470c6908203048e0d0c5c880f9019603d429384fd0a8220cc44a85630d5243342a188351042204c194879701da0f9c29c81310e1a25d44b8809706f234dc08f828d092e350440d8013098634d21bcd37b0f4a108c7f640978a420d2422884fd0a7203b41f38541220220cc06380cd04b603c444a8ca318a63bc46a2875b07ca158c04b86430d5234dc9bd87a5072e0f5469583f509620d9469a409788a2149427e8541106643346908327028e047c88080cd0196032441a88211026225429c813112ea25c4386873307ca158c3ac875b0b7e1ac424b881b07ae004c3248d3510c2494c3b1809706da2c0c1fb831f0c3245aa1b7c52f0e7d0d8601781cd100900ee28b93510c16099c243401387b20f5c359803b0c920dac009435f8cee0b1443f435d8ca61934021429d8e5a136c271874321d203ca04dc57504d215dc2b5809a84cf0c7480b8e9f221e18ac02140518ba6443c3088050821f043c14e82670f4204aa1adc52122f50bee33086f70dc10ba60258845071216bc39840098012103a166c00922e10b2e00491a88573002442e42b380123efa150c009105d0a7e00488b0850f0024827428180123d0a13fc0091f81098e0048fb2849700247ef423580121cba10cc0090d2508560048656842700244134205801238920f3c0090889071600481c483cb002470541e3801238a20e6c009072106fe00489508357002463f41938012327a0c2c009115d05e600488a482d700245bb41698012201a07bc009070903ce00481aa819f0024079409f8012479a04dc0090d85020e004938a80ff002404f407d80124ca203bc0090409016600491a680af00248b6405180121d92021c0090b1100be004802e807f13fc28f80ce806f00fc4cb8051007e000417b82e90e0a0a4401b85e11c122fc4382804280a300dc2f0800103f900de01b803f0e12265a021c00100863abc76482831cc1010e8c58281050e399201bc03f00023b0478381df05d20bdc6f581fd006e01641488f7505024b945f587b30fea01440218f2500fe0ecc04d8f58808700047608043178a0854109807680a337ac0008ec11e0e077c38a87111dc6015c25382cd1ef23dc404185d31e8201443414059800207f46f58ec11e0e077c02c81691eb203dc608405980023b046f58f0703be3d040b5805900fa3c943db8e7482d300040fe8deb05e20bdc0b4809b01060aca0b4c00103fa37ac92180831dc605a47bc416b80fa01fa0b4c00103fa37ac0d285b281ef0ecc03e8f2481073b8c0008ec1006e3c1c0f2871305e21c4417b85d91d3a0ac414f86dd0dce1bdc3dc8f7480fb000438982e90e1e0bdc2d7828f0e0a1a7a03bce1d046e3db2029c1e3039a3b8a021c00105f60ba410f823700850146115865a807f37fc01f805300ee3dec028807d000205e4767405180023b3c03b8f7b007e014c6ff808300a205e47aa408380ee3e7c7bd8f1900023b3c6ff8ef702d61f0489781e71d0d01467cf808300a21774915408380ee3dec01f80531bfe000476781791eaa020c0fe92428107014c78c80011d9e37fc0f28ef703f2064a03bc03f00ee4a647cf4077801200fc0288f1900023b3c6ff81e5006e)))) (q (q (ReplayFast.packedGroup 6 0x53429e88f9106604c426c41258a3a159c008800d06b215842ae856506aa0c142c0825b06c20b5c4198835104a434482a849d22861c7c12a86eb054604943d087a30f4e139c431887b0c4a1adc228864923c50b6e46289af0af6274427e851d08a20d4c1ac835506ae163c29e8833106a2094409905507ea1aa404c8941063604fc288814d13760b6c487458f8af6274427e851d08a20d4c1ab85828a0b15ec27f8505134d14062bd858f136a14044d3458f89f613f44d045818e160b622bac1590aea160428e858f0b122314826894102b6096c4c8458fa09a056c2c8814d0b1e23e22c8c14d1141163e12d88ec85b713ec098851d05b61c344f1853f106643341de884312c10b6e27d82da8b1304c41ab83590e1613fc3e5883506c116062bd88b90af6056c826898704b624e22bac15b0aea15e62bd89cc8aeb26342ba85890a3a0d4c1ac89b713ba13ec2c080db13aa20d43a488210af2182a2c4c51d0e1a26dc27d82d90b0b05344834575a09a130c2c285751182096c49f4585917a41342c2825b128516162998255073e25622c0c51d06a60d6427d80db0b020b5c41a86eb18090b6e28e858485b30d641ab813110350b5e1ac83570a7e0b6c41982d905ae13621fbc4ff07ee205a16dc35906ae05c416d82dd1035161e3ac881885d30c7c28b82e9020d16161ac83571035160e04885ef07e916061ac835520aa441c1e5415182a2240a2bfc69b21c515ee0ae88e287070e0c1c080152401140e4ea89b70a0627622bac3290ae915e633784808aeb0d641aa85230d5620a49914573860a24ca281c35306b219d4281882306c50fa6357832b02460fa22b8c305064e493a2b4c30d2355154686891428437372418b8e7f04360a3a05fc21b017d076683e8ff303b241a22a7c33d03623c54121454b8a9642541d490a28a970ed41d7908a870b0e145564445a19a2254222439f87ba0c7c24383a70266143c38784f708de08540578471008607347548e07073e00ba25fc58f097d101e20385aa8a930cf49b2450989fa075a230c2eb21d51176294845d1d750fee3088612806300c428442418062090203fc03100fd061e0188186878b00c41fd40a1806202821aec03106b90dbe01883c480a300c402842678062099a01dc03100750b36018836e80f300c403c409b8062026a09ec031027907a601881e8804b00c4012400980620022159c03105990abe01882b2850f00c4143428180620a0213fc03104fd098e0188262849700c41254235806208d210cc031043108560188214842700c41094205806208120f3c03103cd071601881c483cb00c40f241e38062078a0e6c031039906fe01881be82d700c40b54169806205a2079c03101e5020e018808280fb00c403e4147806220f202bc03100ad010e0188042805f00c40174053855e1cb2018c0531316051c12b803083a34dcc23090a9076a3fb207ec0fd03a240f40ee90528a6f13fc29ad11b0cfd10a61a284288a57225499a85628a4f06343cf451b8366039c12245098ea60c4c11a44f1a6564d7c39f446f88de44f2275c31f23e513a608682a302550e1655e867f156901fe09b807f1d15090619e8203048206ec387831d070a01fc09b8f00870b0c74387833d04063a2c8a68384898b0b140b844bf83e24c42154c30105510f7e19583de851b147c14644b183e21b2a118c3b10461129e00092ac809b0c6402644878a264912022c59f008911fe0098b0288f318b43ff42a9857a0aa2232c3170ad9086619e821883cf14b40f34463868a386214bc5ab052d115e17591c084c70d04131401b803636fa0d5c57b03550dee2d0837a882b039482141e38682078a1becacf0492056451340a188be042c9458139026e0e74050802f06fa45f21fdc52f22ba02bc1e241878a5e0c4c19d818687a3114c60841878e9a0f440c343e78e1e4122124c4fd0492307a019c74900650bde6d987ec849309240ad8ace8493076c8268ace83b7301c12d8bd082e713fc0b98a2b238a2b4c0ad8c0b209a096c5ea417786761d441244175895e0bda0b9c4ff02b22b4a0b8c3fb0a7d00c6018805382b62382018c03100a6262a068c70f1ffd014e4ab8251028d00c60ed898b045624ec2c0857302e605d40b8837502ee0c3c1bb870f0ede00dc10f83a30c6e0f9c20a843b0062132c029403182e605c422b80d11d5600c476b44579d6a00c478e41db83b624ea226c34505fd076e0a3825d117605d40b888e10636076a222c5850f21110637d873e887b0e842214177866e05da217c0cd220110a6295874480a70c3c0e5817306ea0cdc53881772506014a211c2bd083f0c143f2871c882f13fc18282c50b36205a207c4ff22860fde882923c87bf048c71a43998f223a6c1f24393a1a24d721b0c4ff0a7d0d0e28f873885ef00dc08542a18e22042a083c5170b31014e0b98171020e014c760417782ea05dc1878a7123360bfa0a3d195123d040e3ad910e819f1b5c4214079867a080c123813306360bfc137827100f2028c059802e80d73e8c7d08fa901f63fe2014c0291d16051c19b8ac704060c3417a8ecd01ee0d44149828f03122204067806b02e204f42458659239604cc27584f1026a040a0c2c4eb09e212b2081cad515522b1461d84ad159900a60a3833704060c3487490d70542040c19b830d06a20a8410e82950e42) (ReplayFast.packedGroup 6 0x4472323c14d1739182627d86088c8b09bc06845718ae2003a31fc0a3005d189e27f84fd1b3915d607c87910ab61eb43d890d11136450c81b867f07ca197c33d860d246e267c2df85748c4b14848f18541220220cc41a883f019643443bc800f912a158c8668543228640dc2b9865f0b2a11f400745eb9b1232d46468caf0bd632b2016d25117562e34228802c8c471d6c305462199ee33c45398cde8c3735d46c493891a49185641a90d1206e450c12a86190cde280c1b88b708c270bac9ad461189f613f45d2460989fa362a2fac3050cfe1c745c5866f04ba38f45ab453589fe43b429a8b528be309545b845ef84aa2e022f6c25516f517ae33f910503ad17a625c8466842f1b5c10b45e58972496a2f1c2bf2041178618d933c8b8b49dc7b081e88b831604599459b815638ba2c0c15b05f508d628b82348af306c47ca42fb9666057417d44e780420e82079ce9f01e5122627d84fd1b050bee17d8da888e314cc1a381350e1e122489e80b708e2079220fc0b3005d0bee17d8b32848f073412342fb952a166c17d813309ce06943878a95029a0e446af8daf176236342bc8509106622542b1841f209614142c0441f9b1a142441f87791762357c6878301083e0d2c7c882bd1a6d141628b869123fa43d408344e796662a5427385050b3508d61338345063e04cc3878e6b0e9208d430593510d0a1a3402e821302f21e6c13a8027020d08d618f87490c161ca411a86850b81116e22d90508b8706c48cf44e7952a166c6af81a5029a0bec1c88bb11b1a13f427342678e923a7c13390170b83084c362874088b7381c22d8434895f1d2425745b986ba06b22d9c6310c56010a282d04d0a0906960d28dac8b3f35946b08d1c8b37167c63d45819b5e36ac69b41a5834a0574599441f8b02357a17dc59b15290696599815b0b6606940b342cb855a19a474a41a58b662a542cd859f18f6357c182825d1b522ec461484ff064e14840d28daf083e3e44687847f05530af40b841a5811e0d142e08ef11632196488c884301ce11fc17d90f30eba1aa437e81a51ede0aa41658d0e8b670534599459f84b6357a2cdccd104aa357a22ac3bd219a20cc29084fd08a91666319869c8b271c441ee8591908614cc33384f68acb15742b2458f83e23ab22c4c30b09e91616290877b0779160e32488630acd160612e8c288af71c4c8a6457986520c9c5d9457590b6159a003c0070ed9003e003800e8acf001c3e64565800e1f5a2b0c00724a5157600387688a23001c3b1450588a236321c7c00706160ccc27f85410f2e20cc41a889521a2158c91a871f0cbe16fc2ca861b071d0a260d882888a0736cc41941c58a660712280c7491d3e0712244c51321c60f7431a84f70cc62f6482284890b5e450400c8476838b1d0c35f81c4845308ec11490e289eb4a7488280da89cf3bd488044af869e099a148c197052112764198360854b0ccc3868131219a2254152879c88bf0c14855854524cd107e18d81890f3e080c6ec90df052a0a3c175826b04da16a46ee809f01ed0f9e416843b034d0e0637683b886b30c7411d83810b5616bc395435788be41421aac66f0b390d4e239892e85b318c439842d787c618ac43542cd8eba2062150c533083d08de22d8840816b1c3c099851707ba13dc23a839d020e029405a802e80a31cec02841518b46168427541258a4213fc1939206800f0544003857911c60494386813302b605344c288f90a0a13f427d897f02ea26020a8c579000e1c344718125029a05640a88237120622dc28284fd134a413412d8936846f12cc38688ff0a0a22cc280904d04b624d20a8c51f0e1a13ec16c890682170e749bd401188da1444257869b1d62372411b8492801b10e425640078af205444ea800709f626dc00384fd13520b34471800702a2049408583e709f613f409989e3135e0a844dd400791c6056c4c682cd11c60d4c1aa800705ae14842c2400791c60b040ac80071c8222aa003c27711c605340038e4111e9001e0928011001a001c1ac83570262148419390b522e6206c09587a1227603d408b8dca86ab0d5416082c912f62494134814d02b2244c46484f5216a03344b2435585ae14841aa435386a60b5c2908907029a238a1a9c2c512d10b3609289be8217042c4df414f864605c2085c579093a15e41a9814f021605340ad88f88217042c0a6890a821715e409982cd02160b0427386d70682451c0a688f089cf053447a410b8e221c5c27387f30fd6133c2288503021626a2273c305069214bc38b926706960c8427386d712e9139e2bd841f8eba1d0a166c4ff0ace15842ae867706be0b1440b841f0d7a223444888110eea1fac42886f5099e097422985ec82a3238c092857b059a139c2b2857502a226f40bb898682a31c2c27f8581130a14140a8458182ee26322bac9c502ee26422b2c9d90af615942ba8159117115d61a9814f920e053c45e4565937e1b1c421825512b1139e09288e3059a139c4f1450586b20d5c09885211035139e2bd89d3093b0d4c1aac14d12250b361aa89dd137e182c166935086ab1d244ee42cd8b520b32050c0dd01410d4e290858885b70d1c062412591c615e42ba89a90aea056445e851d024a114427e835306ae160c083412585b614140ad85790a3a04942c08590824b1474282870b024a25fc228835906ae)) (q (ReplayFast.packedGroup 6 0x16c007842f0aa2468432090251fee4204086803509d21e848f2913b0f06045c1638adc801f22541f28a79001e2a8a2a8d2bd04d20adc2f083f126f5152e2118aa28a570c6c85d865e893b29f45538aa506c62a4a217d38914c24944536442394b619fc54743f5954619f452d43f3818e00448269197096605341f0d21b0a7e20cc41a90cd21a20eec85a879114f90eee5078a0914260d8c50a43b98666142c50443818c6618b4021407780ee00ba164ca43025a292a15cc4ff09f62a4214bc58f03b107c64b5905908e612b20ebc2690db20ae2085c31b09220a5a047d08d046217f4842401d8a96007203bc07707c101b62d984ea805b12b4354850a802300b470d810b00da13fc27e860900223672036c4b3021635cc0a6802d1c36042c0eb806d03e2023c1dc9101019a0b22047c5051c7a19bc04785212202150406688350aa233720f8c06d005a042c0f883808773114412a8cc687030954164c25d17cd07c629c81890bc238f40f891ef1d4207f20f8c1891c7a1d6c9a8862b03fa020c2e8933880db12ec036408f88a2365a036c02d029a042c0eb85210a7e00b485d82a9029a14e470d810b03ae0c9c2908833107e43343bc8149018e01b43ab81f121760aa429c84b9011e287c22982c91b0107c612e8573186d023e85d82a9097246ec23386071fda41e40e890a903e2305a036c08f217604cc3878623020e1a2c34c904b01660854017839d26f6391403641d7974617bc5d190bb055209745ad410b805a386c08584b3140200b470d810b09fa13ec0eb8255197d075e0168e1b021642ec1548a20821712cc25d802d0216191c199851f0a7e4c2c72b91f91066031c06686a90c86433444a81d7196642949bd8c9b04d214ac2f083f083af42ec15483b8821712ec085413f84aa3302085c1d7005a14e470d83bb07e61d5c208831b092a20cc41a8839107e042c866889521a2203c3bc813f077a1e442b183e509ba136c06380cb0d5215c432184ad1f1a336c6668cc509720e2c2258cbd1b820d941c043f383ae00b470d810702161794267410b814642ec059802f021620ca1ddc1d7005a104485d82a91066433444a87910ac60f9406386a90c860ee695e937b24860e62085d0cd112a1e442b183e5018e1aa4321810a83af00b40a68e1b04ee075c28283b90776142412a8b78877718541dd43b9a1760aa412e8b548553080c15441d7829a104441a90d10772075c2f583bb84aa2dfa0ebc833112a47dc35490bb04064af40eb82a9a1be0aa46ec863e8773147c19485391c36104441988950e72190c8fb86a92176041c05180b3005e14b41ce84ad097213b42338df4855306249b741d79066225412e8b4a805b00b40eb84b309f613fc3048da71aba09541c88cce83af12cc0168d73005a075c12a8cd883af075c01682a90722345c6d28dbd024b049433f42a983ae00b4154802d1a2d0aa610182a8824b221c44890cd0fd60492154c5210602365c22891010a820974063883f18661de41e18933057a11fa0ebc02d017305345df402d896600b427d84ff09760ee40eb80b91b45075e27e84fb0a72361c67f8d89025a09543f68cbf112a1974697402d8966413401683b9097614e415481d70bea0fcc1dd90b50cde0334311925119310fce64983f319fd0eee194851f01b642d428591f9106a20e406380cd0d52190c4098821101e32449bd845107160e5c1dd8c8e87e7114421741d784aa330c665845103ae478c8808833107203d432180c7112a203c2b186a926f60e2c1cb83f319750aa601683b90976080c15485f507ea147c211830508be127427a8f7d067a338a211cd0703ae20cc9c48f7d067a33aa1fac5f50a7219749c48ce6855300b41dc84bb05523434682845103ae478c88088331072190c0638895101e158c354937b07160e5c07a83f319f90aa6101802d09760ee4194820d092a0c0421182a91b32075c419883f219a22547be87790a86158c19e834b0546351a154c3b9097614e432e83290a3e0c041548d40805b41341dc84bb029a00b41fa85f50be10fd612a8b7c805b14e41fa85f5005a4e2432e8b828beb0ca428f830109890fd6194853917522e2c5d781d706020fd441f85f50ef219741a582bd1725186e1808d1282372e2c08d8b928beb00b45e045eba4a217d45d7457589fa14d627d8d8489af095466b44238c4a11442ba43f58652147c33f867d04ba221c44884230a6a22543f587390a12190c7c58b8e877312cc1dc904d14010ee682684bb09ae0ccc28f853f2616395c8fc8839018e03343548643101e4dec1c5839707ea33c467b8cef0c42323467684511f220d945f485e707710fd628f84bb09ae14fc41a90d106664c2c0668e570a720fd46578d590d5a205c68d865d1ab50fd625d84d70666395c98580cd0a3e14fc41a86a923f2190c063937b072e0e741c58839101e2084409838d0bd60fd404781070166192a1faccb3195632b465b867907770d941dd848101de0fd22f5c61b0bd6354c6a68f9108a20d941dd80751815197e09f841f8146107a26bc4b3029a2e145cf851f06362e6406d8679071a20d45d088131042145c26b80b9172d135e27d814d08a212e45ca813f06ca024472543f589ae0fd232ec31b0266080c19e857b0eb6182c9a886310d45196e27d8d568caf031c32187a48c9700bc23a811105d6) (q (ReplayFast.packedGroup 6 0x18e1fa8a8e809f013c030c00f13ed013e0078539009e059a02ac0b707ba0c7431a90e30a2643fc64e837f044e1a8c17c9176809f12ec0208539097200dc0278061047619040078b2f00aa116409a83dd0a5a03f435484a300c613dc084840d081610140608275003a173477485fe8183057c06041098d423ee48589079203e3fb484f81bf0ba612fc08890a904de461468c83a9212103f611d8b2f0a5a12b41e08475037e07940d68e070d420c8420a864323a2112c8a087970bae17fc00e8b2080c30f74296875d0672144c05381e4809f12e425d80610d5204d401b852d00820f7425184f70a2614e43ae80b700aa116400780fd08161014096804f0862062c0608607003a09d207ec0b71f0d018e2298d7d1af633ec1af8d4880c314e425d80410a5a01542568473022e4e1c871875d09ba02dc25c806100c6013c0c58607021200746bd40638826101c11140618ad60f7420e84191f72027c20985cb00c203f40fc83d080ab116409a804107ba12e401b84bb0a5a003c29c839d094212a425283e70a261d6c3208055035a190429c83e70eb60444175826f0296445c216806108a62c6a030d0b120f2419c859901f108e3fb202ac4b909520f9c1ee8135006e1294250839b08b212ec05b81290ade19b490a85ff05c60bcc13881f3222e10b4084821f0826062c0e88e231825010625c800f0a72496c0b384b908ce12ec2968141008201843ad875d00aa0b6c18e91bf037e11d40888273095a0bcc369873b0b66137c8628731044e16c402140618972119c25d84952062427c031901f1fda043409391e510120e5435c85b50b760ea485491852121015600a8459097612e4296875b0eba0c7402a873b0dae1b3c36984df218a448c2d980430e62066412f814703f2023c5224055863a116425c852d105a12b4326865309ba11cc02185b30e62097c2d7808f1ede2912020c459028212e423384bb041a12541cd839d09520f9c3ad90312166018480f8fed20f2419c02a84e9222e4a3c19f83f10f420ad406f81cb225e09bc01780410316072213acb2f164243dc72b41f3816e04b42058f8c825302dc1cd8381025204b208bc4dd070202dc0968bd91fea045a0e1c413044506b60df8076825b042c0624129870202dc216843b0836045e23c837f0085042e17092a6814f04dc73140a3863a1a3416c406180c2171c1538855025101de03b80a7005d003e259800e808b1c44101844c806b0c6c32f400f8972003c2978539008a386c23380a30d9e1b4c01a8517021616cc29582af073a431201ac00f0a72102401a40a38a72003c0a68e1b08ce14bc42180350a2e042c083852b035a0e7480540358a72003c70d925b08ce12ec3ae803520f1011629c8045209a119a022c0450976003c0a6831b0a724134541925b0146133c41a90d10386145c174811700a20dbc0a884a90886031c13a40a3801e210c02284bb029a14bc29c8a8324b6133c41a90d10386145c1748117020e028c059812d03e600bc1ce84ad09da476c92480c70046054413ac08f141507ce297813308ea40a4256935b0866442a0e1c75d0c8242c48d0854a827f3f340ea9056808b12ec02240ef8a42070a039d0031fd603bc80940458966003c02281070166028c28b852f0e2204cc039813f073a1294219802f0c261d1a09fc00f0a5e011429c8107014602cc039812d1086413425c925b08ce0ba425684ed08ea476c6fa9249083e0d742d9806702a213ac0478a450b6207da096c473095a0e74017827326b501ce0078045209a12e492d853908ce01cc08b82e9029a145c18d86cf0da601441b784a90b66054422184eb0b6208840478203229e07dc5224073801e05340228517217639042958e1b002a1794085839d00e6031c0e68067099e20cc8669339140614841de8149064e2d1a08bc62b084213aa085c5170636081432984eb0b6601441a940738a5e4dec22486cf0da60f8c2d982ae808b12cc022406f84aa3352022c00f0a72042c8268409008a114409f40458a72003c096875d209a10240859161099e20cc86680450c8214e424a84b908ce34b48188fed203e42c4039806f021a0a0c08b879505a2049c09583bd0582325a022c539001e04b43ae904d0089042e29c875d209a00440858641023617a4858410b8a72003c096875d209a0044022c409006b09dc8b0852f041a125425c8467021640c47f6901f2122043402a8035022e1e5489d876b05a21dfc3dd812b0962011453190a9039207cc278412d825a003c82685390eba458413a412d825a190429c811b0eba4202096c00f1c36390409682758a7210240098323027e1144267883f0ef20d2c12a830519ad04b670d85390eba00442f490788237046c67b8d750cfa356208dd1e119f219d4678401188a23542007c011154212cc25d800e805b09d42bb81c6801f00448268a8307c2003c29c8411106620fc3bc814d005a046c1f9865d059204b42228a12825b2a0c208883f0ef220cc09684451409046e285841105361ab408d8a5b06020eea016c3e1065200448268a8323f2190c00785170a7214ac296839d005a13b425c8467087d0fce535812d14a10f860088a7687770ca441987e3107d003e25d84b307e614e43ab8011209a465c24a814d24360f8429f8833106a20fc866889521a21de41dd849d0ac60f9475986a90c86) (ReplayFast.packedGroup 6 0xcdc10180670a7212ec049875501a2470c1bb85d7061e00a406f80ab0bd200aa055c52d0e1e1c942d984f70cd210cc256402b8046003c19b820302b6019c187802901be14e425d80930eaa14b4055801f1ce6470c32880d106ee175c32181550442149c02484a700861994334873109f20cfc92d818501d6133c41980b716823df401540b78dda1bbc857402b968200ac5c940ab8e1e470c87e872509ee10940354093801e008c0498067061e0114297815b0052080c421865901c236d425c80190aae02f40eb84a9218a0dba049c00f07de008a03cc377037601e2045c1bd011500b600c818b00590236101830f0219019e001809300b3186443c403d8e1e143c90e40238972003c0118059018e00dc25d85390a5a03142258427007a1d343038467079a144c04380b7014e06fc01780671c46063201ec4bb0a721d540078059018a10c4225852d004612ec67080bb0c0e155c14186a90d9e1b4c0a58e23070205cc0aa80ab011a00f42678835106e43443ba86f10cde12cc6f08274818b008c07d80c524b618d41e690e30a2649f405b84b321a5031601180590a5a0b2407280c5018e04fc0c6c249053503ee29c84bb018a1d52072c3f1217a019c8ef40c5801e1d340118059018a12ec30380e51c460f42072c02300b2031425d800f0c0e12540aa813f02e602ac01e90771fce418407d9001205e40748e4838700d2172484d40c5a17a286204fc185027e07b407585d10c0a169c0ef81c880b3003c1a6852d006e008c25d85390c0e027c3aa80c50896155c1ee904d079a438c28982c9016e12cc05381d300ee0a0c9b68643242a474435180590ad2451c24586a92462133c41988950e6a2b52062c0230976181c29681b90976027c011860701d6061416481ed04922d5404685850dda497c5f3409f804612ec303800f0e9a063422585570592056c259809f165e388c1418e41099e20d486883850b0a031204fc52d0966112c1878173099e20d48688275042e42ec14181d3013e381c0f8826d01c9074e05b904300ed063601184bb0c0e14b40c681b9a4b60f4416d86a0831b008c25d860701d606140f6800f030a008c25d860701d61d340b982c9011a1bb4267883521a212cc13a821706be12a47f580f52025061680680f51f9903ae7f380f5202102ae5ed8585169d027e254842b017502365f1858516ad00f601e858517c1022e36c82b6804712cc055800f069a12ec1878539011a055425c8023013e37f48e48635044e1d52011c1f70372008c0c2892904c2063416c4023837210c40fb80370a5a008c0458067024e4ce470093870671022e79f82972392022c2bb90df1dd9008e29681fb0f7e0984011408d897202ac007834d09760c3c29c815b02aa38cc0498e3308ce06e41138755011a027e03382d91e4e049a046c03701d6022c6fe808d0af6075c39284a51bea027c0e942278a5a33843b0864d05e609c40eb8262837314b40fb81b900ce0b640e988a9024d06e60fb829723be175c0e9418d8b9a049a062c39b15e502ae2598395010202ac1ca800f09760c3c29c80c5006e14b41ee875521c6144c31a818d014e3d6c9c38077036e049a062c76106fe0bcc6b440ab872a02041ca81b90896003c1a684bb061e07dc2968e07242e0314256815b08e602ac3a690e3031a474435140ab8976485c267883521a220cc866852d095a11cc00785390eaa2cbc1ae80ab06f6089c1c2858507372bd440b8aea872b12e42ab81b9897614e411184b900d602dc0dc837f0eaa438c289863521a649f21bfc52f19c21d840e9826f036e01da0dcc4bb097207dc1af418d8312166a055c52f069a0c3c0fe81fb0f7e063443b814b0372061405541f7a22e07da111c00f0972496c2678833219a056c0aa822286bf14b422191db242e12b219fc397208d0ce68718754852f448c09341f79d4a049e0fd812703e9074e0fd81f50b4e4ac2011c4ad08e619ac06f8bc3229e07dc2ef818d0045043687e810d044102ae05584ac827f04fc0f581d283bb1c4c1c0876e83b3076414b8fd303ba416a16dc3f11c450b6603381fa85af080c187932121f90b467c0804285930554007429b96aa16148a580ee828716140a1879715ed0a0e88b81c126564d7c9bd427584ea16145a98b490cfe2d6213acbdd17ca19fc5eb427384e63eac07d8ffa84e703d40788fa683a7074c7e141e583a63f1a0ebc2250b5a087a06fc4ef0cd60bfa055c4730cd62f0c021406188a23302007c4b3001d013e33a8b12801f003c030404199620ef45ce400f897602ac027800f0a72059c06f8040835b14e45e540ab897614e400780ab009d065605381cc80b30bb417c820703ae016486c40df847642ec298831501be031417581f1051e0e740ca81ac8157059c3ae875b067242ec0f2819514fe02ac34c82050e42233c1b7882c82971cec0a5425f84aa09745f040e58ca60d741c0885881bf037c0728315217600bc0ca80b714fe0a3c3e1826d0c6a1662113caf3077a2aea111cab9077a2bc20f9c513055d06662288b2482bf0954578414b88f20dba0a3c213078905062479376825b13fc58a4129857e1bca093c5a70bfd045e12a8cc88223095457a410d809246fa031d1a100c504262288584809f12cc02740fd80de35ba060d1750b65015e18e850f08da14b436786d30e7616cc16b80570e61))))) (q (q (q (ReplayFast.packedGroup 6 0x85e0ca8b7a816f02fc2618195017e02dc5bd8cd71962085c25d8cd0842f085c19385b7024345cc0918ca2816f05640ca8539044602dc0b380bf0d2a38f42828cb521ca293205bc19522a2088c080851d062a02fc0ca8505209a257c5bf8cb5149a33341888cc502620c9c23484510a7a0d6c41988350246047c09090cd112a208465380b70292167466e80c90cde1c342b191f9090213642df86b10c1e02f205fc321032a02fc578815916f6148427f853f106a43446588a4904c6450c12e82230c3219bc1b88be0817f02fc190c15b15e1085e27d8aec817f06541908b7b19ae0ce417d8cb119aa29241938af1017e45cc091801304ba096c1348be10bc230f205fc4d109f60fa466482170025022613483190266041c8b3828f1d9a022405f432186420ce60ac8af086630dec99d4321801a088a188c4ff09f6333217ec30509e9075628981d485ef114468142f186164a7459541d983b2167a172c4b51a410b6e0808222832b06540aa814d16210b661989323167106560a98194831b0b040c642d7849a2b8a168c6ab1cad06560ca814d15e1090612a8a58832b053412a89f681b30c140ca407f8e1e090482580d900fd02c6318869709d5025e05886350a26025a164c0d7271d09be1379324855b21942be863a82070c648fe810280a309a47628319068a1a6402840af8d524af2028c68b00a2084c8a480af037a020a028c51300a202bc0b442918a66037414841f38e5a443c2d481e2828f0d1429782ad0e8e195432781f3010618bc1a98146855b0c7c28b86cf0da601440a380af0c5e07ca148c65906ad022e18f851726a6022a0a2c49f22060512133c2eb05e609b403d419785ee0d2a0c9c75b04cd03ce3a480f281ef0c74101822121ce0d143888ac7032e03dc32a864f0326138c15740438e92010a144c269063a1b540b4808305210986287873104c2081e103861684cf4d4484b860a80771d241a782890c9a00ea07cc31d01f21a44175829281e70d1413384db26c21d0c32780f2853b0b14870416f862a09a4728413f98d200ba021ce9f063a0d3c09f84af05d605bc8b280430e5505be26e862b0b661c9c079866c82db05b40b7879c8537056459b42978d8a227a144c60b0a661102141ce311db109d618e86310a4d09ce101833d0c8909c6099831b008901860308a4684c713fc81b42618d121a5c1314227849a2da2111c08d1ca5087e02480f6816702cc083421b8716126a10bc2691cb107de19d82891db903e618a87110e921a441df8e9f0c5603e20f8c6310e4218ac13f917504c5079610481c083c319bc8a141dd85e60b9414941d99ac21aac69141d7896a2aba075c16b05fa03aa070c0e124cd07563a9831083a70c0c1808a30839f19648ae8f0d048907260d881f883830cf48d541bf93da026456b41b981ae06ce06c802e832b0c0c645418d913242920c5c45114910616594892d164502ae27e80aa82a30e5c0a540438d0a010a0a5c8950a5a48ec2b184ed1c9d024e272845a800b001454e408d812603b404640f38e9203ca0a1c33d0af104fe2998500827b0bcc10d413b8dd6202a086c71308dd040600685c081f7080c1e1409b867a026a07cc749053903a619380e881d70c5409e40e5864a0c9c5bd40e18a8a429206fc4ff060a05c2062c521230502f61b583690ac902de653858d193102ae269934f0c3e135444740a7a45a2c5204fc51f039d024e658824f18bd02363b8825b1879022e0d18049020d00f6296803d25e10206700808080b3000c02c8e8a801f003c82d81d51fa5003e0f581e4801b003c0ad800d13ed02060a885fe80ef07bc0f0905280cf1c3c9a8851700cd00360078077001a017a03bc4b90592022c11184b3097601dc303800f061e003479781c102b608ec04081d907a1020630381c103b20202045c077001a088c007830f04e600b470783ff081a3cbc2968283014e074a040cb2f16aa161456140778972088c006800f00ee0f74187835105de14b41788e6f0642056c0aa8081018e3cbc11d84bb0116112c0fb8df481172cbc0778ab880ef190c111800f02b6003411d83dd061e0d44177852d05e239bc597833b06420554797807708a647e45904081844602041ee852d001e0c3c0068f2f0976022c0fb844881170b24111800f001a04ec1878f2f047612cc0ad8351064200b42258077965e190c3cb8ab90b0a03bc0a183731951019e02985b2805b3e2408080f91f5500ae06580c90ab9008e9c48bfa801b14e400784bb004600340158029066e0c3c016837508f2080c296805519e61d54670846280ab080c8778d69036a0b440e6402d8a72003c25d8023001a00ac0148203061e00b43aa870f0a2633cc6b4852d086e0652016c659004500ae8e183770bae077401482030a5a0fbc1ee84b30eaa01542898cf3014e06cc03b400d801e008c19b820309760c3c29c8067001a056c2bd808b005602342d980cf0ea900ae011800f001a080c1e183770116019c18783370af6056c01484bb0a720fbc3aa870f0b660ab477e8ed90972155c92d809f030a03ac05b8ad0801b003c011815b005602340498067066e080c25d85390eaa1c3c068872502b60c3c0148203066e037c296843909ee10dc1ba802d237e00646da800c805b039c2968029066e080c187821f005a073416b8f81036a353a015c00f0046) (ReplayFast.packedGroup 6 0x13c0878161162105e61a287490d2204bc1cb892b09b61d148aa8212827f008c68d410f93de037e3a6836a809f2b8c22c8ab916762cbc290853f106a434441990cd0262013c13b870b061648d438f89f7027e2cac0b086e70ce22c4419390b501be150c131820f00b6043a09fcb3909ea2caa035c18f005d013e03581790a422cbc29f8833219a03b4027813f15d20ccc72b8eb30d524af456b81230976069209fc5210a7e20cc86680ed08b204fc0d287c50fce11fa043c595010901ae0cf81790a422cbc29f825b10664334076806b034a2c443e2833708fe09a461c8b3c80d7067c0bc80ed009e01ac0438b2f08fe2cec19b85210a7e20cc18581ff1679067e1a2825b01da013c588830d1a3d04fe29c817702cd021e12d8b1080d71b3495e404f965e003c027833702f2148429f8833033e021c0358b41167e3afc18581ff160901ae007804f02f2067c0438521165e14fc4198895106a0cdc09f923906e201ac33a9333166104fe0d88e12810f1484597853f106a434441990cd066e0c340fb808708fe0f0419590bb027d067e59781790a4214fc41a90d110664334007804f061a2b9c56f8ae50cea1c6494e861905a64c2c0638c7d1e362b5c1b887c5108619640d2836f24ae0644179828e827f4c2c06386590a36495c9c782f3027d05e622c8ab8809f2cbc0bc85210a7e20d4868819f04b6013c58a419f8a422b648c88ae715be13d4572417988b205e428f835f157d05e655a8abb157a0bf455841739d862cf20a0c3210a7d04f61e58ade827713fc57340bb89660692043c2f1167100ae015820080d70f34580404f95b248d40278b0c80cb2e645b18589173d017668d8d2709f607641e440238656048c1f484d122e5006e09180e8801f003c03285390046056c083851708ca0bac179826d00d61d6c081860b0d3201ec043807b02661c3c0738215053e017400d406b98de19543278213010645541574023801e019422c853902ce0cdc01184b304a23ac434d850f098214641f386df0b820a540ee84930c0e0bd413685ad09ca13b410a801b225a10fc22584cf106620e48668895101e01ac1bc8ab31efa2c82035c377049201aa011c9f70a7211640b38023001e01940d7832104b20e72035cb39046e49047e2402380ca116401192311596036c419889515a22b148528ad480370c6422b819f1c3e006a011c53908b2059c761800f88b214e41f9800f066e008c3aa835080471c44007815b066e14e422c83f300ca02ec25984c1034a181c011848b1c46490c09e83e7098214e4149856d05fe387c74c848d229e0504233925b011e01ac4f840238a3a05cc29f8833219a008a05dc459001e14e419b83f302f204ec05d81d10cb2115a0e8d059108505e67508601234a15dc1bd896a82771164032800f02b60694597851d0a7e20cc86680230a720fcc711813b027b0bcc231413b833e0ff4149402396aa1f145fd400f80ca116429c816706be003c73f813d096613041f3860703a1003e29c81670eba0fcc0bc84b90c0e0fd4011800f03de01dc92183ff003a04ec1458404804705cc01141798a721d740bc83df001e3a848d2406588b214e41349347067a0fcc03292bc827304e40f24379a40a162c0f68ff106f23eda202c19f07fb2d3400a81c683a31b7c17585390eae07441fe807703de0a2c09d41d1803a44840e843ffa0b209b472243fda4622fcc60a8c131806117c60b43f5892237121efc5390eae069436f81791c4607bc92181ed070d05e60d2922702e614fc4198835112a43441bb8bc904b62f3c5e98bc707be2d12032d1d5037a167494b8e510cc20004032817887e70c5c89b43e7891e371219fca79067e29ea0f7cfd303de41f21f0c4ff167d0a3625a828d14d50f6e27d83cb08d23ada1e8d1f91cae1f749854085826214fc41990cd106a0ccc8fc8e570f223acc0d0860d0b7e1ac424b8567103602141ed43cd8cea2c121e2cb3118762c021e0cb350f8a2c1a1dfd38916710e766428c5327123202011cc33004630c211bcbbf17224e245dd40bb8caa1b4c05d41eb87ba08da09dc1ed03d63f647f78fad02763fc21cdc6ab18010e5e3a483be872b1a1c0bc42199c3e08621c3d0b921461264819407780ee37a214fce67053d0dfe8188499213d0dee179826d0426090a1bbca1d096a28b21b8d0d106e248d456b8ae527122ba21b8d239167d0dae1868edc86d3080c18a91d286bf14e41fe435b8bb649521a7c7110a66111a128c74d1039062e128818b038a09441a78c7b049e058454a435393f60d4c4f9434f84a20584128834f038a056c25983578642433c4fb435393d216244fc434f84a20d360ca834b82b62ae219fca350b1229d219cc4530b090cc612a82b8865b13fc55e425184a20bec0ac8b328623056417d410f821e1e72128c4bb04a10b6e27f84fb1b45094616d81591666071416d8159062212e41268ae304a22b3c0c49339066207f2190c4fb16550c4616d815916210b3e0ac8ab8844f089c5ce421781b6355a0e2cc95016f0c8405b418b82c20402030c18b00c104865b381c4817f1d4427940b7817e130c10b80bf024202da131c327060a148409884ff0e160f2c06f9173106620d412b8123023e4344167914304c61f84338820f06590486658832709fe332425d8cd102420f2c134883521a2450c337818115e1)) (q (ReplayFast.packedGroup 6 0x31c4198825005e09344f78a7914ea060416884691ca21a2c53e824b06ba022429986a90436381a017c27704d200240c580b713d200bc09981070a2e0604044919f06821194102834f228e06dc049413f828e13ec09f814f14ce095468d414f82f2008c6ac4147865e45cc867800f0246093453040d982c209dc004815b06ae02da05dc32f22e6433c09189ec80cb01945d040af847a3212027d1730246314a017c32f219e28f41688a40801f0cbc8679173024628ca004c009098600bc22c82cf028e0d2422c8539001e013c0578166809f053c0a3834901760bec027802f08b2036427f825b1429036628e83490a7e0d7c06c414f828e0d2405d82fb0a3a013c007802f08b22db455584ff060a02bc865814f16c1051e0178459021f0d2c5ce402f8012130c017406b9ac6063c6ba402f80d6043c0ac802f00f62b8a087c00900d605640b08521021e0134096853f001201ac0b0810f04d2013419e883318720d7c0cf410f817601ac0ac816101af2c4c57e8023161d01ee12b8ace805f0024035815902c214e405d807b005e051c06b8b3b09fe043a06bc1b515c900be13481b11e224d1c6e7802f01ae08241e14147825a148429f80e99066433469087c51abd037e6308c4d0046317203dc1610d362074758851905320a540ee875b05d609b41358191042601ec16481b2817712cc004406b8012130c00781470a42002403580af0176072c0e783030966160406f84ff1a86048c07482c104b62a8a0e8c25b153d073e0048147001e01ac05780bb0966160491e84ff190e008c62b41cb82b612cc2c08d6f247a13fc0c7c0231a4902be18b80af0273000494b406b8176003c0a380090a72063c23d875d061a12cc0d281cb252e04e41348f11268e01aa0e5d23d09fe0f840118b06831f116429c818e8177003c75f80ba833f14e43aa836b1ae502ee41990cd028e002423f87c50175063e1b58166828f0024261804f80121a6c00782990a320a540ee82eb04da09ac0c88215048d0026027815900110366419889504b6285c25a8a068013116400480d916d2040e12d8a1081b31164004809d009d02be18b82691e2204e49a38e5f005d02760ad8b9c81370cac8c3405d864e461a028c83f0ef2499c1dd8aa48013013c0ac804f00a2027402e809b0012160416d8102813b0c5c0998269067a08642ce409b809e056402780510012024404e84bb0b0203641a28711062e04cc134809b0b3a39441ca409d809e01742c0815b013a20cc86687c51ae636cc23f409d8796355a048c15b2365017625d80508013145c0838691013a165c8fe8e770b5a0022028c05d015e0d241af8147015e024402e804f02b201442c080df09f611fc0bcc02304b62a3a0a3c0af064e024402e8521009e051c0ec853f22e620d48688159009e003c2c081230b86431a0a3c0af01220174027815900a2160408184fb027f31d40118c5082070c9c070d173024611fa057c0af01220174027815902b6160402880d909f604fc6ac40d98a42036429f405182b2014206cc833219a1f1423f405180a20222048c05d009e02441a480d906be39040ac81470aea037e18185210a7e20fc12d87790026499c54e40d981220d2402e852f1c820d14290804f0a7203640ec875d0a7e3a243a18835106e193c35490d10eea0dbc06f866f1d7a056400740df9baa321c62b82c10de50366048805d009e051c06c84fb09fa31aa06cce4108fe148429f883f0ef220cc3ed90b5018e0c9c29780df1901024604880af81b20172048c05d1c82013c28b810702b2056c0a3809108fe1484500853f106a204c29c832b2616031c53b8d5100221964057884281b3013c0ad835e815f1e9436983d507c60fe430c82ae80bb0364057804f02b2056c00782fb039601740bc8ebf187611fa02ec2fb1ae63afc61d805c81b302bc027815902b6073c00782fb064e321475f8c3b18a213ec0cf40af809e14e405780d90eaa0dac070810305b60636290853f0a060632081c10309fe13ec6d3410384ae040a070c521236614fc41988951ae60ccc72b86a9257a004c8558d6e81b302bc0278159001e072c06c830302f23afc0c684fb002603846d0418d8606148429f83bb08fd05e608184fb1b49040e19383030a4242d40b880c702f1036629c815b0eb6182c3458517020616a40ac8d730cb60ccc29c85210a7e47e40e8930a815f148429c818d0eaa0dac0c780d903b2142c057839c83b313fc27d8c7681b331e46458c8901b213d20c7cc6523660ccc0c780af1cad063602785390a2e05640ad8103001e1d6c305866f0b521a2c0e78c851d7e076427d8c75031a31420ecc3270a4214e429f90b523f2074641980c70c8614b40a581e7016a3b1a0e7c04f02b2003c0ad8c5b1d7e13ec0c741b595c2008c56b419f98b20b4462a418fa4523182027c04f15c5037e93382c105aa073a041d20d18c9013e22c8ab9009e037c0418b2b031e16dc1818521167a11fc1dd80da82f336ec61982c11e363512041cb2b009e0c640418b110ea63b72041c4fb01be1484027817902c20cdc0078b3d01b620cc44a90cd1efa0e6410581b5010607720bccb1716260ccc72b93890d524af457e40df809e05e406f818f965613ec087c3030a4214fc85a883f04ae031c3bc8b39159e3c6c933847e81bf013c22c8539021e03b406f8166821f) (q (ReplayFast.packedGroup 6 0x16e20a5c13b02060374052852101b62a32052c3270a420024419883f219a1de40a480c704ae02447a78a58809f04ec08180dd005e0024027825b026602940ba8521029622443f5836082971c5c21192510939029629082fb016a0d82027c25b009d01462678453098235fa027c02f0266013c0ba80508123002452d8a290c360242028c13b02060c9c29080dd00120bec05a80a50fda060412b853f06fa014461d83270a4200240a480c70122157c52c40918012296c5358f1b0121029600480dd020604ec17d80b5005e013c29c90cd112a053c920828d099e2a8c137844b020e02940a5824d1495053e08180dd05f61f14004813b016a00bc0278539154e29bc267810704de112c0528a4f02970e9c0d5875b063e4d443148286816b061441940518f62226c920828d14b60364048404f8276040c18180dd005e145409980090a72063c02880b515220f7418f804e816b148406d4051864e20cc41f80510ef206040a5852d016a29b415c814e831f0c9c17d8191031e0f2c0c2c83f049a1de40c2418f951e063c54941918fda20cc0c083cb151e063e2af8a56830b2254193818124820a346d98a4a83032a947a78a5e8277096c25d80dd020604ec0e882fb0dce051c2618a8c82f30c9c2908303057205c485a8257049a0af40638a2b149a3c6c536414f864e08f420885031499051e131813f89c20f2a09dc28104b604ea09ec4bb05f504ee261810301ba09345468aa1149213ec0c6412f82ea0bea081c0dd010a040a06fc32902e103760ac802f96220214017915080f72c1c33f8b00805f01ec06e802e81b30f94321854e80f7021429c8167162201ec06f84fd1649028678d8bd080f700bc06c80d700f613fc59d870f00122bec14880a1167a2ccc2af810589862ce200dc2bd003503a612681c481bf035c03dc07b012503660498b1101ae0c8403dc3270a420c040b882bd00f5035e0428ab880f70b0c017807b017f3c6c23f407b80f62b0205bcb2713f102be2af8a86814f29ec0418a6c810b05540a980848127002457d409194960c941268f4f147902260048c46810b11641114083896a151430d404f8eb61cb488785a9007900be16b8af0801f198481c400984ee0024027800f032a00ba027c00f00120d32017c227016d003e13b8009016e0194027800f09fe056c06c400f801e020c13b804f062e019400480b7065e062c28e90cf22e614fc091883521a209340ac8a7b14c20d54082400f810a013c13b8009016e00bc0c5858d02b2003a042c277009e002405b818b0a3a433c29f883302b21114520408382b6013e032802f009e130c597404f810602140278277001202dc017818b0a3a125429f858d0121020e0418085809e019413b8009016e062c044851d0a7e20d4868824d162a2c5c053870b061600fc30e808481130024044833504d209dc05b818b0a3a433c29f8833187205844fe408984ee002405b832f0316433c8b9812302c227b2027c02f009e1634027808904ee002405b832f015e317a044c26904ee00bc004818b061a22b409e833504d220cc61c8ae8809f09dc00480b7009e062a041c0bf005d013e197804e80cb00bc13b80090316125405b806502b6056473585b70986051c27d8093147209540414065805e019427c84fb025e02240268320811300bc13b80090316130c1e240658112019413b800902f202da05dc2e5162d022613b8009031602dc1979173024600bc2db8c5280cb058401781d5030a09dc00480b70316272c05d402f801206540178065001206540178ab880cb05640ad8b74805f01940178277001202dc06b84ff011203660ac80d9049a093c53d40d9947e095463140d780ca00bc13b8009016e0cbc0c5851d219e14fc8b9883502464344044831702b2035c1268a7b14c20d5491a40d7946628d451f81e10b39022613b8009016e01940bc808881230934074406584ee056c0178009016e01940b0813b049e27da032c16104ee00240c5851d0a7e20d486880b7219e0c340ad802f0176167433789e9246a2a7a017c277005e02440ac8065009a002405b818b092a035c1268ad700462b92048c02f00ca09dc004818b016e024412680d90046093c53c40d9809a093c5304091805e019413b804d0012062c24a80b701be02440118255147902460268255146501960b08277005e09440ad8009016e062c4fb8a1b0f62226c16c8b3c805f09dc004818b0a3a0654017809101b204fc032815916b904fe13b8009032a062c28e802f0122056c06ccab515762aac2c48abc812300bc06c809102b22cba048c0d9012209dc00480b7005e062c28e853f106a43440ac813f165a2cfc5728263162504fe0bc8ae715be0d8c56c40d9812200bc13b8009016e036419891b281b309dc00480b70316024409f8269005e14748678353067e0604126866f081e28fa048c161005e0d2406c8091165d036613b8009016e00bc0c5851d219e056c1a9402f84ee00240ca80b7005e03640a7815923262ac20a7c0d9005e00240ca8b7481b300240ca834b005f09dc004802f02b2036405b814f02f30934588414f84ee00240178159016e0364044c2d715b100be06c8277001202dc01784fb0112024e126824f14e9022601784fb01b209dc00480b71472095462d402f84ee002405b818b01b204fc134832f06321474985853f219e) (ReplayFast.packedGroup 6 0x4c428b80df0a7e20dc3ba88351042204c4198825219a0bec2348a770132114467a86790b7a0f6c08a8113020e009c020898902060fac40d82dd0fbe03240658843000e1aa440686f10f1a4152081c3f907aa1642074c5390999028631e875d014212cc320811b217d02460198c5f0066021402d80dd012203a42288a7681d3134c055852101322822048c091006635c206fc51d0a422e6a06cc10d1aad028630f8d7081230024042803d0066016c06e802f00762e749bc831f0a2e13f453b84510a8220cc41a87d9012218643988cf51ae60284337830704ca0a9423e821081230214019802f007a037401d937900b613f406c82fb01222e7453b84510a8220d44098833112a433429c83f907aa35cc3c8865707c9036606e802f00b600cc01e808500762e7453b8d730a1230ec41980a1a19a00cc0428a771a4235cc6d980408123026453b408d806602145ce40898a4216141c7405b806600f46a8403381b2037402d803301120c0404840898112037402d8033001228c429084fd08a2063c2a040898066016c06e8009011a312401e8c6d01120246193852101be20cc41f90cd0ef2052430d8933018e314c16180a10445023606c809101ba016c290803301be20fc3bc861b0119037e27e854108a228ea046c833112a037402d8033005e088c092808d0276290206cc033007a31b2048c0dd027a016c2908009007a00cc62284fd01ba28c42288541106643342a1802f021207140928c4b024636cc620405b82ea00ce0198091020613f406e800900b500ce25d8032817f147c06f405d8a3a1312019c09109fa00cc017800902b2040c02dc25b00ba2962027ca8904aa3312019c103012200bc027805b0066037412d8521007a2a7c26984cb24b5024601e80dd04b62a12019c31f006501761938521060642d429f8171018e096c12b883f058a1de4048405b805e0c4405f84fd0606040c02d805d01d20c9c2908171058a4a1a02ec0bf09fa040c017815900ba11fc27e90b5018e096c78d926a817f016c08183270a420c0c01e8009017e12246c784c51a0102fe01e80bf005e00f40ac80d8817f14d419390b522e6031c12b8123017e307a02dc103009e00bc188802f00b60024094812f04b60564546412f8dce051c12d815902f104a668586e7028e345208bc117151904960ac823481b3096c51b40d5941e04fc50a40b5977a2eb409f8b8880b700f401d802e809f096c01e800901ba0bec027805b098602d406a80a5015f02bc52a40d59516029627e923c80b70214508404f81ba0bec042922700b600f4541804f15420144546404f9506013a02dc03d150602140048a17140a0ca40418a0723f2142c0a78b5c80a31c341938131079611a441984d9047a42d48fc850b22e60f5c1ec805b0b7e0352027c24d1b2e0634660403d80a200f4027808509662e74290821680a300f402780dd05f60f2c53b80ad01b2355a01ec051014a20dc3ba8833219a00f40278085001212cc25d8cf50082355c6b78843019e19e435481291a41029641990cd007a013c06e80850a720bec02880a5173a1f140208b191a41043609f8d70814b014406e8833219a00f4027802f010a00240528533021a0e7c020410d85020bec41990cd0f8a20dc3ba8515026633d40208d211aae35bc42185930cf21aa478886f3058e301a01ec04f007a317a04dc60f0c921b04433403d810a013c9bc80dd005e04cc004809b007a35bc67a8d71060e13d41fb812f1aad00f60288085009e4de401e8217099e114c06cc4c11a9100f6017853901361d6c9a8862f0c16029402780dd0a2a04cc0048833112a35cc01e8d6e8137021402793790986085c26180a500a20214027937901ba20cc8668adb1962355c6b98db309f6348404d813c814b02140278b9c80a3013c06e8a76807b490401e404f809e052c0288185024a14e4052875d04aa022406c9119187d0296017804f014a052c0288185024a063c19380dd010a1c5c12a81810fda4334086418f864e20fc3bc8180824b013c0ba40d9882e3202028c085005e04cc06e804f014a052c06c8185024a0c9c25982fb03021fb444a805124823202092c00916be2dbc0928b6a830b130c0524175810a2da20a7c6a90c8615244ff41258abe04ba052c04f005e02140a5814f02ea2da4092852104aa0c9c0c287ed219a052406380a4824b2da4140808918e604946414175906a20fc868877916d205d4140818482eb00246238c830cfe31ca0a7c04f010a03645b48521029e076429f414f809e03640ba80dd005e145409985390eb64d44305862f029d06161938181830202220a7c009029e00f617d83dd007906067a78c8082eb037402780d909760bec0a7c3cb18e503660a5804f010a20cc41f877916d2013c00480d90c36311a06cc895009e023612e808d17a2321406c8c528297013c06e8a3a82770c9c290800903a620cc1dd90cd112a28cc0a48343046636cc517404f84b6013a086c13302ea0bec3e28539099e004c225810d1632335a052c5150266036c267844b19921964948834e809f00bc099814b02ea052c027813b0206148406e802f010a0024052836105f60c9c2908515026614e429f84cf09a2112c54e8023069e043452e8a6d1e9e0d043f682a1219a209435481490936031c1c591da821b04cc299810d07ba0c7c083839f090e)))) (q (q (ReplayFast.packedGroup 6 0x1fe12a8af280d70fdc4fc405380aa00cc0278007001a0bec1fb8d6e809f001c0278917009e0534019809900d5013e6dc806b06020154019800d05f6013c03f809f209a014c8a2409f86020cb4029cef500a501fe02a800d05f60c0402e83271779013e03f84fd013241340274099822227da03fc30100ba01fc1938b7e80d7015404c8cb5122e0154019800d174201ac04c8cb50a722c6204cc055012200cc53d90cf1742053402a8b1481234494826812c80ab00cc0038091122e0244003800d061e3c24421865900aa0dd402c802b008900967c581b100490156101830f06761c4429983ef10861964073837508f2015423182b31e7618cc0d44091835e024204bcb2513ee2bc422a8ab8812b0404003409182aa056c0038b3b01220c3c69d8033001a06940e283f719a9024659d8091157213fc8674091967600cc003800d034a279c197809713d60244019800d034a025c4f584ff13f2008c4f6930b018e025204bc03307ee04fc4fc84c313e50256187833b04d20ad404a82b081231d44048409584d214cc1478e51031205a41f883fb040d024e015846081230cec090408d8a7200ec0b3408b88a22e9a03fc32500b9014e2908327053900ce0b08159162200cc0a98ab90a42014c59d84171672130c03f408189fe1c2c193852102620c048808541045a20d441f82df21a21de46ea827b126501fe1c48b2a80a7054c55c8033000e014c27e80971649014e19385210602001c0298043098a2ce2029cb3d00a600c457840538a420c0429f883307762f3423f4033800e02041938afb062a014c59d84ff01160714019807f011a2ce420780230cde167423f408d80660c9c2c680e08117020419380531676001c0458b3924a24cfc59e408b800e4cfc0038afb01d611fc0408b3d187612ec599407f967613fc0188b3c80a72bec0038097164a13f4029803300fe2ce41688023167a11fc042c341010a451a03fc007164a014c01980f9167a30ec2db847e80a713f4003805300fe2cf423f8c3b166612ec1df4089863a143c0f981f1063a0982042c27f040e0a22040c1531571014e388834500a62b1c07b81b90c3218c4133800321ad01c619e936280cf0bcc141402f863600ba015d2030055014e0548368808f04dc139403b850200ea00bc20d002d00ce13b818a80630c9411e402f8266019a015c2f30595009e3898052800f005c003815b15c5005e00b84c1000e056c58d802709fe001c017802b0a42005c0ad800915f627dc2298541106a434440b8104804f001c0ad8b1b000e009c017802b02b600cc0188b3b02b627dc22984cf1066433444a83bd15e206bc59e90a51e3e11fa018c15b1671009e003815b16360024003815b00622bec27f802f005614844fb88df08a602240138541167a20d47848393167100c6003815b163600bc003801702b6002401880330c0e011c59c8acf02f6179c1639040808f14e42f9935503361a9c0ce907f002a15ac28684b30742496c233808e8067001c00b815b125a2cea018c00702b6024a015c00702b6035a00ed0cd02620ccc3c8802b0f39005e00e8ae3000e056c00b401d82b6001a00bcb2b000e056c00e80d70a42005c0498307167613d459c4017803a00bc0038093002e05dc0184017805e005c00e80d701262cf4019867f027e221c0a881a480672cec00ec00702b600cc00e8007002e13ec0428ab90a422ce406d90cf10662bc40b98895248205445994033800e056c04040278b0a2bc200ec4cb002f001c0ad801d010a005c0138b1d26b22acc29084f5163d009e013801708a602140048ab90a422bec29b8b3a804f005c00e802f010a279c2908352802f2c6c00e802f000e002429c808108a6009c3a684cd247e061c2898467002e401405b809900662be415f9078804f13ec229801d010a002455c81310a420ce429d8833106a20e4866882115f60c1c0458495167a1c3419987911d66068406480cb16722bc4013809f025611fc3d08f1f0a222b3c0be811500e20d9c04a80468117114c27d85210a7620cc44a8b3d1666490459c4081805e27da03bca5b2482297a00ec00702b6007202dd0fb071a2af2024d0fb03ae2ada019c1bf15fd00760038093003a00cc0bb8b3d071a2cea019c01d012600bc018c1a5027e2cea00ec0070ea60c4c04984fb005e021425d89cb035e0d4419b8b1b00b6007401981fc803b001c29c83130ea60d4400485f3003a17e42fb81a3006201242338f8713ed007600e81fa80b7489c29f8833112a00246cf805b0e0e01dc56683771552433c561405b8a721cb402d851324b5016e39692590a26119a019c7530a7217dc383803108ce496c92c401da3620072017c161000f00cc62f80070966037401780070066016c074809908a202ac050808d1ae2002404584cf106643340428041112a024417d8023248234846b984c106820964603853301020722074c0dd006629da050c091006635ba01ec4670879001e019803d0122002429c805b000e0284004802f000e00cc01e8a0101ba02440428539032635bc5ce8a771aae002401985210a7e33d441b87751066433404286790082033c42185e308fd009e33c846b02261212003c05b006600f4500808501be14fc41a90d1269e35c40198d5700120214019809101ba00f4500805b005e03a41d181330e1e14e40c98d6f173a) (ReplayFast.packedGroup 6 0x34401a82150376039c230403b82b629da005c033007601040ad8055029a002c0409197153a1aac1dc82d08017005c003814d04060c6c02a8133004a297c5538a7d00ca002c207403b806601840ad831f0e1e04cc00b80250a72001c02a8203029a0e44032803b106601bc11f80a514a901be54184108077005c01290cd112a00ec82580771409019600b802514be2a9450b81c1004629ba030c0330083056c020806b0b022a742af8a76808301ac2c08277004a2a9453e814d01020c04020806f142d00ee146803a80ab00cc04a4053804a14e4114404d804a2cc201fc0251679005e0ca8033002d0076184870d0a4204c44198835112a05b486887390e6e00fc38e86b30d62183433d8582802f005c00e8b7b04aa043a00eca11002f005c00e808115e100c6199870d0a4204c427d84691cae4c2c8fc881b0d66032404d401d802e00741de87b1113600c402684ff00a6001c040810105b23dcc59d405381020c82026d0cf003900c600b802501022cf200ec017010227da00bc521026200c402681c500c2005c38584ff0612150441a90d10e3a1c7c33d867300a60ccc1e38797034216fc3068582802f014c660806b002e160457740178a1220cc8668eb300c20ccc27e80ef0f2e0f1c2df86b1092e04c427e85210a1220cc386881b07ae4334759811f0192032c0e2801700ca015400e815b15e9019606480cb0a1220d427e83330e1a04c418080bf034203c407a928910c214442b0872306da05fc16f82790ecd007627e833305a200744968064803b005c09884fd0a421424419870d10360f5c8668eb3023e20d441081c502b62bb4469801c80cb056c5794055802e13f419982d11966130c09884fd0a421424419870d10360f5c8668eb3023e20d441081c5129a32bc00ec0bd09060f6c08a827d050a0072029c02519b1013603583bd219a20cc0668455009a156c6c686ab0796364c2618d84809b11540128d96806329240188a7702b6025a018ca8509fa00c4021c025154101060578a8a807744d45044025804a00ec004891700aa00cc29c8167004a002401d8711068a2b1c09982a9209601040048203068a01541af88430cb20a5a020c025001200ec3888133068a2b1c1388033001a0c5407c80b3039a0102012c033000e009457d8101004a296401d80250086345427f80550a72245c58c8b8919ce048c82682f706e5010e019803b004a01ac00380f301522bea020c8430cb2024a01dc033007606540268025038a00ec12a800700a6010470d89f68083014c021800d008200940e2803b064a465c8b9858d2075014e01d802504820712021c043008101362f68a108083010401d81950bda01040ca8a10808300940e2803b032a01540038041009a090470d9150809b001c080804d247a13f427f8d94809b07140038101009a065441990cd14361f1454f8a69081e09a45b28096809b019427e84ff1a0d0106003804d004a0714020904d15f5010629080410afe27dc029814080cb433c52c404d804a0654003810100ca13f468185751b26025c02680230025019601281c5000e040491e8833219a286c3e28a59010a29a201dc03300aa00ec0ca800701222e7401281c5219e027a01dc03b032a0154046403b806600ea029c7ab077900ee01d805501022c42020ce1b00c900ee0ca8055000e00ec04880a0807700ec0448195000e040402a805300220104267403b832a015450080a0804b01fc0128033000e245c01d815f13ed009602a8033000e040401280430133130c06c407f806601fc01dc033029a02ac035805505f6147404c8301004a015429c803b016a04fc5d6801b1a6a2c6408b40b5804a00ec28e8099060209dc02a8539016e2c6405a801b002502de26b8a9e813300cc04c80ab89860092050ca77173a32c40088584813301ac012803b00aa0bec02a80d8809f29ec09f8a74804b00cc02780251671022602a8d6e809f01540358025009e001c54e80a901f9009601980a1004a013c05b80070132022402780a10a1e009406b819904ee133c12a883f0ef2186c57880ab08fd035e04489f68157080c633831d068e04d40d380470af6038c05540b7800e003423840ab8b661cc40f48ed8814300cc04a851d0112050441f8779013202240038f4f064a009448b8af08133022402a8b1081130534012c03300fe020400380a100aa01ac17d851d01320b14180804f00fe02c40558089174e13f40b8825d0bda0c8c5aa8025002502260118089002502ae02780a100aa01ac17d851d01320b1418080ab141a13f40b883230112281a055c05500d60bec18083270046017427e808914c90286003805500d60bec28e8099058a0c04027807f0aea05c405480e48133001c050804f00fe026404f80ab00aa2e72055c05500d60bec00884cf1066008c86680df15b602a402a8089193502860038099009e01fc04f805500d60bec05080a9863e04cc0228203068a00ae42186590056090a050c055140248f4020c833219a010204fc05514ed026603f8081a09a001a03fc05522a101be19384fd00b901ae006800680a70154504800700460224530404f809e01541af404f809e0534035404f80a6013c02a8033000e003417d83f700d64134037803307ee284c5258005010101ae029804f00aa00cc003800d05f60fdc03f804f00aa001c006806b05f5)) (q (ReplayFast.packedGroup 6 0x2a62005c001029a2ed40008017001a002c18085230039002e006800b0026001a005c0050a2e009400540178002002c0028017005236dc5db80010602149458c801b1a7900a60a68001000a08d41808bb90a4a00a400d8d3e8053000411a8a9b1126145c012c0a30081005e0008d6b046a35b2005c0070016005a011c525003b006c69c4017801a004e0008830801b00046b3400b8002001c2ac800504e20d14101831b092a04cc015400980021c6a003c001152d0016002815d0002334a002c15d000a000412a8a96800b00040ae815b1acd000600b8459000200cc0048017005200ba000c00115f600cc006800500aa147400b800704060004005801d066e004c27f853f106622547be84b502aa2aba00ec00b00aa1474000801d09fe00d429f401d962a020c583400b80aa1474000802516122d0c27f853f106620fc86687790f8a186c87d40058016003400b815500aa14740008005002613fc018853e8027000459d400d80260014011803b000e003400b8203066e0d240008155003a00f441984cf015a066458d863503d500f60008017004a22547be80488077004c0028023003a0154003800100a6066426780359066225425a847e8047005c0038203063a0034009826f000a008c02f8155003a00d4871863519e63e2c2e280fa806b000400b8199099e00c64198db31571008e003801300a6007402a80050026008c2af84c300022ce2011c007063a01540008017161613f422885091066225422c8ab10666490492f83d116261aa40de868f018245aa00ec00113ed004e0008013165e007428f853f106a43444198895004601ec25a8054804700740098001165e005c003805500460c0419480bf23f20b0c3218f8b0061008e0008b2f0a3e14fc419801700462c346d981551569008e0008017004a0e3458a8db302aa016a00ec013000200945988b43027e0152009c0050026015400e808308fd007628f8023003a20ca011c0010281007600b8007040612540008025112a02ec19b8f7d0039004e02a801700261254011800a805f00048a84023862600940038203045e438c31a93871db2149c92a81430d45004e000801700d62c8c00981a50a3a14fc4198835112a434401184b5000e00bc1808329017e47e4161864300623e2c03d403180022b2c09f8ad2805f004c0008b2300d6069428e853f106a008c4198895096a4344018802f00f500c603580d9034900be03581a50046434400080171b6605541c24023800200945a1813f0099004e0008b23000a147c29f8833112a004c194850b23f21aa43218055096a11fc00b8071037a0cf40038f57063a080c02c857b0b66089410f8220802701540008b23000a147c29f8833112a12d40098afd002e001c10180011646147c29f8833066e3df444a806b004a00760aa80488027002c0008b23000a147c29f8833002e05546d980011571002e00081ad002d001601f80018016001400e80810046053402a802f00024514194808b078e1ad423f40018026008c1948017000e0534017914504060c6c0008b8708a209743cb90071691000609980008027008c02a8007029a00bc8a280830026022c018402f805e00d40118329069205340128539011600ec27e8611170e130c11f403b800e053402a83c705a21ad45c98505170500d60118055010600bc23f40318652005c3cb864304ba3e2c5aa4001a52e00040e04023829a027200ec0250172001604080048023097461340058016007402a80111876001427e8d30803b002c00e80050022001c00b8f9104ba092200ec017000e056c00580050122280405880408023001427e800700aa005c01286270c12056c0588d55002234cc3e28023219a366c3f685050c363422008c041000d001602a803b1876004c008803b00aa0ccc168800701da04cc00b801d006200140b582f68063005c19e8007040600d200ec03b002200bc00b833d00aa001c101822b003a130c01e84510062361201ec017006b478c8949100803b0ccc1688017045648f400e8db8805f00bc00b401180aa00ec61d80130076015419982d10a3a005c003820301da003429c833d02b600442a080ef078e1e5c41980c70d52190c79b81bb037a4af401a8cf7099600f201ac017000e00ec199815b0022080c19e80550a3a15044198f37037600d416880991add00d628b8047006900ee01d832700aa010c027803b002e001c18d8133004a014468b813920950146012832700aa0c0402e8dbd1b7604fc2618da4809f00ec02a8017064e00bc021c02522e6048c6a2402f8a2e001c02080a3005d00ee012815b1ae500be00385170e1e080c0128539067a011c02080350ad6039c01780790eb5002e019800b029a28442618055008630ec00b8133000e05340ad803b00c2013c28e82b900ca386c0b58a6500a2299a032c2b9018a4344386851d14ba295c182871f0e3a0144043406194a628240b58c3b14c1013e00b800702b600ec0a68055004a145c051850514be281461d804114a100ee0a6804f00760184261805501aa015404183290602001c00b8065027e299c7c881970586288a032c055000e005c0538f9105720c0451582c3017d013e01d80550986013a030c03b00aa0094553813f09862a4a01dc0070a2e028c01d8055000e005c021808308fe010628b8203063604cc19e80470af6) (q (ReplayFast.packedGroup 6 0x4c0138003002200142ec83a1002a000400388652466008c02c4007808200bc0048037005a000c0028027007e0084301801100263ff4005803100b10006020802f001200dc016803500060014013803f004200042ec83a1002a180c009804f266e001c7fe800b09ee41ac219823900a5001e432857d0c6e18e4006800b043a00aa000c5d90002001c02382e7063a498400582ac800f16a4330925503c61b82000c5d9221e000493087bc800b002401380410006004400d4003804e00240208037007e00bc00780070052000c01d8004800f009c0278033000e0e0c00c8f771eca016c6fc400f808a00bc00982fb009e00b40048037007e003c01e801700720e0a00bc02f007e00240228037005a013c009802705f6003c01e801f0c060adc02080250072005c00e80431a821bb402a90948073180c02084130032012c01c40438c060a8c153801d1da2006201ec00f008a00bc00982fb004e00b40048056801f009c0168009008200a4001800f0077010c0244021886a0084333403983f23b5415b803c8033014401c8183266e013400c801500750166012801e80ab01b40358ff2800f001c8538ff100ca4282026c4010b55012e1778930803700b40254017809a006c00b805b2055012e02c8055009601947f94059a152427c0338fec80af0e1c003837f0097018402a40398072002c02592330ade15ac2738476806300fc0178382800f00c47f1805b21390016002800700da01948444055a146016c7f24053805e010436d404d9f6a3ec40358fb68007173c0014001a4f20002024c0550001011e99880008087117400040398576000201ac54d000100ce01980351fd601ac7f84035802e01b48534033a1263f6c02d908e806301840338fea8007181c00185fe805f12dc0004025804a00d2008c607000643c2007c011001d00a630380032561009603780288007009c2fc85a30b42169c012802d000249e48588163097a000c14a8062805b1554000400f801e4242013c553000100962fd8025005201bc02140258b42169422580238062000200fd0911fda005c854401d803e0074036806b1f9d007e8378fcd002e41da00ecfc900b641c200dd02f00da40b2008c01100ba01947ee40119fca01b4845400f9fda017c84f400da2560002001c0030013131c00040038002059400140079fb601747f14005a11e427402f8fea8007000c00480ed000a057426480070aa6155475085ff003a172c2e88189044609144518f868013000c00284c902ba014c00481b10fe2006c2e685cb0a9100260768005096e0bec0ae84c9001a009459c847f05562ae2003c005000612dc25e855303f607f430180568007001c002815d097a000c2a985550a9a0a5420980ed005a3e1c8ec811d24f9001e002815d099212f40018007159e01c42a98fe91fa203fc0f681df1f4a3fbc77c8fba800f001c01280110cf230c2003c25d002235bc33c80248007001400680ed097a12dc264815d05f6154c2aa854d0a8e01dc00786df009a000c5a6807506b208ec3038011007201242ea8e23048a00f4063802f00de011c8474003801e47c403a86df01da0bec101800300b2001c019803924860e847118069003e00f49048072800f08ec32083150011000e07686190006001c1c0917708063e1a003c619000600cc0698039063a16cc1d0868b004e005400f8006801f0134011800f085101de26484bd00ee12ac03a807d0c8205bc8884077899212dc25e807500f201dc0264079a70e19048f8925506b20adc301803880ef0cf495e835b1c250136076825f009901d60ed825d04b2317a01ec03d17fa1ad461a40118022355a026cc07009a00d2003c2ed05c2001a00bc3b5002d01c603a801680df113c00b406d8766005a035c3b1002d019e1d7801680cb0eb400b40618756005a02fc3a9002d01761d2801680b70edc00b4055879e0152019d31500650166171806680af104c01c4055897a456a029c15f1621014628380008017002c000404f8a520002026c25d04a632c2024c5dd0ba200e61e98039002d011e1b28016808b05940004017802e0002021c013006901062648000807f12f4000401782ba2c6a004d27d08260a3a003d321021500160768009000a005a000c041000e000401f8009000200d2020c15b002d00fe0028166803b07f499d81f48017141c1ee800a801b055c003c15508b2001c00e800c800f055c0a98006807300e40478231018500f6357839a807712948b14039811e00e41d983a51fc100e67ec83ad210d00a6014815d164900d6003815d13ed00ce2d581c28063141c93e402f97ea30645a88145184100ae17c82e70006186408c400180020a6a014c0011b2100960008d1102ba2bea011c34525a1006e0938606802f000459b40138002058c14d4005803600040ae8d6702ba004c0ad80050b0212ec0ae8023002e001a011c007000200942ac800100460e440028581063604cc02280cf1086339402b86d30d9e36d425c82e900da16cc351802108ce4bbc13a85b1038e00e476a907120ee41ec1f68c1c804b000440c4023801a001c00ec001129d0016000800502ba1c6c00dc15d000d005e00082cc800b0574002400b8a5213da002c0011a22056c002800d001605340008bb500020c240114005800200140058717000e2c642c3400b8002005c399800b0b0e) (ReplayFast.packedGroup 0 0x12010401f802f005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37279 : (runProg 6 (evenMask 217) (s37279,get4 s37279 0) p37279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7010,(R u1 Z3 1)⟩,⟨Z1065,Z4769,Z1065,Z1065⟩,⟨Z1956,Z5362,Z1956,Z1956⟩,⟨(R Z2676 u120 120),Z6030,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z167 u12 12),Z3861,(R (R Z7731 u64 64) u92 92),(R Z167 u12 12)⟩,⟨Z1322,(R (R Z4864 u56 56) u120 120),Z1322,Z1322⟩,⟨(R Z2157 u44 44),(R (R Z5503 u56 56) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2970,(R Z6224 u74 74),Z2970,Z2970⟩⟩,⟨⟨(R u24 Z372 24),Z4228,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1501 29),(R Z5131 u14 14),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z5619,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u108 Z3086 108),(R Z6502 u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z904,Z4527,Z904,Z904⟩,⟨Z1759,Z5234,Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z5787,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,Z6678,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R Z7285 u74 74),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),Z4790,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,Z5387,Z1976,Z1976⟩,⟨(R Z2755 u56 56),Z6084,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z277,Z3983,Z7785,Z277⟩,⟨Z1369,(R (R Z4900 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u108 Z2217 108),Z5526,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2995,(R Z6278 u75 75),Z2995,Z2995⟩⟩,⟨⟨Z530,(R (R Z4300 u56 56) u120 120),Z530,Z530⟩,⟨Z1553,(R Z5156 u14 14),Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R Z5659 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3195,Z6540,Z3195,Z3195⟩⟩,⟨⟨Z933,Z4595,Z933,Z933⟩,⟨Z1815,Z5266,Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R (R Z5847 u56 56) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3424,(R Z6713 u68 68),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R Z7516 u92 92),(R u1 Z43 1)⟩,⟨(R Z1195 u88 88),Z4812,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2025 103),Z5431,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2786 u120 120),Z6134,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z297,Z4039,(R Z7848 u64 64),Z297⟩,⟨Z1420,(R Z5073 u14 14),Z1420,Z1420⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5555 u56 56) u120 120),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3028,Z6380,Z3028,Z3028⟩⟩,⟨⟨Z724,Z4363,Z724,Z724⟩,⟨(R u93 Z1592 93),(R Z5191 u14 14),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5702 u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3259,Z6580,Z3259,Z3259⟩⟩,⟨⟨Z983,(R (R Z4680 u56 56) u120 120),Z983,Z983⟩,⟨(R u108 Z1846 108),Z5310,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2587 49),(R Z5954 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,(R Z6809 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3820,Z7606,(R u1 Z102 1)⟩,⟨(R (R u24 Z1224 24) u56 56),Z4838,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u103 Z2063 103),Z5461,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2921 113),(R Z6180 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4174 u14 14) u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1484 93),(R Z5096 u14 14),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z5588,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3049,Z6426,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4415,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5210,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),Z5740,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3318,Z6618,Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1001 24),Z4728,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1906 109),(R (R Z5336 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R Z5994 u68 68),Z2628,Z2628⟩,⟨Z3582,(R Z6850 u68 68),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z7030 u64 64),(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),Z4773,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,Z5370,Z1963,Z1963⟩,⟨(R Z2680 u120 120),Z6046,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z7739,(R u65 Z226 65)⟩,⟨Z1329,Z4874,Z1329,Z1329⟩,⟨Z2170,Z5507,Z2170,Z2170⟩,⟨Z2978,(R Z6238 u75 75),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4240 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1507 29),(R Z5137 u14 14),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z5624,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u108 Z3095 108),(R Z6514 u92 92),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z920,(R (R Z4537 u56 56) u120 120),Z920,Z920⟩,⟨Z1763,(R (R Z5243 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z5800,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3373,Z6683,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7323 u75 75),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),Z4796,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2008 103),(R (R Z5404 u56 56) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2768,Z6094,Z2768,Z2768⟩⟩,⟨⟨Z285,Z4001,(R Z7807 u64 64),Z285⟩,⟨Z1382,(R Z5057 u14 14),Z1382,Z1382⟩,⟨(R u108 Z2223 108),Z5531,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2999,Z6350,Z2999,Z2999⟩⟩,⟨⟨(R Z535 u12 12),Z4314,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1557 29),(R Z5163 u14 14),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5666,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3205,Z6552,Z3205,Z3205⟩⟩,⟨⟨Z958,(R (R Z4607 u56 56) u120 120),Z958,Z958⟩,⟨Z1822,Z5282,Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3430,(R Z6740 u68 68),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,Z7541,(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),(R (R Z4822 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2029 103),Z5441,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6148,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z302,Z4047,Z302,Z302⟩,⟨Z1431,(R Z5079 u14 14),Z1431,Z1431⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5568 u56 56) u120 120),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3032,Z6392,Z3032,Z3032⟩⟩,⟨⟨(R Z748 u16 16),Z4375,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z5195,Z1606,Z1606⟩,⟨(R u80 Z2471 80),(R (R Z5713 u56 56) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3291,Z6588,Z3291,Z3291⟩⟩,⟨⟨Z988,Z4692,Z988,Z988⟩,⟨(R u108 Z1852 108),Z5316,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2591 49),(R (R Z5962 u68 68) u74 74),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,(R (R Z6829 u68 68) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R Z7622 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R (R Z4845 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R (R Z5469 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z6196 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4184 u14 14),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1488 93),(R Z5101 u14 14),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z5595,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,Z6434,Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4455 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1729,(R (R Z5218 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u49 Z2505 49),Z5744,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R Z6628 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z1005,(R Z4753 u14 14),Z1005,Z1005⟩,⟨Z1925,Z5341,Z1925,Z1925⟩,⟨(R Z2649 u56 56),(R Z6006 u68 68),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3591,(R Z6860 u68 68),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z7146,(R u1 Z16 1)⟩,⟨Z1102,(R (R Z4780 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1967,(R (R Z5378 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z6060 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z3878,(R Z7747 u64 64),Z247⟩,⟨(R Z1355 u92 92),Z4887,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2179,Z5512,Z2179,Z2179⟩,⟨Z2985,(R Z6254 u75 75),Z2985,Z2985⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4248,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1529 93),(R (R (R Z5144 u14 14) u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6522 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z924,Z4547,Z924,Z924⟩,⟨(R Z1788 u39 39),(R (R Z5254 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2525 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,Z6690,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7376 u64 64) u75 75),Z35⟩,⟨(R u24 Z1155 24),Z4800,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2013 103),(R (R Z5412 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2778,(R Z6106 u75 75),Z2778,Z2778⟩⟩,⟨⟨Z289,Z4013,(R Z7816 u64 64),Z289⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5062 u14 14),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 Z2271 108),(R (R Z5538 u56 56) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3011,Z6362,Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4334,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5177 u14 14),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),(R (R Z5676 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3209,Z6560,Z3209,Z3209⟩⟩,⟨⟨Z967,Z4616,Z967,Z967⟩,⟨Z1830,(R (R Z5299 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R (R Z5863 u56 56) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,(R (R Z6769 u68 68) u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3797,(R Z7545 u64 64),Z88⟩,⟨(R u24 Z1206 24),Z4826,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2045,Z5447,Z2045,Z2045⟩,⟨(R u103 Z2829 103),Z6156,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z321,(R Z4132 u14 14),Z321,Z321⟩,⟨(R Z1438 u12 12),(R Z5085 u14 14),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2298 45),(R (R Z5573 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3038,(R Z6406 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z806 80),Z4382,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5199,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u108 Z2478 108),(R (R Z5721 u56 56) u120 120),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3297,Z6596,Z3297,Z3297⟩⟩,⟨⟨Z993,Z4703,Z993,Z993⟩,⟨(R u108 Z1861 108),(R (R Z5323 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2605 113),(R (R Z5968 u68 68) u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3546,(R (R Z6836 u68 68) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z153,Z3848,(R Z7691 u92 92),Z153⟩,⟨(R u93 Z1293 93),Z4849,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z5479,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,(R Z6204 u74 74),Z2952,Z2952⟩⟩,⟨⟨(R u24 Z356 24),Z4203,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1492 93),(R (R (R Z5111 u14 14) u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z5601,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6442,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4497 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5222,Z1734,Z1734⟩,⟨(R u113 Z2509 113),(R (R Z5748 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3330,Z6660,Z3330,Z3330⟩⟩,⟨⟨Z1009,(R Z4758 u14 14),Z1009,Z1009⟩,⟨Z1940,(R (R Z5348 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2653 u56 56),(R Z6014 u68 68),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3616,(R Z6872 u68 68),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7207 u74 74),(R u65 Z21 65)⟩,⟨Z1114,Z4784,Z1114,Z1114⟩,⟨Z1972,Z5383,Z1972,Z1972⟩,⟨Z2734,Z6070,Z2734,Z2734⟩⟩,⟨⟨Z263,Z3883,(R Z7762 u64 64),Z263⟩,⟨(R (R Z1359 u74 74) u92 92),Z4896,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2209,Z5519,Z2209,Z2209⟩,⟨Z2990,(R Z6262 u75 75),Z2990,Z2990⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4276,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1533 93),(R Z5148 u14 14),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2381,Z5653,Z2381,Z2381⟩,⟨(R Z3179 u64 64),(R (R Z6532 u64 64) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z928,(R (R Z4576 u56 56) u120 120),Z928,Z928⟩,⟨(R u103 Z1798 103),Z5261,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),Z5814,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3417,(R Z6700 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,Z7493,(R u1 Z39 1)⟩,⟨Z1187,Z4806,Z1187,Z1187⟩,⟨(R u103 Z2021 103),Z5418,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2782 u120 120),(R Z6126 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z293,Z4031,(R Z7842 u64 64),Z293⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R (R Z5069 u14 14) u56 56) u120 120),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5547 u56 56) u120 120),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3022,Z6370,Z3022,Z3022⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4351,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),(R (R (R Z5187 u14 14) u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R (R Z5698 u56 56) u120 120),Z2435,Z2435⟩,⟨(R Z3235 u64 64),(R Z6568 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z972,(R (R Z4660 u56 56) u120 120),Z972,Z972⟩,⟨(R Z1839 u44 44),Z5306,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2577 49),(R (R Z5869 u56 56) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3493,(R Z6798 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R Z7582 u92 92),(R u1 Z92 1)⟩,⟨(R u24 Z1213 24),(R (R Z4834 u56 56) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5453,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u103 Z2833 103),(R Z6166 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z332,(R Z4156 u14 14),Z332,Z332⟩,⟨(R u29 Z1472 29),(R Z5091 u14 14),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R (R Z5583 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,Z6414,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4407 u56 56) u120 120),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5206,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z5735,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3314 u120 120),Z6608,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z997,(R (R Z4715 u56 56) u120 120),Z997,Z997⟩,⟨(R u45 Z1880 45),Z5328,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2615 113),(R (R Z5986 u68 68) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3564,(R Z6842 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3855,(R (R Z7711 u64 64) u92 92),(R Z163 u12 12)⟩,⟨Z1310,Z4856,Z1310,Z1310⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨Z2962,(R Z6216 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R u24 Z363 24),Z4211,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1496 93),(R Z5118 u14 14),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z5606,Z2329,Z2329⟩,⟨Z3080,(R Z6494 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨Z1749,Z5226,Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R (R Z5779 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,Z6668,Z3339,Z3339⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4765 u14 14),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1948,Z5357,Z1948,Z1948⟩,⟨Z2669,(R Z6022 u68 68),Z2669,Z2669⟩,⟨Z3633,Z6893,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7014,(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),Z4770,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,Z5363,Z1960,Z1960⟩,⟨(R Z2677 u120 120),(R Z6034 u74 74),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R (R Z7732 u64 64) u92 92),(R u1 Z195 1)⟩,⟨Z1323,Z4869,Z1323,Z1323⟩,⟨(R Z2158 u44 44),(R (R Z5504 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2971,(R Z6226 u74 74),Z2971,Z2971⟩⟩,⟨⟨(R u80 Z381 80),Z4231,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z5134 u14 14) u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),(R (R Z5621 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3089,(R Z6504 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z906,Z4528,Z906,Z906⟩,⟨Z1760,Z5235,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z5796,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3355,Z6680,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R (R Z7286 u64 64) u74 74),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),Z4792,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2004 103),Z5388,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2756 u56 56),Z6086,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z281,Z3986,(R Z7786 u64 64),Z281⟩,⟨Z1370,Z4901,Z1370,Z1370⟩,⟨(R u108 Z2218 108),(R (R Z5528 u56 56) u120 120),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2996,(R Z6280 u75 75),Z2996,Z2996⟩⟩,⟨⟨Z531,Z4304,Z531,Z531⟩,⟨(R u29 Z1554 29),(R Z5158 u14 14),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z5660,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3196,Z6546,Z3196,Z3196⟩⟩,⟨⟨Z934,Z4596,Z934,Z934⟩,⟨Z1818,Z5267,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3425,(R Z6723 u68 68),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,Z7523,(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),Z4813,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2026 103),Z5433,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2787,Z6136,Z2787,Z2787⟩⟩,⟨⟨Z298,Z4040,(R Z7852 u64 64),Z298⟩,⟨Z1424,(R Z5074 u14 14),Z1424,Z1424⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5556,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3029,Z6382,Z3029,Z3029⟩⟩,⟨⟨Z741,Z4367,Z741,Z741⟩,⟨(R u93 Z1593 93),(R Z5192 u14 14),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5703 u56 56) u120 120),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3260,Z6582,Z3260,Z3260⟩⟩,⟨⟨Z984,Z4684,Z984,Z984⟩,⟨Z1847,Z5313,Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R Z5956 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,(R Z6810 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3821,Z7609,(R u1 Z103 1)⟩,⟨(R (R u24 Z1227 24) u56 56),Z4839,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u103 Z2065 103),Z5462,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2927 113),(R Z6182 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z343,(R (R (R Z4175 u14 14) u56 56) u120 120),Z343,Z343⟩,⟨(R u93 Z1485 93),(R (R (R Z5098 u14 14) u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z5591,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3050,Z6428,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4416,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1712,Z5211,Z1712,Z1712⟩,⟨(R u49 Z2498 49),Z5741,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3319,Z6620,Z3319,Z3319⟩⟩,⟨⟨(R u24 Z1002 24),Z4731,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5337,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2642,(R Z5996 u68 68),Z2642,Z2642⟩,⟨Z3585,(R Z6854 u68 68),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z7087,(R u1 Z9 1)⟩,⟨(R u93 Z1083 93),Z4774,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1964,Z5371,Z1964,Z1964⟩,⟨Z2681,Z6050,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7740 u64 64),(R u65 Z232 65)⟩,⟨Z1342,Z4875,Z1342,Z1342⟩,⟨(R u108 Z2173 108),Z5508,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2979,(R Z6242 u75 75),Z2979,Z2979⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4243,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1509 29),(R Z5139 u14 14),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),(R (R Z5634 u56 56) u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6516 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z921,(R (R Z4538 u56 56) u120 120),Z921,Z921⟩,⟨Z1765,Z5244,Z1765,Z1765⟩,⟨Z2522,Z5801,Z2522,Z2522⟩,⟨Z3375,Z6684,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7354 u75 75),(R u65 Z30 65)⟩,⟨Z1148,Z4797,Z1148,Z1148⟩,⟨(R u103 Z2009 103),Z5405,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2769,(R Z6098 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z286,Z4003,Z7810,Z286⟩,⟨Z1383,(R Z5058 u14 14),Z1383,Z1383⟩,⟨Z2229,Z5532,Z2229,Z2229⟩,⟨Z3005,Z6352,Z3005,Z3005⟩⟩,⟨⟨(R Z536 u12 12),Z4316,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1565 29),(R (R (R Z5174 u14 14) u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),(R (R Z5668 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3206,Z6554,Z3206,Z3206⟩⟩,⟨⟨Z959,(R (R Z4608 u56 56) u120 120),Z959,Z959⟩,⟨Z1824,Z5283,Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R (R Z5857 u56 56) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R (R Z6747 u64 64) u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,Z7542,(R u65 Z68 65)⟩,⟨Z1200,Z4823,Z1200,Z1200⟩,⟨Z2030,Z5442,Z2030,Z2030⟩,⟨(R Z2813 u39 39),Z6150,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z305,(R Z4124 u14 14),Z305,Z305⟩,⟨(R Z1434 u12 12),(R Z5081 u14 14),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5569,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3034,Z6394,Z3034,Z3034⟩⟩,⟨⟨(R Z776 u75 75),Z4376,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5196,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u108 Z2473 108),Z5714,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3293,Z6590,Z3293,Z3293⟩⟩,⟨⟨Z989,(R (R Z4694 u56 56) u120 120),Z989,Z989⟩,⟨(R u108 Z1855 108),Z5317,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2602 113),(R (R Z5963 u68 68) u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3519,(R (R Z6830 u68 68) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7625,(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z4846,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2090 45),Z5474,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2939 113),(R Z6198 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z347,(R Z4188 u14 14),Z347,Z347⟩,⟨(R u93 Z1489 93),(R Z5102 u14 14),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z5596,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3056,Z6436,Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4460,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,Z5219,Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z5745,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,Z6654,Z3326,Z3326⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4755 u14 14),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1930,Z5342,Z1930,Z1930⟩,⟨(R Z2650 u56 56),(R Z6008 u68 68),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3613,(R Z6861 u68 68),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,Z7150,(R u1 Z18 1)⟩,⟨(R u24 Z1107 24),Z4781,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1968,Z5379,Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z6062,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z250,Z3879,Z7757,Z250⟩,⟨(R (R Z1356 u74 74) u92 92),Z4888,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2187 u74 74),Z5514,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2987,(R Z6256 u75 75),Z2987,Z2987⟩⟩,⟨⟨Z469,Z4251,Z469,Z469⟩,⟨(R u93 Z1530 93),(R Z5145 u14 14),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z5644,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6524 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z925,Z4548,Z925,Z925⟩,⟨Z1789,Z5255,Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3390,Z6692,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R (R Z7387 u64 64) u75 75),(R u1 Z36 1)⟩,⟨(R u24 Z1158 24),Z4801,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2015 103),(R (R Z5414 u56 56) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2779,Z6114,Z2779,Z2779⟩⟩,⟨⟨Z290,Z4023,(R Z7817 u64 64),Z290⟩,⟨(R Z1408 u92 92),(R Z5063 u14 14),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5539,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3016,Z6366,Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4336,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R (R (R Z5179 u14 14) u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5679,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3211,Z6562,Z3211,Z3211⟩⟩,⟨⟨Z968,Z4620,Z968,Z968⟩,⟨Z1831,Z5302,Z1831,Z1831⟩,⟨(R u113 Z2558 113),(R (R Z5864 u56 56) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,(R (R Z6770 u68 68) u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R Z7556 u64 64),(R u1 Z89 1)⟩,⟨(R u24 Z1207 24),Z4827,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2048,(R (R Z5450 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u103 Z2830 103),Z6158,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4133 u14 14),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1468 29),(R Z5086 u14 14),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R (R Z5577 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3042,(R Z6408 u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4383,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5201,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5723,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3303,(R Z6598 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R u24 Z994 24),Z4707,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1867 u68 68),Z5324,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2612 113),(R Z5974 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3547,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z154,Z3850,(R Z7697 u92 92),Z154⟩,⟨(R u93 Z1299 93),Z4850,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R (R Z5490 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,(R Z6210 u74 74),Z2953,Z2953⟩⟩,⟨⟨Z357,Z4204,Z357,Z357⟩,⟨(R u93 Z1493 93),(R Z5112 u14 14),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z5603,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6444,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4498 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5223,Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R (R Z5749 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3331,Z6662,Z3331,Z3331⟩⟩,⟨⟨Z1019,(R Z4761 u14 14),Z1019,Z1019⟩,⟨Z1943,Z5353,Z1943,Z1943⟩,⟨(R Z2654 u56 56),(R Z6016 u68 68),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3618,(R (R Z6873 u64 64) u68 68),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R Z7219 u74 74),(R u65 Z22 65)⟩,⟨Z1127,Z4785,Z1127,Z1127⟩,⟨Z1973,Z5384,Z1973,Z1973⟩,⟨Z2743,Z6078,Z2743,Z2743⟩⟩,⟨⟨(R Z268 u14 14),Z3885,Z7770,(R Z268 u14 14)⟩,⟨Z1360,Z4897,Z1360,Z1360⟩,⟨(R Z2210 u44 44),Z5521,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2991,(R Z6270 u75 75),Z2991,Z2991⟩⟩,⟨⟨(R Z483 u12 12),Z4280,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1534 93),(R (R (R Z5153 u14 14) u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z5656,Z2382,Z2382⟩,⟨(R Z3180 u64 64),Z6534,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z930,Z4580,Z930,Z930⟩,⟨(R u103 Z1808 103),Z5262,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),Z5815,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3418,Z6704,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,Z7495,(R u1 Z40 1)⟩,⟨Z1191,(R (R Z4809 u56 56) u120 120),Z1191,Z1191⟩,⟨(R u103 Z2022 103),Z5421,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2783 u120 120),(R Z6128 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z294,(R (R Z4034 u56 56) u120 120),Z7844,Z294⟩,⟨(R Z1412 u75 75),(R Z5070 u14 14),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5548,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3023,Z6371,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4354 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z5188 u14 14) u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5699,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3242,Z6570,Z3242,Z3242⟩⟩,⟨⟨Z979,Z4667,Z979,Z979⟩,⟨(R Z1840 u44 44),(R (R Z5307 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2578 49),(R (R Z5870 u56 56) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,(R Z6803 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R (R Z7587 u64 64) u92 92),(R u1 Z99 1)⟩,⟨(R u24 Z1215 24),Z4835,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2057 103),Z5457,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2835 u120 120),(R Z6168 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4164 u14 14),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1475 29),(R Z5092 u14 14),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),Z5584,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3046,Z6416,Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4408 u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5207,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z5736,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3315 u120 120),Z6610,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z998,(R (R Z4716 u56 56) u120 120),Z998,Z998⟩,⟨(R Z1894 u39 39),Z5330,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,(R Z6846 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3856,(R Z7718 u92 92),Z164⟩,⟨Z1311,Z4857,Z1311,Z1311⟩,⟨Z2154,(R (R Z5495 u56 56) u120 120),Z2154,Z2154⟩,⟨Z2964,(R Z6218 u74 74),Z2964,Z2964⟩⟩,⟨⟨(R u24 Z365 24),Z4212,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1497 93),(R (R (R Z5123 u14 14) u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),(R (R Z5613 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u108 Z3081 108),(R Z6496 u92 92),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z894,Z4511,Z894,Z894⟩,⟨Z1751,(R (R Z5231 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2514 113),(R (R Z5783 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3341,(R Z6672 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z4766 u14 14),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1950,(R (R Z5359 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2670,(R Z6024 u68 68),Z2670,Z2670⟩,⟨Z3635,(R Z6900 u64 64),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7015 u64 64),(R u1 Z6 1)⟩,⟨(R u93 Z1076 93),Z4771,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1961,Z5366,Z1961,Z1961⟩,⟨Z2678,(R Z6036 u74 74),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z207 1),Z3868,Z7733,(R u1 Z207 1)⟩,⟨Z1326,(R (R Z4872 u56 56) u120 120),Z1326,Z1326⟩,⟨(R Z2159 u44 44),(R (R Z5505 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2973,(R Z6228 u74 74),Z2973,Z2973⟩⟩,⟨⟨Z383,Z4232,Z383,Z383⟩,⟨(R u29 Z1504 29),(R Z5135 u14 14),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z5622,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u108 Z3090 108),(R Z6510 u92 92),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z907,Z4531,Z907,Z907⟩,⟨Z1761,Z5236,Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R (R Z5798 u56 56) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,Z6681,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R (R Z7291 u64 64) u74 74),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),Z4794,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2006 103),Z5389,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2757 u56 56),Z6090,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z282,Z3990,Z7789,Z282⟩,⟨Z1376,Z4902,Z1376,Z1376⟩,⟨(R u108 Z2220 108),Z5529,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2997,(R Z6288 u75 75),Z2997,Z2997⟩⟩,⟨⟨(R Z533 u12 12),Z4311,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1555 29),(R (R (R Z5161 u14 14) u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z5661,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3198,Z6548,Z3198,Z3198⟩⟩,⟨⟨Z936,Z4599,Z936,Z936⟩,⟨Z1819,Z5278,Z1819,Z1819⟩,⟨(R u113 Z2551 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3427,(R Z6728 u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,Z7531,(R u1 Z45 1)⟩,⟨(R Z1197 u88 88),Z4816,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2027 103),Z5434,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2805,Z6138,Z2805,Z2805⟩⟩,⟨⟨Z299,Z4043,Z299,Z299⟩,⟨Z1426,(R Z5076 u14 14),Z1426,Z1426⟩,⟨(R u108 Z2285 108),Z5557,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3030,Z6386,Z3030,Z3030⟩⟩,⟨⟨(R Z745 u16 16),Z4368,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),Z5193,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5704 u56 56) u120 120),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3261,Z6584,Z3261,Z3261⟩⟩,⟨⟨Z985,Z4687,Z985,Z985⟩,⟨(R u108 Z1849 108),Z5314,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2589 49),(R Z5958 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3503,(R Z6812 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7610,(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z4840,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2071,Z5463,Z2071,Z2071⟩,⟨(R u113 Z2928 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4176 u14 14) u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1486 93),(R Z5099 u14 14),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z5593,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,Z6430,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4419,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1723,Z5212,Z1723,Z1723⟩,⟨(R u49 Z2500 49),Z5742,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3320,Z6622,Z3320,Z3320⟩⟩,⟨⟨Z1003,Z4732,Z1003,Z1003⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5338,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2644,(R Z5998 u68 68),Z2644,Z2644⟩,⟨Z3586,(R (R Z6855 u64 64) u68 68),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R Z7120 u92 92),(R u1 Z11 1)⟩,⟨Z1095,Z4775,Z1095,Z1095⟩,⟨Z1965,Z5373,Z1965,Z1965⟩,⟨(R u49 Z2682 49),Z6052,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,Z7742,(R u65 Z233 65)⟩,⟨Z1351,(R (R Z4885 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u108 Z2174 108),Z5510,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2983,(R Z6244 u75 75),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z408 1),Z4244,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1527 93),(R Z5141 u14 14),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z5635,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6518 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z922,(R (R Z4539 u56 56) u120 120),Z922,Z922⟩,⟨(R Z1786 u39 39),Z5245,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2523 49),(R (R Z5803 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3382,(R Z6686 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7356 u75 75),(R u65 Z32 65)⟩,⟨(R u24 Z1151 24),Z4798,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2010 103),Z5407,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2770,(R Z6100 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z287,Z4009,(R Z7811 u64 64),Z287⟩,⟨Z1401,(R Z5060 u14 14),Z1401,Z1401⟩,⟨(R Z2241 u75 75),Z5533,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3006,(R Z6358 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R Z537 u12 12),Z4319,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1566 29),(R Z5175 u14 14),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5669,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3207,Z6556,Z3207,Z3207⟩⟩,⟨⟨Z960,Z4612,Z960,Z960⟩,⟨Z1825,(R (R Z5294 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R (R Z5858 u56 56) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R (R Z6758 u68 68) u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,Z7543,(R u65 Z71 65)⟩,⟨(R u24 Z1203 24),Z4824,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2041,Z5443,Z2041,Z2041⟩,⟨(R u103 Z2827 103),Z6152,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z308,(R Z4128 u14 14),Z308,Z308⟩,⟨(R Z1436 u12 12),(R Z5082 u14 14),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u108 Z2289 108),Z5570,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3035,(R Z6398 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4377,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u80 Z1642 80),Z5197,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5715,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3294,Z6592,Z3294,Z3294⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4695 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1856,Z5318,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R (R Z5964 u68 68) u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3524,(R (R Z6831 u68 68) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3843,(R Z7688 u92 92),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1287 93),Z4847,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R (R Z5477 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R Z6200 u74 74),Z2942,Z2942⟩⟩,⟨⟨Z353,Z4195,Z353,Z353⟩,⟨(R u93 Z1490 93),(R Z5108 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z5598,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3061,Z6438,Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4476,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z5220,Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z5746,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,Z6656,Z3327,Z3327⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4756 u14 14),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1936,Z5343,Z1936,Z1936⟩,⟨(R Z2651 u56 56),(R Z6010 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3614,(R (R Z6862 u64 64) u68 68),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7151 u64 64),(R u65 Z19 65)⟩,⟨(R u24 Z1108 24),Z4782,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1969,Z5380,Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z6066,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z259,Z3880,(R Z7758 u64 64),Z259⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z4890 u56 56) u120 120),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨Z2189,(R (R Z5517 u56 56) u120 120),Z2189,Z2189⟩,⟨Z2988,(R Z6258 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z479,Z4252,Z479,Z479⟩,⟨(R u93 Z1531 93),(R Z5146 u14 14),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6526 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,Z4556,Z926,Z926⟩,⟨(R Z1791 u39 39),Z5258,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2527 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3412,Z6694,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R Z7390 u75 75),(R u1 Z37 1)⟩,⟨Z1167,Z4802,Z1167,Z1167⟩,⟨(R u103 Z2016 103),Z5416,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2780,Z6118,Z2780,Z2780⟩⟩,⟨⟨Z291,Z4024,Z7835,Z291⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5066 u14 14),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 Z2274 108),Z5540,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3018,Z6368,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4343,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5181 u14 14),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5689 u56 56) u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3232 u64 64),Z6564,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z969,Z4655,Z969,Z969⟩,⟨Z1834,(R (R Z5303 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2575,(R (R Z5865 u56 56) u120 120),Z2575,Z2575⟩,⟨Z3489,(R (R Z6771 u68 68) u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z7559,(R u1 Z90 1)⟩,⟨(R u24 Z1209 24),Z4829,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5451,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2831,Z6160,Z2831,Z2831⟩⟩,⟨⟨(R Z323 u39 39),(R Z4136 u14 14),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1469 29),(R Z5087 u14 14),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),(R (R Z5581 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,Z6410,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4396,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5204 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5724,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R Z3311 u120 120),(R Z6600 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4711 u56 56) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1871,Z5325,Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R Z5978 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3550,(R Z6839 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z160,Z3852,(R Z7699 u92 92),Z160⟩,⟨Z1304,Z4852,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5491,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2958,(R Z6212 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u24 Z359 24),Z4207,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1494 93),(R Z5113 u14 14),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R (R Z5604 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6446 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4499 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z5224,Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z5750,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3333,Z6664,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4763 u14 14),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1946,Z5354,Z1946,Z1946⟩,⟨Z2662,(R Z6018 u68 68),Z2662,Z2662⟩,⟨Z3619,(R Z6876 u68 68),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R Z7266 u74 74),(R u65 Z23 65)⟩,⟨Z1140,Z4787,Z1140,Z1140⟩,⟨Z1974,Z5385,Z1974,Z1974⟩,⟨Z2752,Z6080,Z2752,Z2752⟩⟩,⟨⟨Z270,(R Z3980 u14 14),Z7774,Z270⟩,⟨Z1363,(R (R Z4898 u56 56) u120 120),Z1363,Z1363⟩,⟨(R Z2211 u44 44),Z5522,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2993,(R Z6272 u75 75),Z2993,Z2993⟩⟩,⟨⟨Z524,Z4292,Z524,Z524⟩,⟨(R u93 Z1535 93),(R Z5154 u14 14),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z5657,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),Z6536,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z931,Z4588,Z931,Z931⟩,⟨(R u103 Z1809 103),(R (R Z5264 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),Z5816,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3420,(R Z6708 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7500 u64 64),(R u1 Z41 1)⟩,⟨Z1192,Z4810,Z1192,Z1192⟩,⟨(R u103 Z2023 103),(R (R Z5427 u56 56) u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2784 u120 120),Z6130,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z295,(R (R Z4035 u56 56) u120 120),Z7846,Z295⟩,⟨Z1414,(R Z5071 u14 14),Z1414,Z1414⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5549,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3025,Z6372,Z3025,Z3025⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4356 u56 56) u120 120),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5189 u14 14) u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5700,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3245,Z6572,Z3245,Z3245⟩⟩,⟨⟨Z980,Z4675,Z980,Z980⟩,⟨(R Z1843 u44 44),(R (R Z5308 u56 56) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2579 49),(R (R Z5871 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,(R (R Z6805 u64 64) u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,Z7589,(R u1 Z100 1)⟩,⟨(R u24 Z1218 24),Z4836,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2058 103),Z5458,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2893,(R (R Z6172 u74 74) u75 75),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z336 103),(R Z4168 u14 14),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1476 29),(R Z5093 u14 14),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),Z5586,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3047,Z6418,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4412,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5208,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),Z5737,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3316 u120 120),Z6612,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z999,(R (R Z4719 u56 56) u120 120),Z999,Z999⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5333,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),(R Z5990 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3575,(R (R Z6847 u64 64) u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3857,(R (R Z7722 u64 64) u92 92),(R Z165 u12 12)⟩,⟨Z1317,Z4858,Z1317,Z1317⟩,⟨Z2155,(R (R Z5499 u56 56) u120 120),Z2155,Z2155⟩,⟨Z2965,(R Z6220 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z366,Z4220,Z366,Z366⟩,⟨(R u93 Z1498 93),(R Z5127 u14 14),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z5614,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3083,(R Z6498 u92 92),Z3083,Z3083⟩⟩,⟨⟨Z900,Z4512,Z900,Z900⟩,⟨Z1756,Z5232,Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R (R Z5784 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,Z6674,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4767 u14 14),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1951,Z5360,Z1951,Z1951⟩,⟨Z2674,(R (R Z6026 u64 64) u68 68),Z2674,Z2674⟩,⟨Z3637,Z6951,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7029,(R u1 Z7 1)⟩,⟨(R u93 Z1077 93),Z4772,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,(R (R Z5369 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2679 u120 120),(R Z6038 u75 75),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,Z7735,(R u65 Z221 65)⟩,⟨Z1327,Z4873,Z1327,Z1327⟩,⟨(R u108 Z2164 108),Z5506,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2976,(R (R Z6232 u64 64) u74 74),Z2976,Z2976⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4239 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1505 29),(R Z5136 u14 14),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5623,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u108 Z3092 108),(R Z6512 u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z908,Z4535,Z908,Z908⟩,⟨Z1762,Z5238,Z1762,Z1762⟩,⟨(R u113 Z2520 113),Z5799,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3359,Z6682,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7312 u75 75),(R u65 Z28 65)⟩,⟨Z1146,(R (R Z4795 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u103 Z2007 103),(R (R Z5399 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2758 u56 56),Z6092,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z283,Z4000,Z7806,Z283⟩,⟨Z1380,Z4903,Z1380,Z1380⟩,⟨(R u108 Z2221 108),Z5530,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2998,(R (R Z6292 u64 64) u75 75),Z2998,Z2998⟩⟩,⟨⟨(R Z534 u12 12),Z4312,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1556 29),(R Z5162 u14 14),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z5662,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3201,Z6550,Z3201,Z3201⟩⟩,⟨⟨Z957,Z4603,Z957,Z957⟩,⟨Z1821,(R (R Z5281 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z5852,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3428,(R (R Z6730 u64 64) u68 68),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z61,Z3773,Z7540,Z61⟩,⟨(R Z1198 u88 88),Z4817,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2028 103),(R (R Z5439 u56 56) u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2809 u56 56),Z6146,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,⟨Z1428,(R Z5078 u14 14),Z1428,Z1428⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5558,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3031,Z6390,Z3031,Z3031⟩⟩,⟨⟨(R Z747 u16 16),Z4372,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),Z5194,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5705,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3263,Z6586,Z3263,Z3263⟩⟩,⟨⟨Z986,Z4688,Z986,Z986⟩,⟨Z1850,Z5315,Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z5960 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3505,(R (R Z6817 u64 64) u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R Z7611 u64 64),(R u65 Z126 65)⟩,⟨Z1278,Z4842,Z1278,Z1278⟩,⟨(R Z2082 u120 120),Z5464,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2933 113),(R Z6194 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4180 u14 14),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1487 93),(R Z5100 u14 14),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,Z6432,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z827 80),Z4428,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1727,Z5213,Z1727,Z1727⟩,⟨(R u49 Z2502 49),(R (R Z5743 u56 56) u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3321,Z6624,Z3321,Z3321⟩⟩,⟨⟨Z1004,(R Z4751 u14 14),Z1004,Z1004⟩,⟨Z1924,Z5339,Z1924,Z1924⟩,⟨Z2648,(R Z6000 u68 68),Z2648,Z2648⟩,⟨Z3589,(R Z6857 u68 68),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R (R Z7127 u64 64) u92 92),(R u1 Z15 1)⟩,⟨(R u24 Z1099 24),Z4777,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1966,Z5375,Z1966,Z1966⟩,⟨(R u49 Z2693 49),(R Z6058 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z244,Z3877,Z7746,Z244⟩,⟨(R (R Z1354 u74 74) u92 92),Z4886,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2176 108),Z5511,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2984,(R (R Z6252 u75 75) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z420 1),Z4247,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1528 93),(R Z5142 u14 14),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),(R (R Z5639 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6520 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z923,(R (R Z4540 u56 56) u120 120),Z923,Z923⟩,⟨(R Z1787 u39 39),Z5249,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2524 49),Z5804,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3384,(R Z6688 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R Z7371 u75 75),(R u65 Z34 65)⟩,⟨(R u24 Z1154 24),Z4799,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2011 103),(R (R Z5408 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2777,(R Z6102 u74 74),Z2777,Z2777⟩⟩,⟨⟨Z288,Z4012,Z7815,Z288⟩,⟨Z1404,(R Z5061 u14 14),Z1404,Z1404⟩,⟨(R u108 Z2270 108),Z5535,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3009,(R Z6360 u92 92),Z3009,Z3009⟩⟩,⟨⟨Z618,Z4333,Z618,Z618⟩,⟨(R u29 Z1567 29),(R Z5176 u14 14),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z5673,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3208,Z6558,Z3208,Z3208⟩⟩,⟨⟨Z962,Z4615,Z962,Z962⟩,⟨Z1828,Z5295,Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R (R Z6766 u68 68) u75 75),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3795,Z7544,(R (R Z87 u68 68) u74 74)⟩,⟨(R u24 Z1204 24),Z4825,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2043,Z5445,Z2043,Z2043⟩,⟨Z2828,Z6154,Z2828,Z2828⟩⟩,⟨⟨Z314,(R Z4130 u14 14),Z314,Z314⟩,⟨(R Z1437 u12 12),(R (R (R Z5084 u14 14) u56 56) u120 120),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2297 45),Z5571,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,(R Z6400 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u80 Z805 80),Z4381,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1648 80),Z5198,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2477 80),Z5718,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3296,Z6594,Z3296,Z3296⟩⟩,⟨⟨Z992,(R (R Z4696 u56 56) u120 120),Z992,Z992⟩,⟨(R u108 Z1858 108),Z5320,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2604 113),(R (R Z5966 u68 68) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3545,(R (R Z6833 u68 68) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z148,Z3847,(R Z7689 u92 92),Z148⟩,⟨(R u93 Z1292 93),Z4848,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z5478,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z6202 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z354,Z4196,Z354,Z354⟩,⟨(R u93 Z1491 93),(R Z5109 u14 14),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z5599,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,Z6440,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,Z5221,Z1733,Z1733⟩,⟨(R u113 Z2508 113),(R (R Z5747 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,Z6658,Z3328,Z3328⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4757 u14 14),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1937,Z5345,Z1937,Z1937⟩,⟨Z2652,(R Z6012 u68 68),Z2652,Z2652⟩,⟨Z3615,(R Z6871 u68 68),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,Z7165,(R u65 Z20 65)⟩,⟨(R u24 Z1111 24),Z4783,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1971,Z5381,Z1971,Z1971⟩,⟨Z2731,Z6068,Z2731,Z2731⟩⟩,⟨⟨Z260,Z3881,Z7761,Z260⟩,⟨(R Z1358 u74 74),(R (R Z4894 u56 56) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2205,Z5518,Z2205,Z2205⟩,⟨Z2989,(R Z6260 u75 75),Z2989,Z2989⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4258,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1532 93),(R Z5147 u14 14),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3158,(R Z6528 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z927,Z4568,Z927,Z927⟩,⟨(R u103 Z1796 103),Z5259,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3413,Z6696,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R Z7490 u92 92),(R u1 Z38 1)⟩,⟨Z1186,Z4804,Z1186,Z1186⟩,⟨(R u103 Z2019 103),Z5417,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2781 u120 120),Z6120,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z292,Z4027,(R Z7841 u64 64),Z292⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z5067 u14 14),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5542,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3021,Z6369,Z3021,Z3021⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4347,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R (R (R Z5183 u14 14) u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3234 u64 64),(R Z6566 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4659 u56 56) u120 120),Z970,Z970⟩,⟨Z1837,Z5305,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z5868,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R (R Z6773 u68 68) u75 75),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R Z7580 u92 92),(R u1 Z91 1)⟩,⟨(R u24 Z1212 24),Z4831,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5452,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u103 Z2832 103),Z6162,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z329,(R Z4152 u14 14),Z329,Z329⟩,⟨(R u29 Z1471 29),(R Z5090 u14 14),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),(R (R Z5582 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3044,Z6412,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4406 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5205,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2481 80),(R (R Z5734 u56 56) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3313,Z6606,Z3313,Z3313⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4712 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1879 45),Z5327,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),(R Z5980 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3555,(R Z6840 u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3854,(R Z7706 u92 92),(R Z162 u12 12)⟩,⟨Z1307,(R (R Z4855 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2133,Z5492,Z2133,Z2133⟩,⟨Z2959,(R Z6214 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z360,Z4208,Z360,Z360⟩,⟨(R u93 Z1495 93),(R Z5114 u14 14),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z5605,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3079,(R Z6448 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4500 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z5225,Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R (R Z5757 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3334,Z6666,Z3334,Z3334⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R (R Z4764 u14 14) u56 56) u120 120),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1947,Z5356,Z1947,Z1947⟩,⟨Z2663,(R Z6020 u68 68),Z2663,Z2663⟩,⟨Z3632,(R (R Z6882 u64 64) u68 68),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R (R Z7271 u64 64) u74 74),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),Z4789,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,(R (R Z5386 u56 56) u120 120),Z1975,Z1975⟩,⟨Z2754,Z6082,Z2754,Z2754⟩⟩,⟨⟨Z276,Z3981,(R Z7775 u64 64),Z276⟩,⟨Z1368,(R (R Z4899 u56 56) u120 120),Z1368,Z1368⟩,⟨(R Z2212 u44 44),Z5523,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2994,(R Z6274 u75 75),Z2994,Z2994⟩⟩,⟨⟨Z525,(R (R Z4298 u56 56) u120 120),Z525,Z525⟩,⟨(R u93 Z1536 93),(R Z5155 u14 14),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),Z5658,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3182 u64 64),Z6538,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z932,Z4593,Z932,Z932⟩,⟨(R u103 Z1810 103),Z5265,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2532 49),(R (R Z5843 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3422,(R Z6712 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7514 u92 92),(R u1 Z42 1)⟩,⟨Z1193,Z4811,Z1193,Z1193⟩,⟨(R u103 Z2024 103),Z5429,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2785,Z6132,Z2785,Z2785⟩⟩,⟨⟨Z296,(R (R Z4036 u56 56) u120 120),(R Z7847 u64 64),Z296⟩,⟨Z1417,(R Z5072 u14 14),Z1417,Z1417⟩,⟨(R u108 Z2282 108),Z5552,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3026,Z6378,Z3026,Z3026⟩⟩,⟨⟨(R Z722 u74 74),Z4359,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u93 Z1591 93),(R Z5190 u14 14),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5701,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3258,Z6578,Z3258,Z3258⟩⟩,⟨⟨Z982,(R (R Z4679 u56 56) u120 120),Z982,Z982⟩,⟨Z1845,(R (R Z5309 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z5879,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,(R (R Z6807 u68 68) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,Z7597,(R u1 Z101 1)⟩,⟨(R u24 Z1222 24),Z4837,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u103 Z2060 103),(R (R Z5460 u56 56) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u49 Z2895 49),(R Z6178 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4173 u14 14) u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1483 29),(R Z5095 u14 14),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z5587,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3048,Z6420,Z3048,Z3048⟩⟩,⟨⟨(R u80 Z817 80),Z4413,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5209,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z5739 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3317,Z6614,Z3317,Z3317⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z4720 u56 56) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1905 109),Z5334,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R Z5992 u68 68),Z2626,Z2626⟩,⟨Z3581,(R Z6848 u68 68),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3860,(R Z7725 u92 92),(R Z166 u12 12)⟩,⟨Z1321,Z4862,Z1321,Z1321⟩,⟨Z2156,Z5502,Z2156,Z2156⟩,⟨Z2968,(R Z6222 u74 74),Z2968,Z2968⟩⟩,⟨⟨(R u24 Z369 24),Z4227,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1499 93),(R Z5129 u14 14),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z5618,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u108 Z3084 108),(R Z6500 u92 92),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z903,Z4519,Z903,Z903⟩,⟨Z1757,Z5233,Z1757,Z1757⟩,⟨(R u113 Z2516 113),(R (R Z5785 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,Z6676,Z3352,Z3352⟩⟩,⟨⟨Z1042,Z4768,Z1042,Z1042⟩,⟨Z1954,Z5361,Z1954,Z1954⟩,⟨(R Z2675 u120 120),(R (R Z6028 u64 64) u68 68),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3639,(R (R Z6991 u64 64) u92 92),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37279 ok37279)
