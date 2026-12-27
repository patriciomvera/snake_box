import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s17481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008898681950699560) (lf 57349) (lf 57349)) (node (lf 35736342700049) (lf 90167336108068) (lf 35736342700049) (lf 35736342700049)) (lf 53332287348821) (lf 734172511369134104)) (node (node (lf 84122371432583) (lf 116553870213174) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622125) (lf 6510338135) (lf 1135024764781297750)) (node (node (lf 44533509398543) (lf 6789149491433807593480) (lf 44533509398543) (lf 44533509398543)) (lf 11585104750432842235930) (lf 1024097) (lf 9297861658262689251352)) (node (node (lf 18143619768329) (lf 82468741054486) (lf 18143619768329) (lf 18143619768329)) (lf 1663051) (lf 3359035) (lf 918820090991345692))) (node (node (node (lf 1335443) (lf 954857684640202796) (lf 1335443) (lf 1335443)) (node (lf 810742502202319010) (lf 1098979471933243440) (lf 810742502202319010) (lf 810742502202319010)) (lf 103971162662587912732344344) (lf 810737553593761820)) (node (node (lf 7379454317793767399558) (lf 954875276826345536) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 64325255864341) (lf 1925283) (lf 79167924453392)) (node (node (lf 9731932296) (lf 666609712812425228) (lf 9731932296) (lf 9731932296)) (lf 565315) (lf 3457297) (lf 810731499434704920)) (node (node (lf 84628054252200188107210760) (lf 90163174998048) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1622158) (lf 3260743) (lf 9298167905236374257692))) (node (node (node (lf 11074117765) (lf 123151745204270) (lf 11074117765) (lf 11074117765)) (lf 31339370061833) (lf 761939) (lf 1134999476013858856)) (node (node (lf 112710479093899) (lf 8265096220299510841420) (lf 112710479093899) (lf 112710479093899)) (lf 30239992635415) (lf 1679533) (lf 7379508356586416799760)) (node (node (lf 99516339626131) (lf 1098955282677628940) (lf 99516339626131) (lf 99516339626131)) (lf 918844288368394372) (lf 3473695) (lf 8265042148516679974936)) (node (node (lf 1286173) (lf 134148203610144) (lf 1286173) (lf 1286173)) (lf 1744981) (lf 3342681) (lf 1135006070465789982))) (node (node (node (lf 10134610055) (lf 918833285130797108) (lf 10134610055) (lf 10134610055)) (lf 11068316686594672508964) (lf 8389369941) (lf 1135006073083625524)) (node (node (lf 25840603766799) (lf 630578716770140168) (lf 25840603766799) (lf 25840603766799)) (lf 35737953542169) (lf 138554908754132) (lf 9298059812248247402512)) (node (node (lf 30238650343447) (lf 972855590743834638) (lf 30238650343447) (lf 30238650343447)) (lf 48933703852103) (lf 3457325) (lf 954848888546902044)) (node (node (lf 18144022470681) (lf 828752495148138532) (lf 18144022470681) (lf 18144022470681)) (lf 9003002018649834406084) (lf 3375485) (lf 1008922871206674462)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298113868637915480104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87045020344130017658339344) (lf 882796790993518630) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 53332287348761) (lf 810737553325326360)) (node (node (lf 110511187370119) (lf 1008916274136809526) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622097) (lf 6510288977) (lf 684626312492679184)) (node (node (lf 26940249612301) (lf 828737101985349640) (lf 26940249612301) (lf 26940249612301)) (lf 8389140541) (lf 3195139) (lf 963853888912605208)) (node (node (lf 48929945346057) (lf 738672805482364950) (lf 48929945346057) (lf 48929945346057)) (lf 1679437) (lf 3506491) (lf 1134992876326354972))) (node (node (node (lf 1409359877) (lf 7527172396562072010796) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 118754638495792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123709622509769) (lf 1008895937198424092)) (node (node (lf 13624270987) (lf 963886874261880896) (lf 13624270987) (lf 13624270987)) (lf 93091568025198314593337364) (lf 7852564517) (lf 6346436645261274316816)) (node (node (lf 115458788458643) (lf 828739301008474124) (lf 115458788458643) (lf 115458788458643)) (lf 1663171) (lf 3277079) (lf 9297969744653746339864)) (node (node (lf 119309428007063) (lf 90165322481696) (lf 119309428007063) (lf 119309428007063)) (lf 53331750395921) (lf 3178833) (lf 1008898681950502942))) (node (node (node (lf 1105927) (lf 123151745286190) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 680011) (lf 1008900885470511148)) (node (node (lf 95118293082253) (lf 8265105231896812109908) (lf 95118293082253) (lf 95118293082253)) (lf 1396146674501730326) (lf 2007283) (lf 79169132609552)) (node (node (lf 99516339658901) (lf 747675606019473422) (lf 99516339658901) (lf 99516339658901)) (lf 12027736550504451858498) (lf 3260709) (lf 7896161310237346398232)) (node (node (lf 85837127663781805736280076) (lf 101162452189216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 64327135043605) (lf 3473761) (lf 109955995140126))) (node (node (node (lf 13355901063) (lf 954862082686713908) (lf 13355901063) (lf 13355901063)) (lf 26941189349415) (lf 8389369885) (lf 109962102112320)) (node (node (lf 9731956875) (lf 6789068426640514777096) (lf 9731956875) (lf 9731956875)) (lf 4362543129) (lf 138554908508340) (lf 7896161305839299887120)) (node (node (lf 84023517438318590189256710) (lf 828743699054985236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 44535120437257) (lf 3178801) (lf 8264898035527627112476)) (node (node (lf 18144022437905) (lf 972867685371478052) (lf 18144022437905) (lf 18144022437905)) (lf 48934106488855) (lf 3473789) (lf 774711497971826728)))) (node (node (node (node (lf 1335429) (lf 900814488306303020) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 7231952430489609371686) (lf 1368227) (lf 1368227)) (lf 6510288981) (lf 918823944382414872)) (node (node (lf 92919001391241) (lf 1008922871206674486) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 106389051217826615441096736) (lf 8264825971336519286800)) (node (node (lf 44532435656713) (lf 1098953083654111240) (lf 44532435656713) (lf 44532435656713)) (lf 4094009373) (lf 3547567) (lf 9297915701458217795608)) (node (node (lf 31337759285257) (lf 7969732112650693017622) (lf 31337759285257) (lf 31337759285257)) (lf 13758980293) (lf 3473729) (lf 9298059818845317169180))) (node (node (node (lf 2483134469) (lf 7896161321232462676012) (lf 2483134469) (lf 2483134469)) (node (lf 11208507526) (lf 9002902921859335503928) (lf 11208507526) (lf 11208507526)) (lf 123709622493337) (lf 10939121694)) (node (node (lf 24740957921293) (lf 1135024762163740736) (lf 24740957921293) (lf 24740957921293)) (lf 101167217803412) (lf 1646761) (lf 774698303832293392)) (node (node (lf 46732801155093) (lf 738667310071709708) (lf 46732801155093) (lf 46732801155093)) (lf 97926090784102505085681668) (lf 3391773) (lf 1134990677303017496)) (node (node (lf 119309428007049) (lf 828753594659684384) (lf 119309428007049) (lf 119309428007049)) (lf 1513262256791027728) (lf 3424597) (lf 1008900880973791262))) (node (node (node (lf 2617368583) (lf 1135017065582231598) (lf 2617368583) (lf 2617368583)) (lf 12416524425) (lf 1728715) (lf 10939269166)) (node (node (lf 112711552966797) (lf 76974068596748) (lf 112711552966797) (lf 112711552966797)) (lf 3825655861) (lf 8389566549) (lf 954842291477413904)) (node (node (lf 117110136316053) (lf 78070694543374) (lf 117110136316053) (lf 117110136316053)) (lf 14430052551) (lf 3260711) (lf 9298167903037351002136)) (node (node (lf 14765236372) (lf 134148203872288) (lf 14765236372) (lf 14765236372)) (lf 102762974708232082422267924) (lf 3482023) (lf 123151745286174))) (node (node (node (lf 40133852274697) (lf 7822320306140008218676) (lf 40133852274697) (lf 40133852274697)) (lf 61026184060967) (lf 15101304989) (lf 117658683621440)) (node (node (lf 18143082831885) (lf 74770012176392) (lf 18143082831885) (lf 18143082831885)) (lf 12416614568) (lf 958521) (lf 9298122862643030704144)) (node (node (lf 83573018345606) (lf 738671705970737172) (lf 83573018345606) (lf 83573018345606)) (lf 110514274869385) (lf 3473717) (lf 9297933718055750565916)) (node (node (lf 53328528793617) (lf 828752496758816804) (lf 53328528793617) (lf 53328528793617)) (lf 12617996332616565440534) (lf 734170311808974864) (lf 963862685005758504)))) (node (node (node (node (lf 1597575) (lf 94562295398444) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 9002983976757023670310) (lf 99517413531813) (lf 99517413531813)) (lf 6510288969) (lf 89620666892316)) (node (node (lf 6198790635083801870468) (lf 954873077803057216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339638579237) (lf 1843416) (lf 7379400270195359711248)) (node (node (lf 79724190736521) (lf 7969822176946659196936) (lf 79724190736521) (lf 79724190736521)) (lf 4362543153) (lf 3293449) (lf 83567179055128)) (node (node (lf 48932092911641) (lf 7969876227838769135638) (lf 48932092911641) (lf 48932092911641)) (lf 13624729743) (lf 3342661) (lf 9298077833243826683932))) (node (node (node (lf 10000343173) (lf 98960341893166) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061863) (lf 1098986069003206724) (lf 31339370061863) (lf 31339370061863)) (lf 1008925627905638552) (lf 123156241842206)) (node (node (lf 86321394720907) (lf 9298077857433082495048) (lf 86321394720907) (lf 86321394720907)) (lf 1098979476296204436) (lf 1925325) (lf 79169132544016)) (node (node (lf 83418980840614172431630340) (lf 76971183046668) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 117111478853765) (lf 3522845) (lf 963853888912883736)) (node (node (lf 972878684850667656) (lf 107756703318048) (lf 972878684850667656) (lf 972878684850667656)) (lf 16309199059) (lf 3490135) (lf 138546786975774))) (node (node (node (lf 9597689991) (lf 1008923970718318638) (lf 9597689991) (lf 9597689991)) (lf 26941055131685) (lf 6510321741) (lf 98966985687092)) (node (node (lf 7527046286980976582794) (lf 118755510911008) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 31339772715033) (lf 139104664576213) (lf 7527172381168909221904)) (node (node (lf 7822122132367603810436) (lf 7305649321597894688782) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1646665) (lf 3424553) (lf 85765531090972)) (node (node (lf 10551681742394114621454) (lf 7305658340891777351716) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 119311307415701) (lf 3424633) (lf 1135017065582231582))) (node (node (node (lf 79791760605864921497911300) (lf 8265105214304626065460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 61026049777679) (lf 16980353229) (lf 1008916280780783688)) (node (node (lf 26939175854089) (lf 738665108900970504) (lf 26939175854089) (lf 26939175854089)) (lf 101716906541208) (lf 1024123) (lf 702645109048705048)) (node (node (lf 117657945956486) (lf 9002839851673342902292) (lf 117657945956486) (lf 117657945956486)) (lf 119310502109321) (lf 3408183) (lf 8264952078723155656732)) (node (node (lf 53328528777241) (lf 882795692287361060) (lf 53328528777241) (lf 53328528777241)) (lf 14430134471) (lf 89619861717008) (lf 9297969753449839362088))))) (node (node (node (node (node (lf 90117) (lf 1134999473396121640) (lf 90117) (lf 90117)) (node (lf 53328528744465) (lf 1098968476817162276) (lf 53328528744465) (lf 53328528744465)) (lf 5973401685) (lf 89620398456856)) (node (node (lf 92918464454791) (lf 117653516058678) (lf 92918464454791) (lf 92918464454791)) (lf 26941189365777) (lf 6510338079) (lf 1135030262339436640)) (node (node (lf 18143082815497) (lf 7231871349203642138632) (lf 18143082815497) (lf 18143082815497)) (lf 4362575925) (lf 1024065) (lf 83567178924056)) (node (node (lf 31338296188951) (lf 972859988789952534) (lf 31338296188951) (lf 31338296188951)) (lf 1679563) (lf 3391803) (lf 954848888547180572))) (node (node (node (lf 7158066364012550996100) (lf 963864884029161516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 1098986069003108400) (lf 774711505958748292) (lf 774711505958748292)) (lf 123709622509781) (lf 89620667170844)) (node (node (lf 7379454317793767399556) (lf 963882476215304256) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 64324987297813) (lf 1990819) (lf 79169132412944)) (node (node (lf 1204243) (lf 666609716033650700) (lf 1204243) (lf 1204243)) (lf 581699) (lf 3195157) (lf 810731500105793560)) (node (node (lf 101715094462613) (lf 828752495148040224) (lf 101715094462613) (lf 101715094462613)) (lf 13557612686) (lf 3342663) (lf 774711497837576222))) (node (node (node (lf 13221601413) (lf 112155286831150) (lf 13221601413) (lf 13221601413)) (lf 10920724719606218145828) (lf 1007709) (lf 94568939110444)) (node (node (lf 86321394720901) (lf 8265105227498765598796) (lf 86321394720901) (lf 86321394720901)) (lf 11437233557518980268054) (lf 16980222125) (lf 7822230214356251344912)) (node (node (lf 117108525670547) (lf 1098955282677874700) (lf 117108525670547) (lf 117108525670547)) (lf 954873085387358340) (lf 3490079) (lf 9298059816646293913624)) (node (node (lf 18143888187405) (lf 882806686598234144) (lf 18143888187405) (lf 18143888187405)) (lf 64327403610181) (lf 3318163) (lf 4295409694))) (node (node (node (lf 11208351879) (lf 1008905279020384308) (lf 11208351879) (lf 11208351879)) (lf 11068316686594672508940) (lf 6241820701) (lf 10939269174)) (node (node (lf 25840603750411) (lf 630578717843881992) (lf 25840603750411) (lf 25840603750411)) (lf 4362543157) (lf 138554908754100) (lf 7822338300747308433424)) (node (node (lf 47830836387863) (lf 1098956382189256718) (lf 47830836387863) (lf 47830836387863)) (lf 44535120453641) (lf 3359023) (lf 963856087935860764)) (node (node (lf 18144022470673) (lf 882795691481890852) (lf 18144022470673) (lf 18144022470673)) (lf 8117540287063797563540) (lf 3391869) (lf 1135023662652096542)))) (node (node (node (node (lf 1106053) (lf 8265105207707556298792) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 91264834207782) (lf 303139) (lf 303139)) (lf 5973401673) (lf 89620398653464)) (node (node (lf 84122371432581) (lf 1135017065582231606) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605737) (lf 53332287299617) (lf 7379382255796850196496)) (node (node (lf 44532435656717) (lf 882780298319101960) (lf 44532435656717) (lf 44532435656717)) (lf 4094074925) (lf 3449251) (lf 1008889885857398808)) (node (node (lf 18143619751945) (lf 7231862349700968775702) (lf 18143619751945) (lf 18143619751945)) (lf 44535388872717) (lf 3350935) (lf 7822320292945868685340))) (node (node (node (lf 2483101701) (lf 8265042159511796252716) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1098997064119550000) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 123709622509721) (lf 1134996726765027356)) (node (node (lf 111060205011083) (lf 1008922871206674496) (lf 111060205011083) (lf 111060205011083)) (lf 93091568025198314593222676) (lf 7449927751) (lf 756683905322778640)) (node (node (lf 1220629) (lf 76971182915596) (lf 1220629) (lf 1220629)) (lf 1728707) (lf 3375385) (lf 83567179120664)) (node (node (lf 101715094446217) (lf 972867685371379744) (lf 101715094446217) (lf 101715094446217)) (lf 53331750363153) (lf 3244369) (lf 94561087356958))) (node (node (node (lf 1543577607) (lf 138546787123246) (lf 1543577607) (lf 1543577607)) (lf 11342766217) (lf 1007699) (lf 1008913530458210348)) (node (node (lf 112710479126669) (lf 9298167936022699835476) (lf 112710479126669) (lf 112710479126669)) (lf 1515577) (lf 16443662547) (lf 900799095143579664)) (node (node (lf 117108525703317) (lf 78068547059726) (lf 117108525703317) (lf 117108525703317)) (lf 12027664485213765386246) (lf 3162407) (lf 8265096191712208519192)) (node (node (lf 85837127663780156267462668) (lf 1098979471933243424) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 102762974726248130400632900) (lf 3514795) (lf 112155286831134))) (node (node (node (lf 13356032135) (lf 963869282075672628) (lf 13356032135) (lf 13356032135)) (lf 26941189349391) (lf 15101305045) (lf 109964249595968)) (node (node (lf 9731956871) (lf 7969660047360073564168) (lf 9731956871) (lf 9731956871)) (lf 3825541145) (lf 1990871) (lf 8265096187314162008080)) (node (node (lf 84023517546404981246148614) (lf 81369229426708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 48933166948361) (lf 3375413) (lf 774704902110019612)) (node (node (lf 35736342749209) (lf 90167335845924) (lf 35736342749209) (lf 35736342749209)) (lf 12617996333166656897094) (lf 3506557) (lf 774711499179786280)))) (node (node (node (node (lf 1138823) (lf 1008900880973807660) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 828753596270444582) (lf 1351717) (lf 1351717)) (lf 53332287332377) (lf 954852741401444376)) (node (node (lf 110511187435657) (lf 1008923970718318646) (lf 110511187435657) (lf 110511187435657)) (lf 11215908654132681310224) (lf 15101296856) (lf 9297843639466133225488)) (node (node (lf 44533509398537) (lf 7231952413996934955016) (lf 44533509398537) (lf 44533509398537)) (lf 8389107757) (lf 3178761) (lf 774702703086764056)) (node (node (lf 48929945329673) (lf 9002749780780306956310) (lf 48929945329673) (lf 48929945329673)) (lf 112713566560397) (lf 3547567) (lf 7822338307344378200092))) (node (node (node (lf 2483200005) (lf 8265096202707324796972) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 1098979471933440056) (lf 1384489) (lf 1384489)) (lf 119311307448473) (lf 10939187230)) (node (node (lf 42333143965709) (lf 1135030259721961536) (lf 42333143965709) (lf 42333143965709)) (lf 134152768102564) (lf 1638568) (lf 774698305040252944)) (node (node (lf 46732801187861) (lf 9002749775282748817420) (lf 46732801187861) (lf 46732801187861)) (lf 97926681115941660810297348) (lf 3440925) (lf 900803493190172696)) (node (node (lf 828746454143238280) (lf 882796790993436704) (lf 828746454143238280) (lf 828746454143238280)) (lf 12396644407632368042000) (lf 3539285) (lf 4295344158))) (node (node (node (lf 4764852231) (lf 1008918473160097838) (lf 4764852231) (lf 4764852231)) (lf 828755251310133384) (lf 14765670602) (lf 112161125400622)) (node (node (lf 6346382602072256233604) (lf 828739305504964620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 35737953558569) (lf 8389566517) (lf 963849490866372624)) (node (node (lf 99516339626117) (lf 1098956382188863502) (lf 99516339626117) (lf 99516339626117)) (lf 118210990497927) (lf 3309863) (lf 756690501989810204)) (node (node (lf 14765236364) (lf 1098997064119549984) (lf 14765236364) (lf 14765236364)) (lf 102762974726248130400518164) (lf 3252619) (lf 138546787123230))) (node (node (node (lf 40134926016521) (lf 8265042163909842763828) (lf 40134926016521) (lf 40134926016521)) (lf 61026184060943) (lf 14832804045) (lf 123156241842240)) (node (node (lf 26939175854093) (lf 828737101985218568) (lf 26939175854093) (lf 26939175854093)) (lf 12416614552) (lf 7852466233) (lf 9298167898639304491024)) (node (node (lf 963853893275631750) (lf 7305649324896429572116) (lf 963853893275631750) (lf 963853893275631750)) (lf 14564270279) (lf 3506485) (lf 85766202310684)) (node (node (lf 53330676293663) (lf 7969822192339821985828) (lf 53330676293663) (lf 53330676293663)) (lf 14564384967) (lf 734172510832263184) (lf 1008898681950552104)))) (node (node (node (node (lf 1204363) (lf 1008900880973873196) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 882806686598234160) (lf 99517145063557) (lf 99517145063557)) (lf 53332287234073) (lf 756694358065217564)) (node (node (lf 7379382255801213173892) (lf 963880277192015936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339638579221) (lf 876647) (lf 7822122127965194256400)) (node (node (lf 79724123619464) (lf 639588115048153100) (lf 79724123619464) (lf 79724123619464)) (lf 4362543137) (lf 3326217) (lf 900803493190025240)) (node (node (lf 48932092846089) (lf 972859990266806294) (lf 48932092846089) (lf 48932092846089)) (lf 1654982) (lf 3162439) (lf 8265096193911231774748))) (node (node (node (lf 11074084997) (lf 1008905279020367918) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 9002983993249698086980) (lf 26940786663433) (lf 26940786663433)) (lf 977398781112287384) (lf 138549404860446)) (node (node (lf 95117487743115) (lf 8265096218100487585864) (lf 95117487743115) (lf 95117487743115)) (lf 31339772796967) (lf 1925293) (lf 900799095143514128)) (node (node (lf 86321931657363) (lf 7969822179145682452492) (lf 86321931657363) (lf 86321931657363)) (lf 117111747289221) (lf 3359007) (lf 1008889885857677336)) (node (node (lf 972878684850651272) (lf 5369102368) (lf 972878684850651272) (lf 972878684850651272)) (lf 14295916691) (lf 3539287) (lf 98960341893150))) (node (node (node (lf 10134560903) (lf 1135024762163740718) (lf 10134560903) (lf 10134560903)) (lf 24741897609229) (lf 8389402717) (lf 98966985769012)) (node (node (lf 7527046286980775231620) (lf 828752499644497956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 3825655849) (lf 139104664576181) (lf 7822320286348798918672)) (node (node (lf 7822230218758660702340) (lf 738668409583337486) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 44535120453701) (lf 3375405) (lf 85766202179612)) (node (node (lf 10551960966121102983190) (lf 747687703466000420) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 134704738771093) (lf 3449251) (lf 954875276826345502))) (node (node (node (lf 79791760605869319544422404) (lf 9298167918430513791028) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 11142049619144025096206) (lf 14832738461) (lf 1135019267223158860)) (node (node (lf 44531361898505) (lf 6789140484234552836104) (lf 44531361898505) (lf 44531361898505)) (lf 499763) (lf 2072701) (lf 7379400274593406222360)) (node (node (lf 1253401) (lf 747680004065984534) (lf 1253401) (lf 1253401)) (lf 13490495625) (lf 3424567) (lf 85766202376220)) (node (node (lf 35736342732817) (lf 891802891542118436) (lf 35736342732817) (lf 35736342732817)) (lf 14430036119) (lf 89619861864464) (lf 900812289283113000))))) (node (node (node (node (node (lf 286725) (lf 8265042157312772997160) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 9002983975657512042532) (lf 53330676293657) (lf 53330676293657)) (lf 48934106603545) (lf 774708756306296856)) (node (node (lf 110510650499207) (lf 123151745286198) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622121) (lf 6376054815) (lf 5756068777307456864272)) (node (node (lf 26939175837705) (lf 7305658325498614562824) (lf 26939175837705) (lf 26939175837705)) (lf 4362575917) (lf 8389402689) (lf 900803493189894168)) (node (node (lf 48930482233367) (lf 82470754320406) (lf 48930482233367) (lf 48930482233367)) (lf 1925323) (lf 3440955) (lf 963856087936139292))) (node (node (node (lf 1089541) (lf 1008900880973955116) (lf 1089541) (lf 1089541)) (node (lf 810740302977712260) (lf 118753162035248) (lf 810740302977712260) (lf 810740302977712260)) (lf 119311441764553) (lf 918823944650850332)) (node (node (lf 9597722763) (lf 1008918473160097856) (lf 9597722763) (lf 9597722763)) (lf 93089501971846011145191444) (lf 133056612024482) (lf 900799095143383056)) (node (node (lf 1543675923) (lf 747674506507845644) (lf 1543675923) (lf 1543675923)) (lf 1614019) (lf 3277077) (lf 7379508360984463310872)) (node (node (lf 101715094462601) (lf 882795691481792544) (lf 101715094462601) (lf 101715094462601)) (lf 53331750395977) (lf 3391821) (lf 92362064068638))) (node (node (node (lf 13221666949) (lf 116553870213166) (lf 13221666949) (lf 13221666949)) (lf 10920724719606218145800) (lf 778323) (lf 94568939257900)) (node (node (lf 95117487743109) (lf 9298122895628379537484) (lf 95117487743109) (lf 95117487743109)) (lf 1396146674501828646) (lf 138554170245292) (lf 8264952072126085890064)) (node (node (lf 117110136283283) (lf 675618011578810382) (lf 117110136283283) (lf 117110136283283)) (lf 954875284410613892) (lf 3522847) (lf 8265060162915189489688)) (node (node (lf 85835946946058649289785356) (lf 101160438923296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 48933972254741) (lf 3375457) (lf 112155286749214))) (node (node (node (lf 13355835527) (lf 900818886352961588) (lf 13355835527) (lf 13355835527)) (lf 11068316684945203691532) (lf 8389369933) (lf 123156241842230)) (node (node (lf 9961448974183116652550) (lf 630578719991365640) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 3825639449) (lf 134706416484532) (lf 8265060158517142978576)) (node (node (lf 47832447000599) (lf 738671705165398036) (lf 47832447000599) (lf 47832447000599)) (lf 48933166964745) (lf 3440943) (lf 1008892084880654364)) (node (node (lf 35736342749213) (lf 891802890870849572) (lf 35736342749213) (lf 35736342749213)) (lf 9003002018649834406036) (lf 3416479) (lf 1008923970718318622)))) (node (node (node (node (lf 1138821) (lf 9298167911833444024360) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 972868784883105830) (lf 319523) (lf 319523)) (lf 5973401625) (lf 89620398735384)) (node (node (lf 110510650499205) (lf 1008918473160097846) (lf 110510650499205) (lf 110510650499205)) (lf 26941055115281) (lf 6510288929) (lf 7822104113566684741648)) (node (node (lf 44533509398541) (lf 891787497708060680) (lf 44533509398541) (lf 44533509398541)) (lf 4094074909) (lf 3482023) (lf 1134990677302820888)) (node (node (lf 31338296188949) (lf 7305649325995941199894) (lf 31338296188949) (lf 31338296188949)) (lf 12249052440094493458444) (lf 3375425) (lf 7896107269240841109532))) (node (node (node (lf 4630585349) (lf 8265060173910305767468) (lf 4630585349) (lf 4630585349)) (node (lf 11275657378) (lf 7969876246530466807864) (lf 11275657378) (lf 11275657378)) (lf 119311441666201) (lf 92369915805726)) (node (node (lf 1155085) (lf 1135023662652096576) (lf 1155085) (lf 1155085)) (lf 134702591025317) (lf 7449927719) (lf 756683906530738192)) (node (node (lf 29139004497941) (lf 1098955282677235724) (lf 29139004497941) (lf 29139004497941)) (lf 1613893) (lf 3424537) (lf 900803493190090776)) (node (node (lf 119307280490633) (lf 1098968476816801824) (lf 119307280490633) (lf 119307280490633)) (lf 1513262256791060552) (lf 3342673) (lf 94562295316510))) (node (node (node (lf 2617319431) (lf 918844280247222318) (lf 2617319431) (lf 2617319431)) (lf 12416524453) (lf 1810643) (lf 1135001675037114412)) (node (node (lf 95118293049477) (lf 9298167937122211463254) (lf 95118293049477) (lf 95118293049477)) (lf 35737953558581) (lf 1990867) (lf 1008885487811084304)) (node (node (lf 99516071190661) (lf 828740400520101902) (lf 99516071190661) (lf 99516071190661)) (lf 12027736542807803314182) (lf 3211559) (lf 8265105198911463276568)) (node (node (lf 10537304204) (lf 107757508788256) (lf 10537304204) (lf 10537304204)) (lf 102762089264516544363790356) (lf 3285391) (lf 116553870213150))) (node (node (node (lf 1122313) (lf 1008905279020466228) (lf 1122313) (lf 1122313)) (lf 61026184060971) (lf 15101305037) (lf 112161125400640)) (node (node (lf 79174434898054) (lf 675614713043927048) (lf 79174434898054) (lf 79174434898054)) (lf 94298575369917379513745432) (lf 1982678) (lf 9298113855443775946768)) (node (node (lf 118207768879251) (lf 972858889278324756) (lf 118207768879251) (lf 118207768879251)) (lf 48933703852041) (lf 3391797) (lf 7822194192156302082076)) (node (node (lf 53328528793625) (lf 1098968476816900132) (lf 53328528793625) (lf 53328528793625)) (lf 12617996333166656897046) (lf 3539325) (lf 8264916056523206393896)))) (node (node (node (node (lf 1204359) (lf 810742495222071340) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 1098969576328790054) (lf 29140078370853) (lf 29140078370853)) (lf 5973385289) (lf 1008895936929988632)) (node (node (lf 110512261177481) (lf 1135024762163740726) (lf 110512261177481) (lf 110512261177481)) (lf 3691421747) (lf 15101296856) (lf 702640708720492560)) (node (node (lf 44533509529617) (lf 7305739390291907379208) (lf 44533509529617) (lf 44533509529617)) (lf 8389107741) (lf 3211529) (lf 8264916047727113371672)) (node (node (lf 31338296188937) (lf 828744798566744086) (lf 31338296188937) (lf 31338296188937)) (lf 121509793800333) (lf 3195205) (lf 7896125283639350624284))) (node (node (node (lf 4630683653) (lf 8265105209906579554348) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 9002983986652628320312) (lf 26940786663461) (lf 26940786663461)) (lf 123709622395033) (lf 10939269150)) (node (node (lf 42334217707533) (lf 7822338331533634011208) (lf 42334217707533) (lf 42334217707533)) (lf 134152768102548) (lf 1925323) (lf 7379472327789397770256)) (node (node (lf 83417800140907063963435012) (lf 9002758782482003574796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 117111747322053) (lf 3473693) (lf 918817891968090136)) (node (node (lf 972861642219094152) (lf 91266847391776) (lf 972861642219094152) (lf 972861642219094152)) (lf 5839167571) (lf 3359063) (lf 109955994992670))) (node (node (node (lf 4764917767) (lf 1135019264605519918) (lf 4764917767) (lf 4764917767)) (lf 3154485291) (lf 1810525) (lf 123156241842222)) (node (node (lf 7526974222789667537028) (lf 8254783520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 35737953558553) (lf 7852433461) (lf 1008885487811166224)) (node (node (lf 117110136348821) (lf 6125057700878335901710) (lf 117110136348821) (lf 117110136348821)) (lf 14430036103) (lf 3326247) (lf 85764994220060)) (node (node (lf 120956816359564) (lf 747687701318516772) (lf 120956816359564) (lf 120956816359564)) (lf 117112149942421) (lf 3375481) (lf 918844280247222302))) (node (node (node (lf 79790579942186610048679940) (lf 8265060178308352278580) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 25841409253391) (lf 16980353237) (lf 123158389325888)) (node (node (lf 44531361898509) (lf 74772159660040) (lf 44531361898509) (lf 44531361898509)) (lf 101716906541208) (lf 729145) (lf 702645106767003672)) (node (node (lf 117657945956498) (lf 738671708118220820) (lf 117657945956498) (lf 117657945956498)) (lf 13490512009) (lf 3522869) (lf 1008892084880785436)) (node (node (lf 18143888220177) (lf 9002839860469435924516) (lf 18143888220177) (lf 18143888220177)) (lf 119311441649815) (lf 89619861585936) (lf 7822230227550390878248)))) (node (node (node (node (lf 1335435) (lf 1135001672419295276) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 101160438923312) (lf 99517413499013) (lf 99517413499013)) (lf 6510288921) (lf 774708756574732316)) (node (node (lf 7379454313395251101828) (lf 1008916274136809536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 64324987412517) (lf 876579) (lf 8264843985735028801552)) (node (node (lf 9731948684) (lf 639588116121894924) (lf 9731948684) (lf 9731948684)) (lf 4362477601) (lf 3244303) (lf 1008889885857529880)) (node (node (lf 84628054252200188107210772) (lf 9002983967960930648086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 13557612686) (lf 3211591) (lf 8265105201110486532124))) (node (node (node (lf 13221568645) (lf 4295409710) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 118754638495824) (lf 31338833174537) (lf 31338833174537)) (lf 1008925627905540248) (lf 92369916002344)) (node (node (lf 112709673787531) (lf 8265105225299742343240) (lf 112709673787531) (lf 112709673787531)) (lf 31339772796951) (lf 2072781) (lf 1008885487811018768)) (node (node (lf 99516071190675) (lf 9002839847275296391180) (lf 99516071190675) (lf 99516071190675)) (lf 954875284611965122) (lf 3408159) (lf 1134990677303099416)) (node (node (lf 237595) (lf 118753161773088) (lf 237595) (lf 237595)) (lf 14430134419) (lf 3178841) (lf 954862082686615582))) (node (node (node (lf 11208302727) (lf 1135030259721961518) (lf 11208302727) (lf 11208302727)) (lf 26941055082509) (lf 6510321693) (lf 954862087988478004)) (node (node (lf 7527046286980976582788) (lf 134148673929264) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 3825655833) (lf 134706483601589) (lf 7896107262643771342864)) (node (node (lf 7822230220957683957892) (lf 7969732108252646506510) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 48933166964805) (lf 3391789) (lf 900805692213149724)) (node (node (lf 10551960966121102983182) (lf 7969741127546529169444) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 134705007206597) (lf 3187075) (lf 1008918473160097822))) (node (node (node (lf 79791760605869320014209030) (lf 109955995140150) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 11142328842871013425166) (lf 16980353181) (lf 1008922875703066708)) (node (node (lf 26940249612303) (lf 738665111048454152) (lf 26940249612303) (lf 26940249612303)) (lf 499755) (lf 14020088513050675216444) (lf 7526974227183351070744)) (node (node (lf 13745439023113) (lf 82466593570838) (lf 13745439023113) (lf 13745439023113)) (lf 14564270217) (lf 3506487) (lf 1008892084880850972)) (node (node (lf 53328528777233) (lf 7969885242734605287460) (lf 53328528777233) (lf 53328528777233)) (lf 972895731106496662) (lf 918823943845543952) (lf 1008898681950617640))))) (node (node (node (node (node (lf 548869) (lf 8265060171711282511912) (lf 548869) (lf 548869)) (node (lf 53330676293649) (lf 828753594659766310) (lf 53330676293649) (lf 53330676293649)) (lf 6510288983) (lf 89620398587928)) (node (node (lf 92919001325703) (lf 138546787123254) (lf 92919001325703) (lf 92919001325703)) (lf 26941189333009) (lf 1843297) (lf 684626310210977808)) (node (node (lf 44531361882121) (lf 747672310303211528) (lf 44531361882121) (lf 44531361882121)) (lf 4362575901) (lf 794689) (lf 918817891967811608)) (node (node (lf 31337759301641) (lf 6125057705276382412822) (lf 31337759301641) (lf 31337759301641)) (lf 1663115) (lf 3473723) (lf 1008892084880932892))) (node (node (node (lf 872488965) (lf 1135001672419377196) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 134148203872304) (lf 30239724216359) (lf 30239724216359)) (lf 119311441764505) (lf 954852741669879836)) (node (node (lf 13624254603) (lf 1135019264605519936) (lf 13624254603) (lf 13624254603)) (lf 93091568025198314593337380) (lf 7852564549) (lf 1008885487810887696)) (node (node (lf 10134659219) (lf 76969035431948) (lf 10134659219) (lf 10134659219)) (lf 1630403) (lf 3162391) (lf 8264952076524132401176)) (node (node (lf 119307280507017) (lf 891802890870751264) (lf 119307280507017) (lf 119307280507017)) (lf 44535388905489) (lf 3457357) (lf 92363272028190))) (node (node (node (lf 13221798021) (lf 117653516058670) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 1007711) (lf 918828892922937388)) (node (node (lf 112709673787525) (lf 9298167931624653324364) (lf 112709673787525) (lf 112709673787525)) (lf 1396146674501828630) (lf 1648378493627318318) (lf 9297969740255699828752)) (node (node (lf 86321931657349) (lf 738668406630514702) (lf 86321931657349) (lf 86321931657349)) (lf 1630279) (lf 3244321) (lf 9298077831044803428376)) (node (node (lf 85837127663781805736280084) (lf 972878680487821344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 64327403610133) (lf 3408225) (lf 123151745204254))) (node (node (node (lf 11208417415) (lf 918833285130879028) (lf 11208417415) (lf 11208417415)) (lf 11611177100) (lf 6241755165) (lf 138549404860470)) (node (node (lf 9961448981879765196806) (lf 639585916024897544) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 4362543145) (lf 1135041812513849524) (lf 9298077826646756917264)) (node (node (lf 47832447049751) (lf 81367081943060) (lf 47832447049751) (lf 47832447049751)) (lf 48933703852101) (lf 3457327) (lf 756690503600504860)) (node (node (lf 53328528793629) (lf 90165322580004) (lf 53328528793629) (lf 53328528793629)) (lf 1761367) (lf 3441021) (lf 1135030259721961502)))) (node (node (node (node (lf 1204357) (lf 94562295332908) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1098969576328527910) (lf 1351843) (lf 1351843)) (lf 53332287332425) (lf 900803493189935128)) (node (node (lf 92919001325701) (lf 1135019264605519926) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605713) (lf 6510223393) (lf 7895891089861657165840)) (node (node (lf 26940249612297) (lf 74772159791112) (lf 26940249612297) (lf 26940249612297)) (lf 8389107765) (lf 3514795) (lf 8264898033328603856920)) (node (node (lf 48930482233365) (lf 738672807629848598) (lf 48930482233365) (lf 48930482233365)) (lf 12249052438445024641036) (lf 3408193) (lf 8265042150715703230492))) (node (node (node (lf 1409392645) (lf 9298077842039919706156) (lf 1409392645) (lf 1409392645)) (node (lf 92370185240710) (lf 9002893914660080746552) (lf 92370185240710) (lf 92370185240710)) (lf 123709622493385) (lf 94568939094046)) (node (node (lf 42333143932939) (lf 1008923970718318656) (lf 42333143932939) (lf 42333143932939)) (lf 134702591025301) (lf 6912794663) (lf 8264898028930557345808)) (node (node (lf 46731190542357) (lf 738667307924226060) (lf 46731190542357) (lf 46731190542357)) (lf 46734412161093) (lf 3375389) (lf 1008889885857595416)) (node (node (lf 119309428007061) (lf 91262686642208) (lf 119309428007061) (lf 119309428007061)) (lf 1513262256791060496) (lf 3391829) (lf 900814488306286622))) (node (node (node (lf 4764803079) (lf 1008916274136809518) (lf 4764803079) (lf 4764803079)) (lf 11342749833) (lf 1810635) (lf 10939187246)) (node (node (lf 112710479093893) (lf 76967961649164) (lf 112710479093893) (lf 112710479093893)) (lf 31339772813337) (lf 2007157) (lf 900799095143661584)) (node (node (lf 117108257235077) (lf 882783596853854222) (lf 117108257235077) (lf 117108257235077)) (lf 98531217821732469624815622) (lf 3227943) (lf 9298122867041077215256)) (node (node (lf 120956816359564) (lf 108857020432416) (lf 120956816359564) (lf 120956816359564)) (lf 102762974726248130400632852) (lf 3342703) (lf 117653516058654))) (node (node (node (lf 22541666230281) (lf 1135006070465888308) (lf 22541666230281) (lf 22541666230281)) (lf 26941189316623) (lf 16980386013) (lf 116559171977280)) (node (node (lf 1187857) (lf 747672307484590088) (lf 1187857) (lf 1187857)) (lf 101716973658265) (lf 958553) (lf 8265105194513416765456)) (node (node (lf 118207768879239) (lf 1098959680723746836) (lf 118207768879239) (lf 118207768879239)) (lf 13490512069) (lf 3424565) (lf 8264916049926136627228)) (node (node (lf 35736342749201) (lf 7305739405685070168100) (lf 35736342749201) (lf 35736342749201)) (lf 12617996333166656798742) (lf 3383707) (lf 92363272077352)))) (node (node (node (node (lf 1335431) (lf 8264952087519248678956) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 972868786359828518) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 5973385241) (lf 1134996726496591896)) (node (node (lf 110512261243017) (lf 1135030259721961526) (lf 110512261243017) (lf 110512261243017)) (lf 1482805) (lf 1843420) (lf 702640711002193936)) (node (node (lf 82209907429036952849072140) (lf 828737103596027912) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737953509409) (lf 3227913) (lf 9297933715856727310360)) (node (node (lf 48930482233353) (lf 7969822184643240591382) (lf 48930482233353) (lf 48930482233353)) (lf 990904631520952460) (lf 3260741) (lf 8265060165114212745244))) (node (node (node (lf 9463472261) (lf 9298167914032467279916) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1098979471933685816) (lf 22542605918217) (lf 22542605918217)) (lf 1008925627905638600) (lf 112161125400606)) (node (node (lf 42334217805837) (lf 8265060189303468556360) (lf 42334217805837) (lf 42334217805837)) (lf 134152566636692) (lf 2072811) (lf 8264916043329066860560)) (node (node (lf 83418980732527781374738436) (lf 828739301008605196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 112713432342661) (lf 3490077) (lf 954846689523925016)) (node (node (lf 972878684850667668) (lf 101158828245024) (lf 972878684850667668) (lf 972878684850667668)) (lf 14430150867) (lf 3424599) (lf 123151745138718))) (node (node (node (lf 4765048839) (lf 1008922871206674478) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 6510321749) (lf 138549404860462)) (node (node (lf 7527046280383705464964) (lf 101163324604448) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4362543159) (lf 68727329169461) (lf 1134986279256588304)) (node (node (lf 6641530511650192507012) (lf 738668407435853838) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 963880284776317062) (lf 3375401) (lf 810733698323562524)) (node (node (lf 18144022421519) (lf 6789149506826970382372) (lf 18144022421519) (lf 18144022421519)) (lf 134704738771141) (lf 3408249) (lf 1008916274136809502))) (node (node (node (lf 79791760533807327459983364) (lf 8265096207105371308084) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 61026049810471) (lf 14832803997) (lf 138549404860480)) (node (node (lf 18143082831881) (lf 1098953083653980168) (lf 18143082831881) (lf 18143082831881)) (lf 12416516248) (lf 206715971371064) (lf 6641530511643681980440)) (node (node (lf 963853893275631750) (lf 7969822183543728963604) (lf 963853893275631750) (lf 963853893275631750)) (lf 14564270277) (lf 3359031) (lf 810733699129049116)) (node (node (lf 35736342732825) (lf 7305793448880598712356) (lf 35736342732825) (lf 35736342732825)) (lf 14564384919) (lf 774708755769425936) (lf 8264952085320225423400)))) (node (node (node (node (lf 1597579) (lf 900814488306450476) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 972878680487821360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5973286937) (lf 89620667023388)) (node (node (lf 7379454317793297612932) (lf 1135017065582231616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 31339638464533) (lf 1990891) (lf 774698303697960976)) (node (node (lf 9731948680) (lf 639588118269378572) (lf 9731948680) (lf 9731948680)) (lf 11806208974138999439392) (lf 3408145) (lf 1134990677302951960)) (node (node (lf 84628054252196339615170568) (lf 747687700647411744) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1654926) (lf 3227975) (lf 9298122869240100470812))) (node (node (node (lf 10000375941) (lf 116553870131246) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 1098997064119550032) (lf 26940786647049) (lf 26940786647049)) (lf 1008925627771322520) (lf 1008898686447255592)) (node (node (lf 95118293049483) (lf 9298167929425630068808) (lf 95118293049483) (lf 95118293049483)) (lf 31339772698647) (lf 2072749) (lf 810727102059282448)) (node (node (lf 117108257235091) (lf 882782498147827724) (lf 117108257235091) (lf 117108257235091)) (lf 7822338331541218279556) (lf 3440927) (lf 7822320290746845429784)) (node (node (lf 253979) (lf 7382368288) (lf 253979) (lf 253979)) (lf 8929188018558074372242) (lf 3277145) (lf 1008905279020367902))) (node (node (node (lf 13355786375) (lf 98960341909556) (lf 13355786375) (lf 13355786375)) (lf 90671650296583557193433100) (lf 6241820749) (lf 1008905283517022260)) (node (node (lf 1171471) (lf 1098979471933243419) (lf 1171471) (lf 1171471)) (lf 35737953542185) (lf 139104664330421) (lf 8265042144118633463824)) (node (node (lf 1237015) (lf 78070694674446) (lf 1237015) (lf 1237015)) (lf 40136939708425) (lf 3440941) (lf 918820090991067164)) (node (node (lf 10551960965571011592206) (lf 747687705479266340) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 121510330671253) (lf 3219847) (lf 1135019264605519902))) (node (node (node (lf 79791760605869320014209028) (lf 112155286831158) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 26941189365801) (lf 9298167940976408625308) (lf 1135023665269669972)) (node (node (lf 44532435656719) (lf 9002749773083725561864) (lf 44532435656719) (lf 44532435656719)) (lf 417835) (lf 16980541660) (lf 8264843990133075312664)) (node (node (lf 31337759301653) (lf 828744798566613014) (lf 31337759301653) (lf 31337759301653)) (lf 972888033719779464) (lf 3178809) (lf 900805692213428252)) (node (node (lf 53330676293661) (lf 972867685371740196) (lf 53330676293661) (lf 53330676293661)) (lf 1777753) (lf 1008895936393117712) (lf 963862685005905960))))))
set_option maxRecDepth 524288 in
private def p17481 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd3c2cd85dd0b7a16742ef85230356001c4ba89a9024a00d41e2813703ce1082583c07d160e23f2585c07d11fa094403f89da960f27ec541802f01261bee12882f681430f9c53b402f84a200bc04e80a1007a00e401b81b113f225d449889ff13520f140e186db16121a62017c251005e263c0d2809f007a00e401b86fa805f094403f89db095e015c5838931005e027c01e80390df727e44ba893113522c2c0e189ff0df60f140e784770e7d2c2e4ba89311352070c37d81cf08ee11c421f402f864606c40d5808b13fe25d44d483e9024a00bc0e1834f0b3a177c291813707820f140c089f8960f00dc08c809f1352256c0eb800695072c1c4f8817b0306263c4d4818d033225d44ff812715052c2623b81ce8ff7276c4f889e704721fea583c9f116122c1c2594b0993e22c1c4f389f113520c5c58480910d9d2c264f889e713520c5c3994b0786fa2bba582c24b16070dec259407d95aa01f224dc3d907b6126c4fc4b0187ee05d21facad900f50e4e1c1839e804f0e4c01343d5864e0fd21c9c327004a00b401489f912ea0dbc1a08343072a0e4c1ea43f586e60fd257fc95b01ee26a256ec3f908a52a0e1fb81768b9f12ac1a6410f821e26a224dc4a7140501f624d807c898f2bbc4f8449b846601fc4ed822f8476279a0c9cad900ed01fe108822e80fb064c56e400180fa000403f419394fe27fc54189db009a064c28d85190b16170c2e785531402279c256849b04e2131a541c21115fa2a0c4f84afd95de29fe193837314fd2b8e1928ae295f72b944ff4af984e2280257bc4ef1405064e193807d00f2064c012802d004e25d44fc836f06860d041ab83b707be0e4c2294af5895a2802579c5310a792bc6016832095df13d44ff4aed83ae26a256ec9fb15da2b72176cae905d92b8e0228ae284570834257822a95db013c57280790a36162c2d18231149a276a575c3c107b20ccc4fc4ae9862e26a2572c025005a00a45724ae780fa01e40be8025005a2b964ba89f907b20c94571c37706851bb61068187057e1bb403e4ae1832a26a256ec9ff09ea27c456e8a8513b52b764ff8add13f52b7e137822895bb26a4027819715b701f456cc51b0b16168c5264ad787d20d2a1ebc00b00320f5c1a1400782f606c40d589ff12ea0fa40928528800b019c4ed806913f612bc030895b00020014003826f045215542c585a3069e0f9c0ba4ad59352127608789e68937127424d827104512a8e24f84e086430c8425383c3066516862798a0286e30c9c1b88aa28307060c4d4437987ae0de20c0c325068500ae0c089a8804f00ac01389308a530c8c1a781690a5216824b6c05f06ad17362e9851c87eb0fd41ab4551801e002c0b8416b841a04940bf82bf045605ac2a885298b9a14a20cdc46b092506460a5847707c905e60c8819b12d905d60bc801502e92b4e1078041043d2b461c1839c959f049c0ab4acd88d610be2178492959711bc24b4ac98bd215862e88560958f134c26a88ac81530e841cd80a901d90f561ea8452958b02940694ac38992138a560cac10c1a07bc3014ac183d2080431a495f824e05ca48fc76f123b02d43cb40f1923a03c448f810912bd2afe05280ec957b029406b4ab9899213922ecc3010bb217820a1c14315712aee227839a8af7176c2bd4ab988ee074255bcab5156e081c0f88702956f2ad438581ef0e752ad60f4820304021f4249cc939040207bc0fd86f4927324e437c81e30e0524e60f481f50eb503c607e80f112712ace05280d4923b03fc085811512392aa60278aa8956303ac08f4aaf802e1292526c4af069b0c8c1a64031804e00c447f46ed84561b1e52685128d871bb436384d10d851bb626984d50dd92ab60848940925b04344964aab953a16a2554c323069a01e4553c59b0bba144a552c3cb0bce16c62ed85b086f30c941bc8aa3807a0d0a550c4a5099a114a54fc2dd05d221f22ecc5ef0b01142e28585d886930c8c1a44a9d8bba166a3aec77f0eba07ac37d410382060444087893895371a1c0f286889533063c1e2874a8997132c22940f39532043407989509533246c080892a81bb137c27f40d981b2003406e4a97875207c408b4a9588e60cd41cb4a93837e05840ed44d989b21292548c3ed151f16dc29f4a8d89fe2a2e26484a48147028c00580a09513011419f452d8bb614b2543c3fb14ed2a161088a83849208ba540c107137529fe1f9835694fb0edc2294a7b88e6114a53cc5df0a45011e023834094ef132427645bf8b9a16fa538c383072d14ee538853a94eb049c0b84a7388e2074a538c5ef0b89053e09f814f0045290e23b8a4294df11cc1f14231842208c2292c5cd0a4915d626484e08a2314442ba4a6d8bbe16522dac5ef0b6915762f2855c94d716d42f785e08b73172c2dc45b78a1616da534c5b90b9615f2068c47b01a1299e2b785db0a65299623e81d294c715bc2ed85e694c30bec163450d8a1a148408b4a5f8b1e14c62f2853094bb0bcc4db4a5b8432099a2b6c5e50ad92966194832b08a5295e20183b5079d29561da83ec94a706f423481c694a305240e84a4f852a0b1a526c5dd0a95159e2e885668ac717bc2b14a4b824e008a524c3b707c9178e2f285e2948f1634522c5ef0a75150e2e5854281a303440e9450f8a1e14da28fc1170a62179428f4a4382960742520c3850735) (q (ReplayFast.packedGroup 6 0x279c0c4804d041a0c9c1ac8357004e0fe407b80e300ea14642e1855315ea08a2071c02f064e00141ac80e281ef2be404340a1810e0134106802f14fe01944ad89e70142280413784ad045101a603483d481c703e4082895b12620e640218453072a0d02057c32700d20fec1ab40a18a9e174c28e854b0bba15a42898087009a00bc53f8ae500ca256c07c826f052601d407381eb1351021e01789db00d62a14015c4c7005e00ac03cc05f14fd0116022834306820f7c044402b80f200141ac802a80f300141ac80af13e201e447e89ff005e0c9c002836b13f20d64035835707f216841088a8b096a12e422983dd067901e6017806b14fd00be04388fd01c600ba024c1d701cd00be4f389f1005e021c47e804913f6016c4c7805d13b608e4115854b0bba15a402c8078810f00bc024800513f60d944ff835f13f20d6425980f713ce09244ed8233010e02844c74087895e0834043800912ea05f4572854b0bba144c087807481ef00bc4fd800506be27e41ac836513fe0f5c50184f113e102261c18452805f27ec002802f011227fc1b2835d11fa27e41288b0281130224071c251000a0d64259408991fa279c08789e711fa00141ac835f13f212cc12489db095e0834119800912ea2b9402789a903160222050c1a91601022603a85190b86154c043caf9045100be263802f13f500d601c809e805f08c401788fd006a00141ac81a707ee10ec21e807d88d6125a03cc95b04de01e407e89a880f32ba41494035800a0d6411889db00ae27c44f38239131e08ac2a585dd0afe15a415f802f11fa01e403e897502fe00d44fc837914060a841764035931e27c4118802f11fa00141ac89db13ce015c11c822b0a9617742b4807900fa00d2006c00d01d901e611c80ef13520c5c57c8292806b08c44ed805713e2279c11c898f045615342ef8523095e25d40bf816b006a04941f38a7701c500be002835900da00ae12984b280130f6457140078bde16041804005805e0014032895b00be23f4034898f00d6276c02489e7001227fc0c4823b01f2001c000400993ce08ec07c8ae7000f14642e1855315ea0282002c02f13f60024002805d13b6016402d804912b6263c25786fb15da001a002c02f11fa021c4ed89fb095e022401589e700c2256c024823b01f202842a585dd0a26001403c40a1841a08ec56f402b91fa263c0158087131e02244fd89db095e23f40048323009202844ff83e9069e166c2ee85bd026a04dc4d480f702d225d207bc02901ed04de4fd84af064627fc1f4834f0b3617742de851311fa01dc014897502d226a209ac323069e166c2ee8513026d02864d488fd093a028207bc323069e16742ef8523024a14a40f18135052e0bd2050c8fd15ca021c4fd89db0092064a044c17b13f6021c4ed84af11fa00241918049011201840d481a312b626a44ff897501ee00a403b851b0b16168c1a780a115ed02260bd89fb010e276c25788fd00120c8c024898f011227fc1f4834f0b3617742de89a9036a05a64ff848d084213bc1e08a03055e2ae209bc23315aa0002044c17b15ca2b64117807a810f002400b82490459002600489f115de021c02e805b131e27c41be818313b627c44c782bf0e59021e02e805b0112021c4ed89f1131e0afc3fd400993f623f409b84c713e20124004806713b62b94570823d07e9002657289f10092263c0b4800913b505a60c3868c801327c44c7818715ca0c8c024800b002a018c4ad89a901ee075c03b85150a2e00242ef85d30b2a151c0b4815903820c6c104416989362baa071ca0305420f2409c40098646012428a85130bbe17742ca85090a4e00241bb89f901c60f9c19940e38a36162c2d1805586460d2a004c975024a018c4ad80490c1e015400484c909da1c6c1f380e302d104de4fd8049026e019c03089db13e223f411e895b02f626a407b8ada826f23f44fd898f0d1e27ec09b804913e223f44c783c513b60cc400b822c866725d453b8a03094e0f241994331931e05ec47e89f10646012411986c70662276c257822b0aaa152c2c585dd0b46144c1a7807b07d22bea363c233131e05ec47e89f1064601240058015078a00044ed851b00c6162c2d186c715ae27fa363c8fd02f608cc00085170ba6151c28a85df0b2a279c4ad89f115ca0ddc216843313f213b42648a03094e0ccc1e489751352075c18b820903820acc0ae413793f604dc259468f837205ec4f8804915ca0cc44ed868d847a01ec363822a878b08f425786ec826f04dc0dc433180c62bfa09bc233131e05ec47e89f100922b9403d85190b86154c11589db00c6256c4f380f9009227c44c7823302f623f4572807b0a32170c2a9822b026e276a115c2bf045504de4d4898f00c6256c08f81d70d4900be01789e7135203bc08480fd12622afc4ad407d835a00e404d402f80fa23f40178375026e05de12884b2826f2bf44f840af849612ca02ac97513e2280c15c82a10e4900be03e88fd15060944017817b05ed00be03e88fd150609444fd802f06fa0dec4ff89f9160e01540d28099001e00e44ba83c50d1a02bc34783b707c611d423586930a021a42057c3e702ed01564ff807d11fa09444fd8323131e01541f48b0b041a12bc1a7859d0bbe16542848523161a02640128039006e25d44988125078a002409b80af06612c361f4832300aa) (ReplayFast.packedGroup 6 0xc7450d89370716287205fc0bf03ca07cc0f78527017e0c8c24e8537094d0c8e05f81ef03ca14a419182950a8a125629b847103a205243604323817e079429482cb092a14dc24c83ff085610c43c6878b090a059c1da8322892b02fc0f281ef0d3211c40e881af09271a642388494817f07a439980bf0926126c2ac85551486131c44f4493817e07a439984930ade133c218889909a213fc44f4493817e124c2b7c46b08de2264268889e817f07a43998529017e21942aa849905960ffc27885b50baa13da2aac49b113a05240f881cd01921b3a278c3ff085610c444d8899090a059c52a40bf8aaa07a4399829705e202fc44c8a430336126a05fc529052a19ac33481e90e6613c444f855908de15bc05f84630efd156624d889d08fa0e642ac456f83d21ccc294829509e2227c2b7866b0cd20b2c23780bf0efe078c18686cf055202442b9850f039602b409040bf94e6074401f80bf0276008a278c56f0596118418782a90a0215cc44e850f0b0213c43bf458183c6072c367857f815a15de04881208adf04ac099877f03a2073423880c9113a15660f886ce8aab07a439985550ab222740f886cf073211f42b4c501113d15660f4873309e215522a7c4850a9d15563bf81e30aa71b3c0408ab08a9f059c0ef82c70a9b15ec29f45298a9a14a436781f1113a078c3bf81e90e6613c623884f103a1153629481ef0a9712fc2a3c5030dc1149e293849a8a5314a42a3887c8a930d0c2d945478a6e07942a2c4bf0a73140c3c8453788e20e6224dc49b0efe07cc3c74529911207cc43e45278a32299428188be8a4b19ac0f986788447032411145238586075c13d4223839a099c0a382228a430864159451d876e0ff228dc227058914663c780c90dbd1426237849289fb10ac24944f1835e124a263c4d109a621c20f4c17b03d607b424e81e908e22272256c471092d07a624e8399094e1ccc3e481e90d9d129e25381ef03d61a2a253c70504021a9224ec75d093a07dc0f28704893b1ccc0f087c88937079c0f2889c8917132c27243f7825a071a1fac15503a10f7614a8006878b0a7413243bf8266072a0cdc43103350e6606481d2872b02d4070828303ba2a5c19e8540845b0dd4116439180c2292a1abc0070ab6098a191c2c7064329a41f6424b80860822105c49f09c9021e043820a848f0e64229420d8602145a043c087027106161bb84b281ff0dbc0bb40e782a22922072c16d0251021e292854880af052423d81d080a715e416340518ac20a4a024c451073d000e001805d00fe092c001c00500060f74001820d00920df44ae4049800a08341ac800312aa0dd44ac8357128d000e0288005041a0d6407f8003133e0df44ee848b076216a454e824713bd000e00280ff00a2014c024820d06b2015c2cf85cd06fa0dec043826f01ce05d40c280031356075c4c8400380a6015c137859f0b9a039400183010b3a29b419083b109160fda0c2c9a503ae262a043c9a113d205d44c483e9030a075c384405180920834002837d06ea0f144fe8395041a01241be837506f6016c4af89f713fa269c00283c512e60c8c1c88a9880930834049800501fe01244cf837d06ea27744ec848b0935012600280ff041a024c1ac8051010e06c40d281ab06ea0dec1df80570b3e173402480570b3e0c0424e43bf800a03fc4c683c507ea269a043c00501fe08341ac837d06ea021c1df80570b3e0c0425384ad091627a411c89f2895b268411c89a2894f0ec4002404993d226ac4c8826f0091126e24d83e9130e069427a89d6893b00141d8840708221ba41c8c0f707220f8a24dc3230ddd0fde53b89ac87eb075c19186a6872b0ffc4d3898d03ae0614191870a810f01441ca89fd010e27a21cac3df072a13d44f743df89ea27821eec325128d0f660a2812887af00f40bb40ff81fe04044d0435789160d5a1eac47b039d0f164fe848b134d0836106805f07410efe4ec89ef047227921cac053010d0e46228839c86bb02e4011408780ae12bc1378086841b061c1d040878b46021c106435780ae167c18083b0869f043c249434b8e761c2c0f286fe864b03fc08a8956864703dc2494195864a2a2a0bcc19502f1071e0de81c683b306fc0ec41dd837e077210bc4f909f9082e1058216839306f40e441cb837a072a0e2c1bd0389077e0df81de83b706fc0ed422986460d3a106c20d04510d162c985448687164c29c43418b16146a19fc5d10b4d0cf62e885208667176c2b743318bb61562124c5e504910cae2f285a4862f17bc2bb43018ba616aa17ac58906010bb62c283008527161c18042498b060c02123c0530b9d08be211819a845b0c9c4b6405780ae2932115c32515110896108822c8447083c1124221841e088210fc20f04450826192833e83270c941a24187864e0d5a0c1c32b077d05fe107821e82ef0c941a0416b864a0cf20b4c06700fd04de0338a84826b01ac1184047864a011a087c44f073d03de227839c81c714dc18085cb0b11028602e824700fd021e2c58554808b0e0c1cd40358bca16ba015ca5f063d009e0338230800b00141ac802b004e05dc47e402f835600d2013c087045e00bc0028359004e02bc4c74027805e0c9c0028359014227fc1b589f9004e002c1a1834108e60e4456e832709da29dc266804507c9009e0178005010e02844ff836b13f2))) (q (q (ReplayFast.packedGroup 6 0xbbc0a482128487217449b880d103e163418f82fd05f609ec2b2857b0589084e44b82d710ba0ac41098219126e20344b6831f05fa09ec2b283310485255652280e1128f0b0422381dc923f296454647fb8ff60bbc165850300fe25cc4aa858d0b1e14c407788d512b2037425e80d9128e247c4934959912e1e8442e88370fce0c1c12a895892e7140c3fd82ef059612fc03f88970f42217440683070fce0c7c070896d903e16324afc4b1086d1fee281896d12be225c420877d097a0c1c3fd888d0a6a02cc2b084bf0556206a4b6c2890dba12fc42e495f85ae26da4aec14d0561256e4aa858f0a62163407788d71392256c06e84bd01b2251c48f892892b70c5c3d0885d0fce0c1c47e895981c20b024aac31f0c1e0c1c3b74947860e166c2e685ef105924e618385cc926f2034113885c9267016403081b492630d441d042c1837e29142b182c1000d245602c809c91ff14e41cf487181c21ec443887648a1b14342a0481f862e158c11382d3103d064621383b7032123f617f8277058922f602b88a4916f054c292487384260ac2347c0e10d1d21c6058849b10cb0aac415c5610a691d76173875c903f146c3fec2ff04f51fee3be85cd11191f6655f800b15791f5e27082b48f1b05040a980228f170ba416b872e8ebb0b5c3fe47258e2a1c6e17489288e170ba438e470985ae1f1a382c74d02ce1c2a37dc13d00451bd6397889302c61f1a325c6490c961292376c3f511550d5e1418255062613e405a86850ab629142b187d1037e03841ab8885058309ec16081d88dd329140ee46df88a20e6a36ec289051e204a365c503109212c407ac885044a20041138287135d03ce0798927137603d44a546c7957e296a083c107124d166e3cd85cd11810ca6194859a8d33291c18f407f85220a243f9405d91e226bc02e807e82ab05540ea46978a0621b2347c48503b91a36070816103b11a2e0b3848503b5126e234849a8d0b02d413142238bca088a153c30b054d0d36027834c893b0edc24e458583f2161203ac02900e90fde18683f68b130c442c445d3862a174a33cc36b15e113c618984f087eb11dc1fa43d786f60f5a2c4c4670b1100ae233802b0b11160e0e9858301ad19ae230812f062a071a307c305051e0c7a2f7c4630935173623385cc87f30fe40c345e581920bb22efca9103b51776242816303b5176e522858d0a7e15ec16a828914c20c7a2e9c4690391174603182308b9f11ec0e945cd816607222e5c4111131170e1c98383157e01941cd437185fe0c7c15d827a845b08b41ba837107ae16ce239838314f916be20f841d081a22f22d6c1e51149006600c8aae8b5707fc0f986f48953079c37c42a392722a6c342408789520a8c043434d86be0d3209cc4d30271169e0f387ca8b4b20043b481e50f51168630681e10c6901ae035807e8b3b163c18f45918ac216422cdc327073516561be84b28b270bbc129458b89562aa20bec63903ca19ca03ac04b02fa01d206ec47501b908ae103822a8b1302dc0e44587897212922c2c45d07ed160e532803f076515be25b84a48ab3136c252455588ba07f424d4525819e075224ec4270aa90e8e06f83a289370c4405881c885bf1a5c0f386a2845707f40f8875a83d3188c0fe85fa82ff0d6c1b48914817f03ac1aa83a0806307a4018817f017e12b424e40838106047a0bfc1ed03e61cca05fc89d03d61d02018c1e9017e08ac24d852503e607bc36f8031105605fc16f8a650b0213a216fc82b02fe21cc26780ad0a0622fc1d9812b05c60c14444829505520b7c2b843b388fa07420bfc4cf060a052417681d1015a032c23e83b3116d00c6292849b03e620ac18281ef0dbe00c405680cb116e05fc0e783b3917e13c42f482df8ac2213c155c305050215620e7c47d09fd05fe0f9817f117e11f45288a4310e6135445d417f83e6134452188ba806320ac36f8031116e05fc2bb880482ff299445f858111760734182812b029221cc26b82df042a13c453182aa8063160445d8a65117e1b7c415817b071211ec0e78577028e05240bf880510e60b7c10a84d713ea24cc00281a303560ecc4c988ff006216b4025834100ed154e23e8a508a4b22740f886cf0cd2126c292856f113e11f453281d10172030c09d802303e2154a2c0c14b161115be280889c8a7301940c3422b83d202fc29c81e5103e0c4424b845508de227c24c856f045515ce13f855984aa098a29cc4ad0a7115560a583e28a732b2c29c45458196073a29cc5390efd14a621584988a4f135c1544523877a04a2176c14903990a4e0df82ed052615ec2b385228a3309242bc82c28a23089c13d446d88da125a0f4c1e90f9113c6232821683d313c40f442a785fe096415344f1892e11bc25344c7876a100c1f641e98a0e1f5a055c387015502fe05f81e9097e129e28187d8892b12ec25241e98f9202fe0f480bf0e66125444e85590ad1088e0488222892b12b424d877f092a10c444c8463097e227c18a84d1045708ac2f08216845716d4278887c818b031411544958932126a249c219056108ae05d8022815703a405540bf83ca15140f781e5017e07a4068822b0a6e11c425386d903a2290c24a812b0db6117c365829509260c0c1ff842b0dba0ed426a82e3079e0aa4191c5110b6508ae06881ef03e6079428c8741116e0734521822b0636) (ReplayFast.packedGroup 6 0x81435146878d0e07cc34447498e921e9414087a28e930a1414587aa8d630ad426487d68d5710443a446a98d521ac414586aa8fd30a3c14482910fd1261e24083ea8d530a0414286a88d670a1c13f86b292eb11dc1cc497395e61a2a43bc1bf10ed25b6242816703bd239623a84d909fd22de26a88fc90ef291418b800703b209d416146f583de1efa1abc3570de91c9623e891e8e0b1c1445b887a8e0b134c43b449d88ee127200cc8bd0032129200ac0150e490d5e1ab87048f171e2c43d40cd819a051e0a381cc81db040c4728109121d007e31481fb0ce5005600d801501d9006600c801f01d9086e3d081fb1165023e177821b011e094a4aec2950a990efe18683be92b7085440043bf88c60efa292c1bd037e1d9214cc47b028e14920e5c1cb03f607bc3b241cb8f0e078c3e84051837a0a6402881ca90ef134443b4959852a23f24aac3030551035e06b898684d309a416149458a7e15ec4a2494984aa0c2c1244945852a0b3c4aa429d861e085a130c55d04920a741304937859a1a6248ec13312dd240e096815712cd23f6186870b0e8122f600e801701d922ee1dc84ec916f1354465449f8f0e1cec24f812d0aa325fc2a88968853722dc14d886c916f0b8c16888848aa31544567482b816624a23fdc01b001e03523ecc4cf042d1e2e16688968e1704cc38544518aba098a14fc13309aa0aa214dc2d710c5097e171831e80a30a7c14d805104bd0a661858298871b1a2c3ce42ff871a14ca14cc52f0a6a001c2b082ff0532097a12cc25905e903d607a84511529149e09985268e830c342318133038d15360b38485058e15340ed470b94ce0aa236fc00f002a0262195c469062a0cac2e946cb803a004406a4041808200fc15845c395e616222cdc0fb11e1127e3e8873b02c2221206bc0130016035a1f6c21b12b9017624f83ec8077017401d82b08a43148420f8417117514863a584150e81127e3c5897487db1e2c442435782ca05843f24213893e13b207ac33514dd017610f82b0801b0fb40068357042603d423c805d124e094454088f08427003423c859b01de170c3ec894b12b2140c290405d81de084c478805d01461b2c1f8421384261b2c36f89370e1d0fb6006835708f203bc2b284bd01b2249c385876f016620b2109c3ed0ea103d61ab821305de03d238dc41711911c2e058891c8ceb11ec45b44db8a7e0e36296819c86af0d5c109800d08f21fea1abc357071a12dc0e784db0cea19cc2524357871a03bc36e83570bb603bc109800d10561c2c4ac8751118e02d4174894d0fb224a2385c50306ad1b7623d85c303a50d5e459800d104a21241c68357114a11ec0e980ef0b8516462c882628d0b0c4c1318ac9042d11e636e847910910e8e1d188bc89371214202899e87db01bc406438d801a0fb41c6878704261bfc3b780ef097a03643cb80b50e3511e6144828310490e3624d83ed0d0a037427f84790719126e077800d07da1a1427f847901b2126a1f6c3ed0e151c960308170828b051415a4685801a1a143c382130dba1bfc39284fb05d2256c3be47258d0a1c2e3c385030f411a161f684df001a03bc25e80d909360e36342831101620a0c12a88ef07191a16077800d01b22094416821301661c9224dc00d1092204c10980b10e1624a21f6c3ed01de166c0068685105602c447e849b0ea20ba445948fd9252253455f800b1589126e12a828301620c4424d88ef8a6a21c62b08262905700344128503106d1a1607087d110e21f9a2cdc5db10910fb600682131166212441284f90626126c14182550a5e14843e882c111090e8e18984f115921a121c6c3110bde166a1c0c3b50806059c1f6433d9056097a195c3431325003625f800c822f0cac19e838d022e0e041d146c7876a177e24285de843b118c10e468d957e002c559456587660abc0e740f581ea2122290c0e10fa109f62318307043b04bc0e341a191e6044c4e2407f80fe20041438848824f08744b64067862a1732031c239120500364b9856510921f44442800d05961b2c44e806305de1cec34681610341018e2b288010aca2124442822712e6019c143800d05961f4407082450aae158c18b827d11fa09ea006c56510921f440708885001a089410c85210562133c477873b02c2018c53a82dd12fd00362b288490fa2038444280ef001a086429082b1099e23bc39d81610432094c3638127128923be2b2897302a205244d388ab0f0e0d0c2308315132500362b28849110a2004113897300ce1f4407080ef0d9623bc0068948934f04ac0a48787134b0c5452946c780b21b1a4cfc3b50bbd019e0398066834314fc038841f0a5a06824c9c5ed042d26460a980cd0399263e4d7894b04f226fa4c6c03701310ace27082b2824f049c02d81709317089c16d8a0692a3044c4a84987806e026a006c059001a0272033c6cb1139018e0318067128925d616e873a92e71594459496d806e099a4acc0e10fcd25560b082c682ab11dc0aa493780de01c440245db8a0621722b2c2130a061d4442e88970aca1f9c0b085da8ff71e2c4db46df80de01cc3a045658ea221743f3868d112d049e09382b087e324dc44b4331868e0fc2162c0df03b1090e36f83fc84271fec0a485030766225c42e82d705121f9c1098837060a095430789550b19084e44b82d710ba0a243f380e10486)) (q (ReplayFast.packedGroup 6 0x24e401582bf03b5038e07788f10c6a18c430c862f0c6624e4183827500560aec071464d8512099a323c20f056118ee31881610c9d182e15782f28987191c261450d8a1a18d42fa82070c71143628681f303e217ea286c67303de17fa133c23701c214320bcc2670c76182c27382f302f1182e13384990946108c270863b004200440ac82b289c70ba416b860a82f3004401084a309c6055c407818f02f1191e05880b30c8d18ee29482668c6f128c27646178ca618dc07085fc84cf140c133460383ee0794301417982f225e2159c20f056d099e315826703ca18ea133c68104ce198431d831b0ccd099e340862b056618ec23682670a5e2914345866684cf19ec2338307041e072405682668567193431586cb0c2e1a0c3b382cb05651d9e015846d0cf51b2e32686830d0218ac18382e9063e163452287950c751a0e14086568567083c159462b8a0618aa159c2b102a20aca33fc4290931192628386488cbb0a0418f461182ce27e2302c6050c0212f430846598c920a0432a46118c22181c30ec2810055087620b821c8c2709441bf44d78a0e140c341417989ae05e430944d78c3a135c32e462788fa0752304c6650c7219540b082811329139e50186590cc60b8430544e589ca073a11bc48303e2239a0ccc1e70e81063e33f84d313fd062e4848237140d05f63f7817d0c5105e630481330c01056e0ad818f032e0664474415b82b624640c688ea82b705e40c589768263183433b865b0022008425184e702b604c433744d7825a189a098c13109ad18960488766880b10144b7462185120bfa30ec12f02621882261c61d016a1892069c011003a034c26186ca941b28340f281ef0be5283631181e30bf51676124859c9407280c16782cd0c19280e30482d50cb52806174831e91e323c413786508c831904281863c8cff198426a867e93ff134432e495d8a0e140433b4959859a257226fc2cd12b1039e26f80e68027004c00580d493fb0d4456849fb82ce0b4452749f988061b1a4fbc15f03b127d627584a488c70d441fe43cf88c604cc1e7449b82c6126a194c0a5007e0ca24f9c1e300cd0cde19b80cf072d1aa624186a909210e461c2839e86530ca41c848e58652239237dc3290df51e36194878c892b0ca424a414f8652053a2b7c3290add161e19485868ab30ca42ac40c58652031226cc32909b1129619484a480470ca401145ad807a0822063c9490b1d02f619480bd018d0d7619480c306b9043608688ab115e101439d45a78b4e1f742d687968dd3037c37449f1865e28e24f7c4350931279e06e84388d67037c359898e93af032413348fb93ae278411d88fa93bf1a643ca49dd825e24824edc093023d276628681dc9387059c36344db8262136a29dc53b092125be0b2821c9217118c26a8a568a9311f425e85488b070b9c18f4549897e160a1e7c7410a920f3a26bc4d712dd16ae06581548a8b11ec2a2431b852a0b442a641fd83fa124218cc31906360c7450d431993860c644dc406380c6242a2d2c5ab0b4927263438ab70d221b540f586a68e5b2a7c39682d70e650c9e1938aa0937f0b7c0e586a70daa079434e434b89520d2c43bc87703d607843c348778fa207dc3b242ff86060a5418f88770b19087609782ff043926ee048811e8b9b07ec2e644db82c22a4c16784da936b0e0c53d49ad80b2026a4d4c36f015d203e23584231491076e57981da87030fdc57985dc81e712141c040f181e203ca3ebc307101d1e560f585dc8b0b0c342c2402b862200aa3c9c79508021e4a3d5c7d70f5628324c9c2050c051e8e0f987a292a30c440e4480f8622264a3f7c7ef101d244e2c4881881cb04f4072406380c6284411d891280c70904031490b9216282411e8a1a91cf03840ee459b808605da07cc59b01f2254447349a78622071a4cfc1490375264e18a882687b30eec1ec494b860e0722495c45908ae2282072c3bd01c91b8e22c84570dc5243e487823d1415238e55184c48207040c104410d821a1cdc20488a8821b104c20087388217117422c84570f25041e188828b0055040e0a98043039903b608380ed0206042c08a88e2820f04340834767841e1d9a47ac8f10bf61944141864491e323c42fc82810bed23c614782890c85010602080da91c3106444d47538f5a16243ad40c7818e008a07cc59b01f2040447a44dd88b6117422c8798828b13740a245ab8b5607cc0ff8752901f18d40f386228fdf07cc0ff86188f03191413f86508b5716ac3d347678422094a3a4c0db0241169e3a485a70f011d260f981ff0ebd16ae0f38766895316ac25485ab0e0607e43ad45ab840a16aa254c1ed09511bee01c86fb013d1ab63a486ac8d570afc50c469f883a1a7a354c53b03b5166e4a5859b13751a7e20386aa8d131a7c344410d821a24ac08288f4821b043408988e0820f26ec08388f08d2b101c20888a885bf08ac16f81ff03e61a52146c6a905191fae22d8459114d1fa65228a928d6709cc13789b48d131eb43d982830d450a3614686b30d121faa146c80f0fde0a3435c47d784e609bc50b46a98fd21aa23d5c27914510ace10782b28f4b089c50945938432164a2e7c0cb0b9d0ace25182b28f4707b430646ad8f4e1ecc13f87ac8d3f1ab43d582890d3d1ab6140828f0d41172e20c85ca8d1309fc14186ac8d0f121c55b868703da) (ReplayFast.packedGroup 6 0x138e23688a289c3147c2e944d9895a129226bc4e913a512962298ab7094a233445788590e9a003443c82e106121f940708289063e1634522835703b1130e06f8392894b1404251c507116112860b086a888a7114c37885030da509a629e853f049215ec1344495844a11be11382d3050a281a229cacb0dde141c36943f9928a2a4a0a3c18b028d0f4e0f2854c87a3007425a8452879f0d44022433788f60e0c4fe833708a603a407583bd002d033e06080cf002d0f360a480e505da062c0b7808103690dc60e784b7003d0d761b882c68653089c164432783c2177217ac1e50c210bae25b818e857713541e742b3954a085a097c12f079909ee1e8844107a509d600686f284bb089c143827a84a70b5c16e82d10e4508fe09d818a842300f41bd83d70b660602107c4fb052e134c27489ca83d308e4482419582322632008c0110651063e00889f4831700441ae40bd802202f20c1c01111c905f600886fa82f300443c6417180221c920aec011064d05660088494829f00440a74131802215ba06ac0110b0d031600885588047004406240218022065200fc01109b10076008891e80330044252401780460046098801f0022005c2fd8021002e00740ac80d50032183417582330ce610740bc40d5803a1262010c0190466008200bc01d002204c42838017003e006411985090bfe008604984b2802f0064119850705ce04c400e84bf0942005c01084a30a12185432580d505e205c430440d58a0e04c400e80190466142430a84bf01aa0b9c06e815d082e05e617b8a1e803b004400c82330b2900460088019003a05e4173818a82f3004400c823305ed007600c82330c1a0bac17b818a802304c40088019046612cc21a8508802304c400f86030262128c2728131097e004400e84bd0e9105660988acb026212fc06ac01901aa141c3c04131803218dc11981e90cfe12ca06dc1b10931035632c86728033187c00c8211002e00841078179026203540ac847d14ca0ecc24b81cf02e2036c305897d04a609d408c898e82b3056400c40d5803212b406a847d03d103560bc861f003205f4098809504a212b406d80d50196060a06ac20f13ae128400b83d7098a29941d9811914ea063c27384e307ea03520c7c211136225344bf826f04e905f60bc861f0032083c09889d7094208441298121019613142b282f2826312b4098817d11ea22f40c786510bf2195400f85050cad063e108898e82fb12fc0f441798032181c0acc4ad03d104c656085fb0be207ac2fa40db87f2186a06ac2110cde19b43348651065e1acc4a7401982fa006406a8131057604c40be801901aa135c06a8011004212fc06d80dd02b2191c165860502ba04bc4b385070cb10576283867c81b70044010815701b6057409685070c290576283865e81b712fc107896712ca036c490825d0c91036e25f8011003a12f406d413182fa00640088021041e0074311860d026212fc322815d0986055c32d812d12ca097425e80db1241057625f860d0c460044010801d01ba12f40ac866f01b618644ee41318cee05f400c80d50a0219ca06ac0d51596004401084a3092e11ac0988159056503565658178803305f430f823f003205e400f84bf01aa15dc28685f708da17f431685f881ab05e425f8011003a11b406d4019847e187c237823f02fa187c31184a10022128c00e846d0ca219b40ae85fb00320354059863501c2246a0aec62300220084251862503360bbc33784e1031e057448e865a847f05f430f820f047e188c3398635037a11742ce82cb05de198c32d830d052a0c6c45b86710cde109c0f484bf0c8a17cc25886690ca2106412a89ab11b20bd412e850f039117ce30f89bd083212c4334459d8c4a17ec00f81e8847f05f430f823f0c4a185c0f4450d8c56007c2f9423f847e0aee2838628847f0c1c0de823f05de0b2c25084a30a0e197c14a81e9097e192c32a865904aa23542ce423f8a0e19920bec61f0c5e0aec11f817d08df007c2fd86250cc60bbc32d829501220b2c237811f09fa037c338854f0c690aee286862f0c3e0844107863502fa0aec11f825305de198c165865b023e0a5406f854f0a5219c2317c62f159605f2317c17909ad187e31e86411596141c31f43f98c3e18e430d87a303d61852071c30301c5060e1c180170042128c1c9839b048e2b740c183f88c5b02dc432858883072a540c1461f8f46264a30dc6350f4619ca15dc2bb012208fa30cc6450c4602dc33642b389c20aca30bc01f0a0e17fa303c4a309cb154c52184e48c0717fc28385fa83d3257426b86728317084410788fb03d2062a1dcc3b9136910be235842f09650cde23d833681cf109c07346018266242a1cac483072909f60fb827c8b9b0c1c2e6426186160982028c31100a10dc617d83708b430a1440f4527862a149a1cac1f1072908ae1fa8102839708ac0e543ed85de0fb2133c28304cd14362868a0d02f218d2261c6230cb6004401089030c1909d631d8606847f08fc3018274857718f430d81e50c5909d630c81eb0c0108fe2d0862283d3084410788fb046a08fc48040e3926e1a2a00fc01d01de152400f40d3859a0a544aa401f9596034c00f80ef040e07a2069c4bf01a612f426140d381de034c25f88bd15960844492891b119e234447884bd0c2e038c07086550ca2187c321864f0906)))) (q (q (q (ReplayFast.packedGroup 6 0xf16056838e865709741fb834a810703ac04142fd865e26ca173c25507890976195825d05cd0b4e14282d285cf1cd425f85030e8d0976303832b04ba1c0c30a84bb085e1cac0c787370c221ce212ec607065614dc25f86050c1a182c28186930e220384173825d11ce10a424c425d8512150452285670b1a0c7c17e825d0e6110a6349848504ee180c21483a70e85181630284bf0c1b140c3864605897e1814305c5030e3d181628184bf0d260a2407084bf0d2614e430684b104ee02b43a184850c1514de303832b0a6e1812169c2d3063d181625f85030e3e1c44142822505ee262c39845378a0612fc38684bf0a6e1c0430680ad0c0a14bc52285390e9e1a2c39846158a720d3a306c4bf0a721d3c52d873112b21ca2305c3a713b10cae303860b0656140c39a432b895a13ec28187130df202dc19584d10e6e08bc10984c48c17181c3058acb0e8d182e2568acb0e7a1c5c38f8701050200ac16b8730867b02dc19e8588818f0b3414a80c707f1014623380b700a200aa303c6070e89182630587508c0f1cec3038715097e1822305c5030e75181e39d86070c13140c3a846078e3a1cec140805d00560fdc37f460588ce252a301c73d0e620b5c38f8711044a0bdc3d2458b8c2222820fcc16507ee162a0b2c3d903f20592204c50710cd0b66283887e82cb0f64250848702ea162c2b2840902ca0b622c5c3d90a75161e28387ca8acb141c451453b8a0e15920b2c16502c61f121fcc3050cb90f66283802485cb140445642718a0222c2012c4a1090e009413b8687081209c40ba853b05b3260c4f3825284e312840128277081211642ae84a50ab20ea40a3402584e20fdc2c384a104e20b6417284090aba058c01242e58a020fdc45842d984e20b641fb858685b3128413882d907ee120420d85dd07f2157216cc7cf10d6120c0f683f9110509c6250848702ea0b642548271081214ec4c189e7004b05d44c08985130612040778487087210f42ac85dd0aba0f64345853f0b6e0fbc1a383a101d203ac2e8801712f6009404682270b1623b2138c4590f9e220c0b082e5113616544be884704622614138897a85b312840ba845909520b6429d825384a60bcc4bf453b82ca058c3e142d98f9e220c16c84830a7517fe28087888bfb0b5416443f788fa13fc264813085b31e141fb886a85870b64161459581d616522fdc2e105aa21822fcc5070e0517de04a81208b2b021408f441383da120c20941f983f21c1c0f386fc83f307e40f6875e87fb16541fe453b95e62a4a29ac589016e23ba1e2c31309f2162405b852f0a6a0cac00385610789136e280881c8827104c26d42e5874a0b9220ec6e90a5d09ce51e8a2504e62582208c41d0832104439f414783e214ea007c00f028d17d629c8276832b01640ca45f3859a188217fc2cd05fd099e0f8864c810f07c413340338066021a0fec45d03f90e060f083808b170d8c2c544a18a0e12822f8c309060e1e62250c2eb0aca12842e482eb074a15a22e4c3511482063a2cac0c509fd128628382eb0fd616542e4855d0942177628088868943107425045c985d6128a2cec9130ef5165628382eb0946161e0f6855c82a7054c0e641178b8e045c2e44105820a23ca1fec3fd091507263eb81c888c71384231451d89aa1f8a1fec47514f9026e1db83e307fa026a1f1c03d00720f8a1fec05b00be1472120c02707f908ee02d805f07f908e611d890f048208e20f4c1e9121914ee241853b046d15be0c08a70847308e448344a58a0e12922b2c501114d157628087d288c710b423145598a02212a20dc50110dd0b9620d86a881cf11d407342e387e60112121c351048502a621680a88477245c509823b1439094e12982e481530d44054425384a60b8a29cc4eb02b10b8e17482e30e410b96129872b05ca217a28fcac710de1344434417782ee1272123c24707f913860b784e08a1b10443e6450588ae11643ed44e785b6146a161c227058513860b6801686a70d4c1bf44d982da04ec0db40a9815205bc12144a58a021b5a251c5010e79114e34f871b0e990f264a0893f0792248a13bc0671596114c13b88af094607bc3f244a3894609dc46188af08a6019c25f8835016a216425f8835001a21e4171860f0b1e1574155427784ee128e25e806684ef141c03384bf08a6228c41182770f9d0a1e208883084ef0e54423406784ee019c22984d9116109de2298067050e09dc1a7c497021e2aec258853885830a5416888b6850f0a1c3ff82890fe10a1e1488287108d09de0338453094a0a24282885880cf019c458827708a60b040fd84ad0f3d0b060338277095a1e7c160846d11890b0603388b1060e114c2e685310b1e225416b831e84ef019c100c4a31199019e28184e708a6019c256878503c61f3a033c4e708da14343c2831508a60804273884709f2228c03380b30a5e1f3c44180e1058213841d3889b086a2b341a788a90aea1a342e884d1128609dc49a450d895a139e28184a489cb13a44e044e395e61552252c501115d0806100846d0949080627184531162080426cc28910b50d7616a816103b2150429f8a450ace15ec2c6835c8403138c3a784531162080446284d90f3e0c1c2e685310b1e2802271c50309c504a6094801689c71ce426c84a509c6114c3c281f500ce14bc52287cf108e03840ec81611105) (ReplayFast.packedGroup 6 0x3741758436871b1f0c0ff875885eb0bd43e7435394d603ca044c3bb01110cc6271868e850f22c40b3888684fb101c1434265852e0992130c50709450216042835283db07b4132420589a215d44ce41ed840a07cc0f684a90a020fdc39e42058bf207b610281ed090e1a1c13e83d90f9502f6239838301d603a405e8261002d09962838265004a1c0c280873d01ba1cdc308872a84cb0094283826503f20f9c1ce426584ca07e428084bd05fb126c4564265866207e20d9c27f1315047608f811d010202f20c5c0e502920bb405c80c30316138404081b28117022c3024011802206e2073c5e90ac221cc13240258a0e0bf4073838d0f9e120c01285011162154c3c281e706aa14f42988589097e208a1aac60b03b90096012873885fb039c1c6856481cf141c1dc838d094209ac20c82fd1486039c2ff81e706aa14f429885890a72098a1aac48308850bf620c84a105fa079c1aa82eb0bfd0d5620780e514a20bb4227818b06aa0e6a17ec2fd0a72106424182eb0bfe098c2c4852f148a110e0ee80df0722063a207c53908850bf620c84a101ca05242078443079a154c176842d0316092c040816f0bba06cc17782250a0222b444f82fd1005110e1758263072a129220cc2eb0a75103e2f285f487730bac188438d8a0e0e3428084bd11610e761dc84ec871b13ac06a434584aa09fc288433d88f6032c2b743398832227a198c4bd0623141c2ae42f583fe1d8a149c3b706a2024c1bf833908c60e1c074839c84d709ac14942a3881e0eac248426b8a0209ac17a82a303e6079c42585530ee50a8e3d987b903fe0a8a17ac31105ea09bc06e8507108e2114308883c86230bac13742f58a0e1eca151c5530ea90a4e283883884fb173c1a5426b84d612f4137c5070ab109ae283871907b2210a134c0bd0241098e2808826842b101c47041f7880e09da0ebc1bf02c209a40ec826f04d61462029c2951292014a0d5c0cb0aed04a604581ab0251071e0f5831e838b03ac0c3408d83d6277a042c08d010a005a063c17b05450146040842d06a500ae25f84bd00562094063805105d6037440d88350f6220cc0f58610818f0714015c02b110a031c3e8404185de0102063c05105d6037445788ab0c161682015c051005605ec2a985710fba071c2b8879700a2037417588c105ea230a015c0510a8201741fb834b018e0c1414083f904fa16340158a450eca0bac1c640c78f6e210417580dd10b2184442b4051818e01440bd84bd038b20942b8882c818f031c25e886d03ee0142063c4bd00a2031c52181d70f0e229405b8885052a1f4414d830b02f6212412a826305e2071410a822704fe0cf4299829284c72214048860905d622ba0ebc051018e12f4521817b038e15c43ee85a706360bac46140e384fe095405b831104c614d40eb855a818f0fdc063877910761efc43685bb097a21d2063c0e31092038c1fb87750f6e0794063884081c70fdc14d80e311561e1c44282950c0e0cac25e88a481c70a6c19880e30f8e1f840a682c1016e12f42d340e385020c2c0f2831f0b1e14c417580e284b3105444e41f7868a21d20e3c8850ae222320e2c8010ae2201a028c3f700a20bcc38a88170ede04b441281f705c2206c3d881610aa101461fb805110da1c9c3bc81f7060a20ec25e82810c5a0712063c7750582215a028c3f706960174179849f07ee0d2c292805d05e6235c0e3860d097a014412c80c710a50146420888d04aa0a04028428b85160a043f941d78ac60c5c0eb4397812610cc0dd433b81be1682191c121010602f2152c16105ba0872151c40d08a50a7e2d7843d130509f643b8797111a0b5418f858f0a6209f406e88c0838b149443b879710a621d42fd888d07f20a5409681c50b1d098619d839684b71804191829e81c71d0415180e31121071e397871d018e1c9a0e2c56d0a62071c0e282a50552110c12d826080ef0d6403b438d871a1df212cc1f7037a0c1409682588a9b0bec2a6460d8eea1df446b80c68b4303cc547896c8ae30d1412e453391a62b4c46d40d381a6095414088710ae101062bb89bb01d201021a2c34510260fdc3ba88410f6e07942c4852f148a1a2c1758858868b0d1440d83f70ede1ec40f28533102e037417588330c2220d2299c53305d620d2299c1e506350d161fb8533068a16ec38480b70f8e1efc06e87e105d61f94201825505020c14131855b0c1616843d482ef12be287a305c0df07a3012408783d08b77079431643458efa1de406e82eb0f361e743b280f3065216ec3b4834512da037c4dd453386620a0414b853303ca1f1c14082970a66079405b84b7029a060c3f043318eca0c1412a877d059a0cc4175879c866306fc14a8167090a27ec2a785790afa037c12485b90742112c1984533853600aa233c0eb002d096623380b712a214cc199850f059a0a54152825900550ca616d816701e629a4194429f861a0a7a304c2950a9e037c08f4607861a0efc26a870a8c0b020400b4583815a0bb217ec22705f905360a68a67077d090e2168242829b04cc2c1413d827a053400b4603948a251a2c1c4d501a5159e14285828657209405b878685770ed420182ba854723243a0887884bb0cac12e8541095a0a8a2a0c32b0a6f125c24c84e7821e2aec0758a7e8853117c52b41d785b6089c19484e703ae1ff2195c32b0c11)) (q (ReplayFast.packedGroup 6 0x52431380ad018607c404382671042184440c405383e2014c061c3a905b2141c2c54053821608dc52285c503e2120c0298491066209f205dc01f04d6019c01280bb072a12f400f84088177007c283881480cf00940078067097a03741758199037607dc06180bb091e141c30886d08177003c03380dd0dc6154c05d40c3801e141c36440bb8906003c16f84910a0e0b1a033c01f001e141c35f4025804a003c252801f04d6019c1d484c10a75019e00784a5046e17d42418067047e0344061853a80cf29142e2800f0bea019c2524025801e12940f8801f01ea120c0cc802504d608dc29f85b7026212241d4853b073a0e0c0228213068e05741f7898708f6059c1da823f0176136a098c00f094a007c1358237148a171407a802503e209942418131047e052409d80ad02aa075422a847b092214ec1ca827c8277003c252808704ce098a098c00f094a007c1358237148a171407a81990906019a061c4590185010616680408187101c0a340bb866215544b9883e80b7016c0b94067880e07f2029c10b028e10043c983950ed9007e029800f003e0b7c532854908fa073c05384cb0261007e0078507003e1a8c3648053063602a200fc50700a6003c033801f017602a200fc00f003d02ee3d9831b1079019e02984b7001e019c0b882de80cf014c007806701530bac13b406780a612f428384b7097e019c0c183e70d2a24ac09d81470d8e0ea40b382d880cf120400787cb0d121eb420383a908b20c2c12a80b5092211442e3405380a6098400784a5040607b4188848304de239c29e85310b0a1b7411f4053801e129402981f10621014e00784a50622120c13788e7148a171428380a908220eac15182e500a614e42d98263072a14ea029c067042a014c0a340a9801e0c4428385dd01520c6c03340538882116c14385de80830c0c18f401f803e07cc0f886b8803f1a8410387b2801f141c00f800f01760bac0b2400f801e007c02082eb097a228c1fb8785097e0ee43e788230b860d52020c053047e010400f82710bba0a5414b800f06220e4c17185b3079e174428f84e905ca172c47e86ab0185014e020801f04e21774007831100a6098420985b305c9014e14b81ab03220bc428f84e905a2272a020c01f04e209bc2ee8297001e014c29d8311037e053c11f80bf09d608c40af842705261044020833905ce05641314041874a120c020826e82bf0a5400f8271052e147c27482e511fa030c0af82bf048628541d28410829f007c13880530a76003c521851f09d2274424483a513a610b4208400f803e003c05d82eb029d05960cc886a8177066407a400f801e12f405d823f03ce0c4205dc5cf001f0a5c247848d003e014c0a782eb017e0c4429d81e7047e290c007851f09d20b9405d8411041227c20a7c01f04e20fdc17a40bb885a28fa029c4a10e7202ec451404183ce117424885c5148a077406f8272803f103c00f804100a6141c25e84a904ca0594391831b0e55014e00f840f0952099402980f58a0e106a029c40f003e0984020823f08ba0e02020c507003e103c18884bd02ca1c0a00fc507008203d42078053097a053c23a84b7003e13fa0a7c1e7029e162c43f414f83ce12040a784bf07a210742ce414f83ce1a2c308853d0a62162425f882080a7010407a840f029e1dcc20384bf0ed61dec20c805301ba1dda0a7c40f008203d4305814f0f06037419081fe829f182c2d0877a8083141c07a84bd081e03d43ad845d008212040e480dd097e1eec3d685870f661f0c2c4840705a20a542978531062e171c28d814e8393103c07a875b08ba01041f386950b0e1ecc3e18481097e0f443d6875301be14bc29885630b8e0d140a7c4910f4e0e9425887c88083141c07a84bd008212fc07a404181ea12dc0c1848f01ea103c1e8838d0f661f343ad85d104b607fc02087a70d5a089c50540f58a0e053c26085dd04c6103c0a78311047e079c22e848102ce1a2c29e853f0a6216dc0e489a7015a04ac22180f50a02131c456444387ce0e4c0e28044829f141c225840f047e14ec26e831103ce110c05585dd02ce1a2c0ac853f099213342db8407081e08fc0f384810d520fbc1d2834708222aec1d0843307ca03ac0a7444b8622103c11f81e707ce1a542ee81670a021b1c4564443881e08fc131831103ce16242978a450d161772163c5c50b8e2914298868b058d10663c189c30ef5103e1fb840e81a70c0c53283b3015a04ac069413b9042014c44040cd84460324066811b02760732207c5cf081d10462838568881f14ec20780bb04c1103e283826f148617741888501115a168419480df1376200a1ecc5e109e1006e00d82ef027a124a09dc13b077702ac233433183ce0cc2151c457054508fe28385fe83f31044290408988e60222012c3e7004907b60bd81f883b709ac41d41bb852e07b20ccc297004902ee1c483d8815702ec055416582f60592008c0910aee26ec00881ba8187120c0f381db03310146049842d13b6048405280c309c206d411f819300a10ee624084830f9d064625e8ac30321014e0df816700a50c860f382eb05ea1dec14a82d10a9d0a4e213829281eb10cc07a41ff83fe1eec0f3877685eb0bd40f381f30f0907fe0f981ff0ead0b1e2ce887e80a70a5424082d1080e014c163844b0641096e14a82d104b50e5e0a883968737) (ReplayFast.packedGroup 6 0x18e0bd805c808f022405e8392804709842818258803714e406681770116008c1f6811f0106006c1dd402382b2022c29c8023098202ac015811f01d604f41588047044a04bc0b6823900c60d6c0c3817f06d207a2097c283025e07cc237830a82b3008c055802b0b2a0e5c09e86b0828b072414981e506a904fe16d82fc811702ac111853902ee008c045813f028a056209fc0930122020405582230a7205dc0be8023056a00ac2ba4023819a008c0b3813e82df037c4ed4167805605dc177816d044a0b2c0b781cf0556082417e82d9006a11a418a822702ce0b2424283290af215f417185e30a8610cc10b81df09de1eaa0b7c16d028e140c14281c906aa0e8c0f289ae82db0854281821a827f0334011817705de12ca017c1cf044e0bf2011c02f02de06940b68022805f00bc08f80eb004604fc0d78522827f00bc08f80eb0046048406484c1005606d41de813f035e11fc123402f8156024c0408091011600bc2914129834a04a21d6c50304290eae281820885170dec01e8180801f003c145402b801e00aa12ec00f04b90cae007832a84eb003c13a4357801e0d5a1d4c00f0e090a6e007829a80bb003c02e400d801e003203fc00f00fd0e96007875c8747003c1f8439d801e224a1cac00f0d990e3600786bc8707003c4094381801e21721aec00f118d0d5600787a08673003c36a4331801e1b92193c00f08410c8600783b08633003c4204311801e218a185c00f11110bf6007888485eb003c44b42e7801e1baa172c00f0e950b8e00788aa85bf003c42b42dd801e232a16cc00f115d0b4600787dc859b003c3e342c7801e1efa155c00f0fa10a8e00786a68533003c39d4293801e22ca143c00f11490a0e007889c84fb003c43a4273801e1b12138c00f0e4d09be007886c84d7003c43d4267801e1d32132c00f0ea1098e00786b684c3003c41b425f801e1ec212dc00f1059096600788248487003c387423f801e202a11bc00f0fed08c600787ec843b003c3d4421b801e200210ac00f1019082e007876e8413003c3c34207801e1e3a101c00f0f2d07fe007877883fb003c34e41f7801e1aba0f9c00f100907c600783ae83db003c1d641e7801e1a420eec00f0de507560078774839f003c42441c9801e1f9a0e2c00f117d04be007884e80fb0a24070835c80a7014c24c4035801e22cc0e78035116210ac39e8423115a12b43e9878903c2221c0b082dd043a14e43eb4035806a1f4a029c07d087500d600788b308da003c45988a7095a07143c4873d064e14f401a807d039e0ffc0e4889f115a014c1da832f08be04bc3c441cf801e126445941c98fa607240ea88b100a61e240e2873d03c2073a0eac00f0cfe22ca0e7c00f116611ac17e41c9801e125c4594053801e014a0e2c00f07ce22cc24b8499086a043c0e28aba820b26dc0828928836f003c0ae81cb001906ae007821a82bb03bc0ae4177801e052c3c3800f0fa200ac459846910da22bc269888513f615e42f1829c8297052c0bb800f0a0614dc4664177801e05dc0a585030a6e1e843f3800f03ca0c6c44b4177801e052c281853710f5008e01181208297003c565802a819f033c3de84d10f81033e269851c814f057c00780a70152057400f827703560a6c0a58183019e05da0a5c25105e102a600f80a8814f057400f8277014e06ac060800f0e0a13a40c189111382052c0a741778e0a13a4510414b8222289a060c14b0b02109c24e859b053206d41ea80c109c1033e23b814b076e160421383e302ee13640db816f019d029e00f8277039e290c1058a6508fa152405383fc8377003c12c88aa8357007c2e482768333003c412895b10d9060e0c18191801e11e20c1c00f0daa1adc14086bc82e705cc40484d30fe905ce26884d50ff105c608a8aac82cb003c3c5415f88e2007c27e827682bb007c2fa414f801e1b5428186f2828f003c2ed413b801e140c3f34131801e140c3e840c3865e0c62043c00f110a0c6c3e8401f895a007a012c00f0fce09d406180d2803f003c00f802503b61af43db800f001a07bc4244025803e021c0988503004904c60078131010f003c06980870276003c00681ef0aa61f9a09dc5530de5021e00786c510c61efc14d80870a9a019a098c10b022e04c400681ef14861f82098c00f07ea1baa08bc00f0dd9042e007869681eb003c41286d510da0a0c12a84d10745034e00788b30aa621b2061c1ef0de502ee007800d0d4e18443664025801e0092043c00f0dea1b1203dc35900f5007e00f8503095a003c0438a431155021e0078849004b1b543e880e10b42221200fc4ad010e007c012800f0f6e07bc18d8840810f003c00f84ad0d79019e14481ef0d321a3a00fc4ad001e0094181801f0de61f9c1448066803f0094043800f017612fc25e87b10fba073c05a84cf0556157c2d8800f14860ecc00f87e081770a241818066810f009425f800f039e133c35b80d30d99019e0f7868f148a163412f4025801e0094029c4ad116500960e7829714ca15240538a4308fa122a00fc12b0851003e2838053004a007c3dd800f0376019c2a982de80cf007c00780250f76014c175827701ba1f341da86a3097a161c1d485050772143424885c50b6a0fac1a384bf0f5a1a2405a811680a70c44012c025097e009400f826b00ce07c405d84bd01ba0bac0cc81bb00a6))) (q (q (ReplayFast.packedGroup 6 0x362038c0710061009607780f9029207440758297016e140c01240f98396003207bc3a90396272a079c01b018501d60f8820d00e903860fa800d038202a416380ef001a09bc04181db01a603840e3858d148a07640b0831081d713ec00a40b5865e00c605a8107006204a41414031816a226401880eb01f203dc44f831501e6045c39982a50f91045e05a8107113614a4141410781e600c407580f9016a03dc44f83150506041c399872d080a226423580b5092e0a0a083c031016a0a0c3e486110336226207bc0b515960a0a075c4ad050602d605a846d029502d60a58155020e03e40af825d01ee03ac17487d5094e1ed41448031097e1ebc1828255016a16441fc40f781d6052c0aa810701f2057c12e82e90062047c13b85030f2a29142c6860f022e00c407b411f84ba00c417580f7029d03ae0a58155020e03e40af825d0d761a9408f815d0d8203ac079415d82aa041c07c86a50062140c37083f505d61b6c13b861101e5047e0aa86bb0502152c35a410782aa041c2a38155020e070401884bf023d041e079830700620b5c0838289063e163c29885cd02ba140c45c415d820e052c0ae8508820f0b5c018884d0b9a14c4281858f10a2183c083415d85ae0c1c018814b05120c7c2c785310b9a057412e8431116a140c2f788b9097e20a20aec30700620b5c144831f0b1e14c42e6807d0fa9055629b814a829f140c428414d82c20b120a5c5030029051621e85af138d04a6117889a823f03e436786b50db218b435d4117902212fc4284107897e204207cc0f90f222b2c10340f98a061dfa07bc07d01e703cc445850310f903ce565830a81bb047c4df80f90185036600680c2818b140c0e740c3829e00d627d803481830cac14340bb86120c4c12c4041956e003200ac0150082007425e825c815302a4137830703fd02a6181830d0411007602084bd0082007407780a900820074077800d014e12fc0c880ba815302a40e540b381de0364059892880830074077801504ca0a4c02080c104d501060778293052e029c1aa81ab03920bd416082dd0636080402082890701010617a80410b1e16cc29885cd06b9030613a81ef0391007601a81dd002a099400e80b185ea02c452181c901820244177818b133e080416e843702de1682060c293070202c42f282610502290c16e805706ba072417a821507460ca41128201079a10b40e2822b065e2822058c29306aa07240a2830707020bd405882150122030406f80c304c2095414086030b1a0b5c1fc40c38ba2164a060c01b07260e4426240b1860e0b4c2c6858f0ac614c400d82610b120d14261835c803b00d414981dd05ea0054132826b02ca02c4100801d07020d5414a8293028a22dc16e801b008e098430e835c803b0a4c0b282f50702030c0668091039206fc1358303003a0314130825505020302066ca430bee032c02840c184d60a540e280c105ba13a41d4841511ba09242eb84f6818b13044ba80c915860d7402882dd075207340b581c5082a06bc08b401d8122007425880c109d20ea418e8a2081870e0414982f5042a0bc424a40b1806a0bd414981dd002a09941f3814b04d607244fd857d0b7203cc52182dc806b00ac00a81e7005602a425f802b01060e5401a82e701ba09cc14a802b067207f4175827707a60a8a01ac02b03fa0ce41ca8035099e12dc05884df018a09ca058c02b137d00d60158263067207f40418395097a0cc406c80b1029a09cc01a81f7137e041a01ac02b01060bbc49e84ef127612c41cd4015802a00d401582a3006a12fc00a817b04be0aac1668ab505aa0a3c0068a5c8177036449380b3816602c412d4035802a072200ec9b70502098426080c912ea0d742fb816b05ba030c0e24015802a0074015803503d60bd416a8381017616341fc80cd04c20c1c1aa80c902aa0b74308853904010336015803503d60bd416a8381017616341fc81610ace085401182190baa14ac16a802b0962071420f819d02560adc26784f6817705840f5802b148a0c5c3ca81d90402037c49883a10bfa07141fd83f304f2107c4cd401d802a00ac01a81eb05ea0b540bd826b052a0c0c179815d070100560bd80cd0252058400a829303ba09d416a826b05e6235c2f98146802b05840bd801501760ce200ac4b7019a00341298175002a0fec07b801c817705ec02e80cd071a02ec13982f3052a0c0c0aec0eb11ae075a05dc0dd05d60b9c05d8276825305ec06682fd05ea0e54006831106060b8418c806705d60e7207ac4d3138e272c1ed820e816f04a405b847705c60a4c19c81cf156e029c14b815d01e904a605b847705260ce4006826f014e0a6417e82cf05e6083a05bc2930412115419c80b708e60a1c15589bf13e600341a1826f0bda134c14e40b78396003409e4081810204a2058c0b1066202dc0fe40b1816a02c4101417d9576125a0b6c43f03f228d20b3c385031d0566281829881a7076c144826e816702cc05a80d2827b09bc10482fd05820b8a08dc675067902ae4c880c9039a05041dd811b01560e640e6817900be03da097c44f092d045e1978a3a81d705840f5804105fe163422387e881a7082c3b58acb0a061dc2066cab7067207ac0f340bd88060b92045c3a909ad020e02e829b052e020c19c800d036e26fc08b80d301ea073a041c29b05ae0e5400681ef0599) (ReplayFast.packedGroup 6 0x2dc0438277076e2b0c1f2401f803203bc0c1801f00430a240628014803f03bc06c81170556082400a81cf01de26942978a450d1e17d2002c0ef000a10d42168433002609dc4df80ef01b2034c00f828903aa0aec16f401f84120aec1714013803e09da002c4b3004203bc00e80d90026005427d8005004a109c13b8503010e09ba012c3a903ad00162598013003a03bc06c80830342005427d81af035208cc0bd8113004a0934076898112d6273c002812502aa27340218ac3030227441e08032804b004c00e80ef01b2045c06e8065157e03b200ec1cb004a045a00cc0290396052408b401381de0074015811f0032009c093809d122a017c0788ad10025009e077828c803300ac08f8431003a06b400c80fd021204540138acb09d1009e01380ef005a258c56580b0805b245401b803d079100660158431003a03bc01684e90062012c4a98915006e0062025c10113a100c60b982910a3d00b6565802b803a01fa014c0ef03960c7408b8a51076602da00ec0ef0042007413b801f137e020c014401d81de109c041801d004a00aa00ec4fb003900ae08b81b109d203da014c1b1035a25a40d3897f024a00840bd8437078208cc12789a3006629dc4e5402781de0204067402188560d3a00cc171125a2742005c2ef0055000e1df8a670a4d000600189e9005223e4010800b005223e400189e9004e0002005c02911f2012c026898913aa002c09b89e0801700a447c804f13ca012c4c4800313d213cc54389ec800312c401488f9000627a400589e50002097427789ed09920352005c00b005223e400189e906de278c00c89ed0cf20f0c2cb85bf039100660018019085e14242ba40198992006401488f906de278c01680050016000c4f48059078207242e0834100ee03bc08880d9096e2b0a014c03106f600c41ba806113ca00c402a800b0356167c18089a113c601a44f08029000a00c40ce81c507160c940ca892e80d3000c27a89e880c3000c01889e90c260f7a02ac00313d212bc4ea80a107bd00c600189e9006227940ae80048063001400189e9020e08b44f14029812e00aa005c00313d210340b7840307ce00c4005837506f627941f4898900aa0b94014825c80ab024c0d2808313c100c600184988017000c4f4840d02de100c1f3800b05ca097419a802988e629dc45d83e0801723e41f3800a804f065c4d0400b8002279400189e91342002c4f1836f004305fc002400b80422624025817b000627a4018802d14ee00144f68111001619e2010c00113ca26a44f1802d000a02bc0bd89a10042044403b851706020712000c00313d200040b24021809a009c4ea400b8b320d0403b400180da05ec00189e9009e002c4f18001046601541f383e9131205a44ea823d13c200140108a7712e226844f6802913de04441e380c3002a01dc4ed81210a2a0294030804314f2005c091813880ab0004119804f02f6001402a816913aa08f425789e1036e00842d1897113420d04014811100ed01560368003037206d4010c00313d2068c4c483e9093201a2000c17b000627a4010898907d226840278005022201545538000804305ec00189e9000a01d40d189a113c20444000802109e627b203ac04f02f6000c4f48971005201ec03a80218016278c0108513153a013c10983e700a901a6027817b000627a403c83c100d101e600189e900b201d627789ec80d307242de8a9d00a9016607585748017000c1a3806d065a0dfa004ca9d0355000e00589e500d223e41be8075000a053c4f1800905160de41eb803d12e210c421189ed000601644d68119013e26842a2892f04a2070c4f082b9031a0a8437b407580d223e41be800b13ca00140a789e305160f5c03c8251005601d203cc06911f20df400589e5000a053c4f18b0513aa0de44f6800912e201e44f082b9054209c40d38989057e0c4203cc06911f20df400589e500f2278c0a7800480f305ec03488f906fa084421e40758b6610f2034c005001627940af837713c601a408889a080d301a425589ea80d3057c0e28aab0699002e002806913120dcc03c8a7f11f2002c032818712ae278c07d8009030a03fc4b88233071201d2033c1d90a06005428184bf0fbe019c0f284ad0f31019e29b8503097e1f7c42a86e700fa097408f85f1111e0b5c0338539118901f628188550dce01f444741d984b6140c565882e831323cc4e3818912fd01ce03980710485075e27488f681b70e9406d821a83a316bc0b78266811b08fc046821c827f096409f85830d0904fe12c80c10d09036e1d2813e8057036c015408183c60202067c7830ec207bc34d40b18a3e033c0f786c2810307ec3e64049940a286411a8a2a8057075c061801b03ae030c0e882cb00da00ac17e8259039e00bc13f82450aae158c1a280df00920e7c1c380808057075c06182f10056140c05841d7804a0bc20e8c21b01d60eb20e4c359064d07161ac8320836f0d64114400186b200020d5c359069101561ac8054833b0d640f6403186d600c2039c0730061066e1d380308323107c018418786d200c20bfc36d006105be205803082cb0d94018415f86c600c20aec361006105561af8030829f0d6c018412983c20a9208dc5ab0235047e077815e822f03bc053405194860142083c3670061003e0078383050a08c2006c0c31392003207cc0c30396)) (q (ReplayFast.packedGroup 6 0x17400180c30002052c10d82f7001e25d4112834b0025003e17b814b04360bf411281cf001e262a006c16714f9002e0e8843d132d001e00382fc800b03cc001c003000a01041794003801a172400c801b01de000c00b800500160044041827702c625fc0a1805a801b03bc002800b0022020c0a2801901de000c00b8477000a026c07780830032005c002800b0082000c1ff89c5033616cc143827d00ce095c00680d706ba03d4584401b81de020c002800b0022006c0c889c7087a2714001819b0b660b4200dc4b1003203bc001801708ee0014005804101060be401b801b076e10941f1823b0131006e0778083000a002c00c804105f21b7c02d835712fd006607780050016010400880830006006417c803711e601bc4e281a1046e086c10e80fb0606071c046858d084a29144fb81888033001402080ef0106002c00884b100e20bcc4794017800a0104179800500220094077800b010625a400b803f0072041200bc0ef0106002c0028041002200944b481570006005c04480b2802f000c12b8089004203bc00580830ff620ac00f400581de000c00283f501f1001600280ef029609bc005801509f6134c56189c0802700bc4d8401184ba12f40ac8264801b0dc4001400b8186072c00880c3022e2722004c17506ae0a7a003c1610555000e000801509f6000c00580090872001a005c0010186005427d8003002600144df80d90031001e00689c90115000600a850300060b6417182ab002a000400b800705fa000c16c82e30556002c3084017804200b41a982fc800f294417e833b021d000600380150006005c05d85cf0a060b8c16c8001050e118420184b10061005e00181768017005427d800306ae05d41a58439001204c42e7825d03d6081417140078006006c004843902ea0d5c00a805d0262265c17982f7000e13041a5825d132203240f585f7032600ac4cc4009818e02f422940078036000c21c817506ae00544c185030219000e00a8003000e008400580110156000c00380210016004428182e3002e0a6420b84d10b9e0a1c23284fb04b213c42f385e90b620cfc00e832d001200ac01180b9004e00a404a82f7007500a60ad84b105ed009e0a0808502f1008e2e781d302a617dc22688e3043e086c01e80488013000c00380210016004428185cf050e0b8c268825909e2179c29680170532105c155800900460734090812b00da067c0b082fc804702b401180070042000c00580110a06005c258843e8047000c00380210016004428185cf050e0b8c268825909e217a42b080bb043615cc0e7401d84f60f2c0958449078a073200bc2e309a2173c1438465079a0bb42f2805107fe02b405d80b5004e179c2f485b1067e0f2c224838e8023030c00e800c8017140c00180070042036415582e3039e1184268800b0532005c0648023002210fa011c00301b2005c003802101920b8c0e7800b0532105c26884610556008c008c0110a7e15ec29e85e3042e0bec17e8a5b02c20b0c10d40238006001c01082e309a20024260816b005628ec51682ad13ad005e1718003000e00840e7800b0532105c15584d101b213ec01180170052040c01588e31475009e17184d108c2085a00bc0bb09a2118400b40238176000c0038021039e002c14c82e309a21184155843f002f004429e85e3042d0046498814d05f9002e06c83cd05da015c2f2818b085a0964177802b0496086c13f89b880130b2c0c5805c800f0c5400480070262005c005812905f9002e33585310b1e018c18a84fb063e14e401140078382009c0198259039e070417e834b000603e400380910016169411281b2800f00cc12c81cf04aa002426881c105fa000c1a580e501f211a400385a5044a00bc13f898b141e04fc157811d04d224cc21684b2800f001c00484d103820d2c00180f905de010c2f3850b00220ffc27b4043805a0022003c03304b2073c12a800909a2070417e82ab00060d2c07280f908d20c540de84f901b600b404885e10bce291400385b1057a12c419189bb037600ac06f83cb088a077a019c4fb03ca04ea00bc0090006056400b850305f9005e28181c101f202fc00d80e504b200b42f085eb0ac6143c2e980c1072601140e780df01d204d41a28017011e086a016c4d108d20c5410b40098a060b8a001c10b0a0613ec019800902b200b41788003014e033414d84e9075213e415582e305fa06fc14a8043055204ac2a28287005615dc064824b04b2288c27882a70bb1010e23083330bce0a72001c29b0042042c28182e305fa04f414a89bf0afe000a016c00902b20a6c27d84e9075213e446f802d004202a4085850305c60bf414a85270ad62884062800704da28da016c4fb07520a6c27480a71396288418e802d01a2032c2bb8000805b0144015802d145d002627d83a909d2010c031817b05e605b451983e706a2071451b8a310b5212ac004404380c605ec55a82f3139500f60358240806f030c051807311e500ce181830f0525000610d8259039e09fc0cc822100010096012802080630ed405a84d1056500b612585ad024100ae17180b5050d003e00781cf04b209fc10d4029866e046a013c9bf00360d2a011c1470502008a012c12d01c100861d58014803f019c143401987521392002c00501de006406c811701a6007c0958021041204cc171801509f6) (ReplayFast.packedGroup 3 0x5000e000c00483f30001001e0018373000100160018007000a000400588fe800305f4000400b825e0002004c0530001001e2158000800b10d400040038932000600180c3002a13e40a5800105560bf40df80071486008418a8469000a063c0e784bb09720964060828704aa038c10d800904de134c1ee83d88013054417782b501ce1f62002c007000a084c00180c3000200d402384c4800f000c061800f0962052c14c800700ba0004004847707ea0bcc0068175001500260a582990006030c00784b10322001c000834b0012063c25a8a7d1576139c1fd8982801f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17481 : (runProg 6 (evenMask 217) (s17481,get4 s17481 0) p17481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  intro h60 h64 h80 h88 h103 h104 h120 h124 h127
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u118 := (R (R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120) u128 128)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s17481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5368 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z794,(R (R Z7542 u104 104) u119 119),Z794,Z794⟩,Z2243,Z4050⟩,⟨⟨Z172,(R (R Z5656 u91 91) u96 96),Z172,Z172⟩,Z1203,(R u45 Z2383 45),Z4686⟩,⟨⟨Z363,Z6807,Z363,Z363⟩,(R (R u29 Z1483 29) u31 31),(R u64 (R u60 Z3276 60) 64),Z4919⟩,⟨⟨Z570,(R (R Z7299 u80 80) u104 104),Z570,Z570⟩,Z1871,Z3589,(R Z5139 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5457 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z931 u114 114),(R Z7640 u88 88),(R Z931 u114 114),(R Z931 u114 114)⟩,Z2264,Z4138⟩,⟨⟨Z192,(R Z5718 u96 96),Z192,Z192⟩,Z1323,(R u113 Z2517 113),(R (R Z4770 u79 79) u87 87)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z6902 u80 80),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R u49 (R u1 Z1669 1) 49),Z3395,(R Z4979 u91 91)⟩,⟨⟨Z590,(R (R Z7399 u80 80) u88 88),Z590,Z590⟩,(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),Z3647,Z5185⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5527 u87 87) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1006,(R u45 Z2298 45),Z4306⟩,⟨⟨Z282,Z5797,Z282,Z282⟩,Z1374,(R u120 (R u118 Z2776 118) 120),Z4828⟩,⟨⟨Z491,(R Z7013 u104 104),Z491,Z491⟩,(R Z1761 u114 114),Z3464,Z5016⟩,⟨⟨Z671,(R (R Z7431 u80 80) u88 88),Z671,Z671⟩,Z2136,Z3732,(R Z5245 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5589 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1117 u54 54),(R u45 Z2335 45),Z4462⟩,⟨⟨Z308,(R Z6716 u80 80),Z308,Z308⟩,Z1425,(R (R Z2993 u114 114) u124 124),Z4866⟩,⟨⟨Z518,(R Z7145 u104 104),Z518,Z518⟩,Z1823,Z3531,(R Z5066 u79 79)⟩,⟨⟨Z778,(R Z7501 u88 88),Z778,Z778⟩,Z2183,Z3873,(R Z5293 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5401,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,(R Z7568 u88 88),Z798,Z798⟩,Z2249,Z4070⟩,⟨⟨Z176,(R Z5667 u91 91),Z176,Z176⟩,Z1209,(R u64 Z2452 64),(R Z4740 u96 96)⟩,⟨⟨Z367,(R Z6818 u88 88),Z367,Z367⟩,(R u29 Z1504 29),Z3319,(R Z4931 u79 79)⟩,⟨⟨Z574,(R Z7308 u88 88),Z574,Z574⟩,Z1924,Z3595,(R Z5146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z959,(R (R Z7669 u88 88) u119 119),Z959,Z959⟩,Z2273,Z4170⟩,⟨⟨(R u65 Z233 65),(R Z5732 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1330,(R u49 Z2531 49),Z4784⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z6935 u80 80),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,(R u113 (R u65 Z1704 65) 113),Z3427,Z4989⟩,⟨⟨Z601,(R (R Z7403 u80 80) u104 104),Z601,Z601⟩,Z2045,Z3689,(R Z5203 u79 79)⟩⟩,⟨⟨⟨Z88,(R (R Z5537 u87 87) u96 96),Z88,Z88⟩,(R u116 Z1024 116),(R u45 Z2306 45),Z4350⟩,⟨⟨Z287,Z5838,Z287,Z287⟩,(R (R Z1385 u31 31) u59 59),(R u123 (R u113 Z2921 113) 123),(R (R Z4838 u91 91) u96 96)⟩,⟨⟨Z497,(R Z7069 u80 80),Z497,Z497⟩,(R Z1786 u39 39),Z3493,Z5036⟩,⟨⟨Z695,(R (R Z7440 u80 80) u119 119),Z695,Z695⟩,Z2156,Z3761,(R (R Z5258 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5601 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1149,(R u45 Z2339 45),(R Z4514 u96 96)⟩,⟨⟨(R u103 Z330 103),Z6753,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u60 Z1432 60),(R (R Z2998 u114 114) u124 124),Z4883⟩,⟨⟨Z534,(R Z7191 u80 80),Z534,Z534⟩,Z1831,Z3545,Z5083⟩,⟨⟨Z782,(R Z7505 u88 88),Z782,Z782⟩,Z2198,Z3877,(R Z5313 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5421 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z7578,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u60 Z2254 60),Z4086⟩,⟨⟨Z184,(R Z5688 u91 91),Z184,Z184⟩,Z1218,Z2457,Z4746⟩,⟨⟨Z371,(R Z6826 u88 88),Z371,Z371⟩,(R u29 Z1508 29),Z3339,Z4950⟩,⟨⟨Z579,Z7313,Z579,Z579⟩,(R u118 Z1956 118),Z3617,Z5155⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5488,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z988 u87 87) u91 91) u115 115),Z7702,(R (R (R Z988 u87 87) u91 91) u115 115),(R (R (R Z988 u87 87) u91 91) u115 115)⟩,Z2281,(R (R Z4198 u79 79) u87 87)⟩,⟨⟨Z261,(R Z5741 u96 96),Z261,Z261⟩,(R (R Z1354 u89 89) u94 94),(R u120 (R u116 Z2673 116) 120),(R Z4799 u87 87)⟩,⟨⟨Z475,(R Z6951 u104 104),Z475,Z475⟩,Z1734,Z3452,(R Z5000 u91 91)⟩,⟨⟨Z611,(R Z7412 u80 80),Z611,Z611⟩,(R (R Z2055 u39 39) u56 56),Z3710,(R Z5217 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5549 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u116 Z1035 116),(R u109 Z2322 109),(R (R Z4378 u87 87) u96 96)⟩,⟨⟨Z293,(R Z6043 u80 80),Z293,Z293⟩,(R u60 Z1417 60),(R u60 Z2958 60),(R Z4852 u96 96)⟩,⟨⟨Z501,(R (R Z7074 u80 80) u104 104),Z501,Z501⟩,(R u103 Z1796 103),Z3503,Z5049⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R (R Z7465 u80 80) u104 104),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,Z2160,Z3830,(R (R Z5263 u79 79) u96 96)⟩⟩,⟨⟨⟨Z159,Z5610,Z159,Z159⟩,Z1155,(R u109 Z2359 109),(R Z4530 u96 96)⟩,⟨⟨Z355,(R (R Z6781 u80 80) u88 88),Z355,Z355⟩,(R (R (R Z1461 u91 91) u96 96) u124 124),(R u64 (R u60 Z3065 60) 64),Z4892⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z7203 u88 88),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1848,Z3568,Z5100⟩,⟨⟨Z786,(R Z7514 u104 104),Z786,Z786⟩,(R Z2215 u59 59),Z3974,(R Z5334 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5443 u91 91) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,Z7615,Z920,Z920⟩,(R u60 Z2259 60),(R Z4122 u79 79)⟩,⟨⟨Z188,(R Z5710 u96 96),Z188,Z188⟩,Z1309,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z4758⟩,⟨⟨Z380,Z6832,Z380,Z380⟩,(R u64 Z1624 64),Z3357,(R (R Z4968 u87 87) u96 96)⟩,⟨⟨Z584,Z7355,Z584,Z584⟩,(R u103 Z2016 103),Z3641,Z5163⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5510 u87 87) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z994,(R Z7745 u104 104),Z994,Z994⟩,(R Z2291 u124 124),(R Z4234 u79 79)⟩,⟨⟨Z275,Z5759,Z275,Z275⟩,(R Z1359 u94 94),(R u120 (R u118 Z2763 118) 120),(R (R Z4815 u87 87) u96 96)⟩,⟨⟨Z483,(R (R Z6974 u88 88) u104 104),Z483,Z483⟩,Z1753,Z3458,(R Z5006 u96 96)⟩,⟨⟨(R Z616 u80 80),(R (R Z7424 u80 80) u88 88),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u109 Z2115 109),Z3722,(R (R Z5233 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5572 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1096,(R u45 Z2331 45),(R Z4422 u91 91)⟩,⟨⟨Z297,(R Z6323 u80 80),Z297,Z297⟩,Z1421,Z2978,Z4859⟩,⟨⟨Z507,Z7086,Z507,Z507⟩,Z1818,Z3510,(R (R Z5061 u79 79) u91 91)⟩,⟨⟨(R Z745 u31 31),Z7492,(R Z745 u31 31),(R Z745 u31 31)⟩,Z2177,Z3860,(R Z5275 u79 79)⟩⟩,⟨⟨⟨Z164,Z5638,Z164,Z164⟩,Z1167,(R u109 Z2363 109),Z4572⟩,⟨⟨Z359,(R Z6794 u88 88),Z359,Z359⟩,(R (R Z1465 u96 96) u124 124),(R u45 (R u29 Z3115 29) 45),(R Z4910 u96 96)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z7245,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,Z1859,Z3574,Z5122⟩,⟨⟨Z790,(R Z7523 u104 104),Z790,Z790⟩,(R u123 Z2229 123),(R Z3994 u87 87),Z5350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5371 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,(R Z7543 u104 104),Z795,Z795⟩,(R u60 Z2245 60),(R Z4054 u79 79)⟩,⟨⟨Z173,(R (R Z5657 u91 91) u96 96),Z173,Z173⟩,Z1204,(R u45 Z2386 45),Z4702⟩,⟨⟨Z364,Z6808,Z364,Z364⟩,(R u29 Z1501 29),(R u64 (R u60 Z3277 60) 64),(R (R Z4926 u79 79) u96 96)⟩,⟨⟨Z571,(R Z7300 u80 80),Z571,Z571⟩,(R u109 (R u103 Z1899 103) 109),Z3591,(R Z5141 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5458 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z932 u114 114),(R Z7649 u88 88),(R Z932 u114 114),(R Z932 u114 114)⟩,Z2269,(R Z4146 u96 96)⟩,⟨⟨Z193,(R Z5719 u96 96),Z193,Z193⟩,Z1327,(R u113 Z2519 113),(R (R Z4773 u79 79) u96 96)⟩,⟨⟨Z406,(R Z6909 u104 104),Z406,Z406⟩,(R u49 (R u1 Z1675 1) 49),Z3413,(R Z4980 u96 96)⟩,⟨⟨Z594,(R Z7400 u80 80),Z594,Z594⟩,(R (R (R u103 Z2029 103) u111 111) u119 119),Z3651,(R Z5193 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5533 u87 87) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1011 u52 52),(R u45 Z2300 45),(R Z4314 u87 87)⟩,⟨⟨Z284,Z5802,Z284,Z284⟩,(R Z1381 u31 31),(R u118 Z2780 118),Z4831⟩,⟨⟨Z492,(R Z7031 u119 119),Z492,Z492⟩,(R Z1762 u114 114),Z3465,Z5019⟩,⟨⟨Z682,(R Z7434 u80 80),Z682,Z682⟩,Z2150,Z3756,(R (R (R Z5247 u79 79) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5593 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1119 u54 54),(R u45 Z2336 45),(R (R Z4470 u91 91) u96 96)⟩,⟨⟨Z314,(R Z6719 u88 88),Z314,Z314⟩,(R u60 Z1426 60),(R (R Z2994 u114 114) u124 124),Z4869⟩,⟨⟨Z519,(R Z7149 u104 104),Z519,Z519⟩,Z1825,Z3536,(R Z5067 u79 79)⟩,⟨⟨Z779,(R Z7502 u88 88),Z779,Z779⟩,Z2184,Z3874,(R Z5296 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5403,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z7570 u88 88) u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u60 Z2250 60),(R Z4074 u91 91)⟩,⟨⟨Z178,(R Z5670 u91 91),Z178,Z178⟩,Z1212,Z2453,Z4741⟩,⟨⟨Z368,(R Z6819 u88 88),Z368,Z368⟩,(R u29 Z1505 29),Z3333,(R Z4932 u79 79)⟩,⟨⟨Z576,Z7310,Z576,Z576⟩,Z1937,Z3613,Z5150⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5468,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,(R Z7670 u88 88),Z960,Z960⟩,Z2275,Z4182⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R Z5733 u96 96),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,Z1333,(R u49 Z2587 49),(R Z4785 u87 87)⟩,⟨⟨Z459,(R (R Z6938 u80 80) u104 104),Z459,Z459⟩,(R u113 (R u65 Z1705 65) 113),Z3432,(R (R Z4991 u91 91) u96 96)⟩,⟨⟨Z605,(R Z7404 u80 80),Z605,Z605⟩,Z2048,Z3691,(R (R Z5208 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5540 u87 87) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u116 Z1025 116),(R u45 Z2307 45),Z4352⟩,⟨⟨Z288,Z5845,Z288,Z288⟩,Z1413,(R u113 Z2927 113),(R Z4839 u91 91)⟩,⟨⟨Z498,(R (R Z7070 u80 80) u88 88),Z498,Z498⟩,(R Z1787 u39 39),Z3498,Z5037⟩,⟨⟨Z696,(R Z7441 u80 80),Z696,Z696⟩,Z2157,Z3763,(R (R Z5259 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5602 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1151,(R u109 Z2356 109),(R Z4516 u96 96)⟩,⟨⟨(R u103 Z333 103),Z6757,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u60 Z1433 60),(R u127 (R u123 Z3037 123) 127),Z4884⟩,⟨⟨Z536,(R (R Z7194 u80 80) u104 104),Z536,Z536⟩,Z1833,Z3563,(R Z5091 u96 96)⟩,⟨⟨Z783,(R (R Z7508 u88 88) u119 119),Z783,Z783⟩,(R Z2210 u59 59),Z3878,(R Z5316 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5426 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R Z7580 u104 104),Z883,Z883⟩,Z2255,Z4094⟩,⟨⟨Z185,(R Z5693 u91 91),Z185,Z185⟩,(R Z1226 u56 56),(R (R (R Z2483 u80 80) u104 104) u111 111),Z4749⟩,⟨⟨Z372,Z6829,Z372,Z372⟩,(R u29 Z1509 29),Z3351,(R Z4955 u96 96)⟩,⟨⟨Z580,Z7317,Z580,Z580⟩,Z1957,Z3620,Z5158⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R Z7709 u104 104),Z989,Z989⟩,Z2283,(R (R Z4206 u79 79) u91 91)⟩,⟨⟨Z262,(R Z5745 u96 96),Z262,Z262⟩,(R (R Z1355 u89 89) u94 94),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R Z4802 u96 96)⟩,⟨⟨Z478,Z6956,Z478,Z478⟩,Z1736,Z3454,(R Z5002 u96 96)⟩,⟨⟨(R Z612 u80 80),(R Z7413 u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z2056 u56 56),Z3715,(R (R (R Z5224 u79 79) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5554 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1036 u88 88),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z4386 u87 87)⟩,⟨⟨Z294,Z6059,Z294,Z294⟩,Z1418,(R u60 Z2959 60),(R Z4853 u96 96)⟩,⟨⟨Z502,(R Z7079 u80 80),Z502,Z502⟩,Z1800,Z3505,(R Z5057 u79 79)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R Z7471 u80 80),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,Z2162,Z3854,(R (R Z5266 u79 79) u96 96)⟩⟩,⟨⟨⟨Z160,Z5612,Z160,Z160⟩,Z1158,(R u109 Z2360 109),(R Z4534 u96 96)⟩,⟨⟨Z356,(R Z6782 u80 80),Z356,Z356⟩,(R (R (R Z1462 u91 91) u96 96) u124 124),(R u60 Z3068 60),Z4896⟩,⟨⟨(R Z560 u79 79),Z7206,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u116 Z1852 116),Z3569,(R (R Z5104 u87 87) u96 96)⟩,⟨⟨Z787,Z7515,Z787,Z787⟩,(R u123 Z2223 123),Z3978,(R Z5335 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5449 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,(R Z7633 u88 88),Z923,Z923⟩,Z2260,Z4126⟩,⟨⟨Z189,(R Z5711 u96 96),Z189,Z189⟩,Z1310,(R u49 Z2495 49),Z4761⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z6886 u80 80),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u64 Z1625 64),Z3359,(R Z4969 u87 87)⟩,⟨⟨Z585,(R Z7379 u119 119),Z585,Z585⟩,(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),Z3642,Z5173⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5516 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,Z7751,Z995,Z995⟩,(R Z2292 u124 124),(R Z4246 u79 79)⟩,⟨⟨Z276,Z5769,Z276,Z276⟩,Z1362,(R u120 (R u118 Z2764 118) 120),(R Z4816 u87 87)⟩,⟨⟨Z486,Z6985,Z486,Z486⟩,Z1756,Z3460,(R Z5007 u96 96)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z7426 u80 80) u88 88) u104 104),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u109 Z2116 109),Z3724,(R (R Z5236 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5575 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1101,(R u45 Z2332 45),(R Z4426 u96 96)⟩,⟨⟨Z298,Z6359,Z298,Z298⟩,(R u60 Z1422 60),Z2979,Z4861⟩,⟨⟨Z509,(R Z7087 u104 104),Z509,Z509⟩,Z1819,Z3527,(R (R Z5062 u79 79) u96 96)⟩,⟨⟨(R Z747 u31 31),(R Z7493 u104 104),(R Z747 u31 31),(R Z747 u31 31)⟩,Z2178,Z3861,(R Z5278 u79 79)⟩⟩,⟨⟨⟨Z165,Z5645,Z165,Z165⟩,(R Z1169 u31 31),(R u109 Z2364 109),Z4614⟩,⟨⟨Z360,Z6795,Z360,Z360⟩,(R u29 Z1469 29),Z3158,Z4911⟩,⟨⟨Z565,(R Z7294 u80 80),Z565,Z565⟩,(R u116 Z1860 116),Z3575,(R (R Z5127 u91 91) u96 96)⟩,⟨⟨Z791,(R Z7531 u104 104),Z791,Z791⟩,(R u123 Z2235 123),(R Z4006 u96 96),(R Z5353 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5377,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,Z7549,Z796,Z796⟩,Z2246,Z4062⟩,⟨⟨Z174,(R (R Z5658 u91 91) u96 96),Z174,Z174⟩,Z1206,(R u45 Z2395 45),Z4733⟩,⟨⟨Z365,Z6809,Z365,Z365⟩,(R u29 Z1502 29),(R u64 Z3280 64),(R Z4927 u79 79)⟩,⟨⟨Z572,(R (R Z7303 u80 80) u119 119),Z572,Z572⟩,(R u109 (R u103 Z1911 103) 109),Z3593,(R Z5142 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5459 u96 96),Z35,Z35⟩,⟨(R Z933 u114 114),(R (R Z7660 u88 88) u104 104),(R Z933 u114 114),(R Z933 u114 114)⟩,Z2270,Z4154⟩,⟨⟨(R u65 Z221 65),(R Z5720 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1328,(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z4774 u79 79)⟩,⟨⟨(R u1 Z408 1),(R Z6933 u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u113 (R u65 Z1695 65) 113),Z3417,Z4981⟩,⟨⟨Z599,(R Z7401 u80 80),Z599,Z599⟩,Z2041,Z3672,(R (R Z5194 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5535 u87 87) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1014 u52 52),(R u45 Z2302 45),(R Z4326 u96 96)⟩,⟨⟨Z285,Z5805,Z285,Z285⟩,(R (R Z1382 u31 31) u59 59),(R u118 (R Z2785 u114 114) 118),Z4833⟩,⟨⟨Z495,(R Z7053 u80 80),Z495,Z495⟩,(R Z1763 u114 114),Z3467,Z5024⟩,⟨⟨Z692,(R (R Z7436 u80 80) u104 104),Z692,Z692⟩,Z2151,Z3758,(R (R Z5249 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5598 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1120 u54 54),(R u45 Z2337 45),(R Z4494 u91 91)⟩,⟨⟨(R Z323 u39 39),(R Z6723 u104 104),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u60 Z1429 60),(R (R Z2996 u114 114) u124 124),Z4871⟩,⟨⟨Z522,(R Z7188 u80 80),Z522,Z522⟩,Z1827,Z3539,(R Z5068 u79 79)⟩,⟨⟨Z780,(R Z7503 u88 88),Z780,Z780⟩,Z2185,Z3875,(R Z5298 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5410,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z7571 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u60 Z2252 60),(R Z4078 u96 96)⟩,⟨⟨Z180,(R Z5675 u91 91),Z180,Z180⟩,Z1213,(R u64 Z2454 64),Z4744⟩,⟨⟨Z369,(R Z6820 u88 88),Z369,Z369⟩,(R u29 Z1506 29),Z3335,(R Z4935 u79 79)⟩,⟨⟨Z577,Z7311,Z577,Z577⟩,(R Z1948 u54 54),Z3614,Z5151⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5476,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z984 u87 87) u91 91) u115 115),Z7690,(R (R (R Z984 u87 87) u91 91) u115 115),(R (R (R Z984 u87 87) u91 91) u115 115)⟩,Z2277,(R Z4190 u79 79)⟩,⟨⟨Z247,(R Z5736 u96 96),Z247,Z247⟩,Z1348,(R u49 Z2588 49),(R Z4788 u96 96)⟩,⟨⟨Z471,(R Z6943 u80 80),Z471,Z471⟩,Z1712,Z3434,(R Z4992 u91 91)⟩,⟨⟨Z606,(R Z7408 u80 80),Z606,Z606⟩,(R (R Z2051 u39 39) u56 56),Z3696,(R (R Z5211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5542 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u116 Z1030 116),(R u109 Z2314 109),Z4362⟩,⟨⟨Z290,Z5855,Z290,Z290⟩,Z1414,(R u123 (R u113 Z2933 113) 123),(R Z4844 u91 91)⟩,⟨⟨Z499,(R Z7071 u80 80),Z499,Z499⟩,(R Z1788 u39 39),Z3500,Z5042⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R (R Z7445 u80 80) u104 104),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,Z2158,Z3823,(R (R Z5261 u79 79) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5603 u96 96),Z141,Z141⟩,Z1152,(R u109 Z2357 109),(R Z4518 u96 96)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z6764 u80 80),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1434,(R (R u123 (R (R Z3049 u91 91) u115 115) 123) u124 124),Z4887⟩,⟨⟨Z542,(R Z7195 u80 80),Z542,Z542⟩,Z1836,Z3564,Z5095⟩,⟨⟨Z784,(R Z7509 u88 88),Z784,Z784⟩,(R Z2212 u59 59),Z3879,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5432 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,(R Z7609 u104 104),Z894,Z894⟩,(R u60 Z2256 60),Z4102⟩,⟨⟨Z186,(R Z5696 u91 91),Z186,Z186⟩,(R u29 Z1255 29),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4751 u79 79)⟩,⟨⟨Z373,Z6830,Z373,Z373⟩,(R u29 Z1510 29),Z3352,Z4961⟩,⟨⟨Z582,(R Z7332 u88 88),Z582,Z582⟩,Z1968,Z3633,Z5159⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5494,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z7715,Z990,Z990⟩,Z2286,(R (R Z4210 u79 79) u96 96)⟩,⟨⟨Z263,Z5754,Z263,Z263⟩,(R (R Z1356 u89 89) u94 94),(R u118 (R u113 Z2713 113) 118),Z4803⟩,⟨⟨Z480,Z6968,Z480,Z480⟩,Z1749,Z3455,(R Z5003 u96 96)⟩,⟨⟨(R Z613 u80 80),(R (R Z7419 u80 80) u119 119),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u45 Z2084 45),Z3716,(R (R Z5225 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5557 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1044 29),Z2329,(R Z4402 u87 87)⟩,⟨⟨Z295,(R (R Z6303 u80 80) u88 88),Z295,Z295⟩,Z1419,(R u60 Z2962 60),(R Z4854 u96 96)⟩,⟨⟨Z504,Z7082,Z504,Z504⟩,(R u103 Z1809 103),Z3506,(R (R Z5059 u79 79) u87 87)⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z7489 u88 88),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,Z2171,Z3858,(R Z5268 u79 79)⟩⟩,⟨⟨⟨Z162,Z5620,Z162,Z162⟩,Z1160,(R u109 Z2361 109),(R Z4536 u96 96)⟩,⟨⟨Z357,(R (R Z6785 u80 80) u104 104),Z357,Z357⟩,(R (R Z1463 u91 91) u124 124),(R u64 (R u60 Z3071 60) 64),(R Z4904 u79 79)⟩,⟨⟨(R (R Z561 u79 79) u91 91),(R Z7207 u104 104),(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R u116 Z1854 116),Z3570,(R Z5110 u87 87)⟩,⟨⟨Z788,Z7519,Z788,Z788⟩,Z2224,(R Z3982 u79 79),Z5345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5452 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R (R Z7635 u88 88) u104 104),Z926,Z926⟩,(R u60 Z2261 60),Z4130⟩,⟨⟨Z190,(R Z5712 u96 96),Z190,Z190⟩,Z1316,(R u49 Z2501 49),Z4763⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z6889 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R u64 Z1626 64),Z3385,(R Z4974 u87 87)⟩,⟨⟨Z588,Z7380,Z588,Z588⟩,(R (R (R u103 Z2025 103) u104 104) u111 111),Z3644,Z5178⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5521 u87 87) u91 91) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,(R (R Z7799 u104 104) u119 119),Z997,Z997⟩,(R Z2293 u124 124),(R Z4270 u96 96)⟩,⟨⟨Z277,Z5774,Z277,Z277⟩,Z1363,(R u120 (R u118 Z2774 118) 120),(R Z4821 u87 87)⟩,⟨⟨Z488,Z6989,Z488,Z488⟩,(R Z1759 u114 114),Z3462,(R Z5010 u96 96)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7427 u80 80) u88 88),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u109 Z2122 109),Z3725,(R Z5240 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5579 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1107,(R u45 Z2333 45),Z4442⟩,⟨⟨Z299,(R Z6483 u88 88),Z299,Z299⟩,(R u60 Z1423 60),Z2982,Z4862⟩,⟨⟨Z510,Z7088,Z510,Z510⟩,Z1820,Z3528,(R Z5063 u79 79)⟩,⟨⟨(R Z748 u31 31),Z7494,(R Z748 u31 31),(R Z748 u31 31)⟩,Z2179,Z3866,(R Z5280 u79 79)⟩⟩,⟨⟨⟨Z166,(R (R Z5653 u91 91) u96 96),Z166,Z166⟩,(R Z1173 u31 31),(R u109 Z2365 109),Z4654⟩,⟨⟨Z361,(R Z6798 u104 104),Z361,Z361⟩,(R u29 Z1470 29),(R Z3183 u54 54),Z4912⟩,⟨⟨Z567,(R (R Z7295 u80 80) u88 88),Z567,Z567⟩,(R u116 Z1864 116),Z3578,(R Z5133 u91 91)⟩,⟨⟨Z792,Z7532,Z792,Z792⟩,(R Z2237 u111 111),Z4014,(R Z5358 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5385,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z797,(R Z7567 u88 88),Z797,Z797⟩,(R u60 Z2248 60),(R Z4066 u87 87)⟩,⟨⟨Z175,(R (R Z5661 u91 91) u96 96),Z175,Z175⟩,Z1207,Z2435,(R Z4734 u79 79)⟩,⟨⟨Z366,(R Z6810 u104 104),Z366,Z366⟩,(R u29 Z1503 29),(R u64 (R u60 Z3283 60) 64),(R Z4928 u79 79)⟩,⟨⟨Z573,Z7307,Z573,Z573⟩,(R u109 (R u103 Z1912 103) 109),Z3594,(R Z5143 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5462 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R (R Z7664 u88 88) u104 104),Z941,Z941⟩,Z2272,Z4162⟩,⟨⟨(R u65 Z227 65),(R Z5723 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1329,(R u49 Z2530 49),(R Z4779 u79 79)⟩,⟨⟨(R u65 Z434 65),(R (R Z6934 u80 80) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u113 (R u65 Z1701 65) 113),Z3422,Z4986⟩,⟨⟨Z600,(R Z7402 u80 80),Z600,Z600⟩,Z2043,Z3675,(R (R Z5197 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5536 u87 87) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u45 Z2304 45),Z4334⟩,⟨⟨Z286,Z5809,Z286,Z286⟩,(R (R Z1383 u31 31) u59 59),(R (R Z2810 u39 39) u56 56),Z4836⟩,⟨⟨Z496,(R Z7068 u80 80),Z496,Z496⟩,Z1765,Z3471,Z5027⟩,⟨⟨Z694,(R Z7437 u80 80),Z694,Z694⟩,Z2152,Z3759,(R (R Z5253 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5599 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1142 u85 85) u88 88) u94 94),(R u45 Z2338 45),(R Z4506 u91 91)⟩,⟨⟨(R Z325 u39 39),(R Z6733 u80 80),(R Z325 u39 39),(R Z325 u39 39)⟩,(R u60 Z1431 60),(R Z2997 u114 114),Z4874⟩,⟨⟨Z531,(R (R Z7190 u80 80) u88 88),Z531,Z531⟩,Z1829,Z3540,(R Z5077 u96 96)⟩,⟨⟨Z781,(R (R Z7504 u88 88) u104 104),Z781,Z781⟩,Z2189,Z3876,(R Z5305 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5420 u87 87) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z7575 u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2253,Z4081⟩,⟨⟨Z181,(R Z5678 u91 91),Z181,Z181⟩,Z1215,(R u64 Z2455 64),Z4745⟩,⟨⟨Z370,(R (R Z6821 u88 88) u104 104),Z370,Z370⟩,(R u29 Z1507 29),Z3337,Z4947⟩,⟨⟨Z578,(R Z7312 u104 104),Z578,Z578⟩,(R Z1949 u54 54),Z3615,Z5152⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5479,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z986 u91 91) u115 115),Z7694,(R (R Z986 u91 91) u115 115),(R (R Z986 u91 91) u115 115)⟩,Z2279,(R Z4194 u79 79)⟩,⟨⟨Z256,(R Z5738 u96 96),Z256,Z256⟩,Z1349,(R u49 Z2591 49),Z4794⟩,⟨⟨Z472,(R Z6947 u88 88),Z472,Z472⟩,Z1723,Z3451,(R Z4997 u91 91)⟩,⟨⟨Z607,(R (R Z7411 u80 80) u88 88),Z607,Z607⟩,(R (R Z2054 u39 39) u56 56),Z3708,(R Z5212 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5546 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u116 Z1031 116),(R u109 Z2315 109),(R (R Z4374 u87 87) u91 91)⟩,⟨⟨Z291,(R Z6041 u80 80),Z291,Z291⟩,Z1416,Z2946,(R Z4849 u96 96)⟩,⟨⟨Z500,(R Z7072 u80 80),Z500,Z500⟩,Z1789,Z3501,Z5045⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z7453 u80 80) u104 104),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z2159,Z3825,(R (R Z5262 u79 79) u96 96)⟩⟩,⟨⟨⟨Z158,(R Z5606 u96 96),Z158,Z158⟩,Z1154,(R u109 Z2358 109),(R Z4526 u96 96)⟩,⟨⟨Z353,(R Z6780 u80 80),Z353,Z353⟩,Z1453,(R u64 (R u60 Z3064 60) 64),Z4889⟩,⟨⟨Z547,(R Z7199 u80 80),Z547,Z547⟩,(R u116 Z1847 116),Z3566,Z5097⟩,⟨⟨Z785,Z7513,Z785,Z785⟩,(R Z2214 u59 59),Z3881,(R (R Z5329 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5438,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z7614 u119 119),Z907,Z907⟩,(R u60 Z2258 60),Z4114⟩,⟨⟨Z187,(R Z5700 u91 91),Z187,Z187⟩,Z1307,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),(R Z4757 u96 96)⟩,⟨⟨Z377,(R Z6831 u104 104),Z377,Z377⟩,Z1623,Z3353,Z4964⟩,⟨⟨Z583,Z7346,Z583,Z583⟩,(R Z1972 u104 104),Z3637,Z5160⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5501,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R Z7727 u119 119),Z992,Z992⟩,(R Z2289 u124 124),(R Z4218 u79 79)⟩,⟨⟨Z267,Z5756,Z267,Z267⟩,(R (R Z1358 u89 89) u94 94),(R u120 (R u118 Z2762 118) 120),Z4808⟩,⟨⟨Z481,(R Z6971 u88 88),Z481,Z481⟩,Z1751,Z3456,(R Z5005 u96 96)⟩,⟨⟨(R Z614 u80 80),(R (R Z7423 u80 80) u88 88),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u109 Z2110 109),Z3719,(R (R Z5230 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5567 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1095,(R u45 Z2330 45),(R Z4414 u87 87)⟩,⟨⟨Z296,(R Z6307 u80 80),Z296,Z296⟩,(R u60 Z1420 60),Z2965,(R Z4857 u96 96)⟩,⟨⟨Z506,(R Z7083 u88 88),Z506,Z506⟩,(R Z1815 u115 115),Z3508,(R Z5060 u79 79)⟩,⟨⟨Z729,Z7490,Z729,Z729⟩,Z2176,Z3859,(R Z5272 u79 79)⟩⟩,⟨⟨⟨Z163,Z5633,Z163,Z163⟩,Z1161,(R u109 Z2362 109),(R Z4546 u96 96)⟩,⟨⟨Z358,(R Z6790 u80 80),Z358,Z358⟩,(R (R (R Z1464 u91 91) u96 96) u124 124),(R u60 (R (R Z3076 u52 52) u59 59) 60),Z4908⟩,⟨⟨(R Z562 u91 91),Z7241,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u116 Z1858 116),Z3572,(R Z5116 u96 96)⟩,⟨⟨Z789,Z7522,Z789,Z789⟩,(R u123 Z2225 123),Z3990,Z5347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5454 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,(R Z7636 u88 88),Z930,Z930⟩,(R u60 Z2262 60),(R Z4134 u87 87)⟩,⟨⟨Z191,(R Z5715 u96 96),Z191,Z191⟩,Z1321,(R u113 Z2515 113),(R Z4769 u79 79)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z6893 u104 104),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R Z1627 u31 31),Z3393,(R Z4977 u87 87)⟩,⟨⟨Z589,(R Z7398 u80 80),Z589,Z589⟩,(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),Z3645,Z5181⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5525 u87 87) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,(R Z7800 u104 104),Z1001,Z1001⟩,(R Z2294 u124 124),Z4294⟩,⟨⟨Z281,Z5781,Z281,Z281⟩,Z1368,(R u120 (R u118 Z2775 118) 120),(R Z4827 u96 96)⟩,⟨⟨Z489,(R Z6993 u104 104),Z489,Z489⟩,Z1760,Z3463,Z5014⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z7430 u80 80) u88 88) u119 119),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2133,Z3729,(R Z5242 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5587 u91 91) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1116,(R u45 Z2334 45),Z4450⟩,⟨⟨Z300,Z6521,Z300,Z300⟩,Z1424,Z2991,Z4863⟩,⟨⟨Z512,(R (R Z7110 u88 88) u104 104),Z512,Z512⟩,Z1822,Z3530,(R Z5064 u79 79)⟩,⟨⟨(R Z750 u31 31),(R Z7497 u119 119),(R Z750 u31 31),(R Z750 u31 31)⟩,Z2180,Z3868,(R Z5283 u79 79)⟩⟩,⟨⟨⟨Z167,(R (R Z5654 u91 91) u96 96),Z167,Z167⟩,Z1202,Z2381,Z4666⟩,⟨⟨Z362,Z6803,Z362,Z362⟩,(R u29 Z1477 29),(R (R (R Z3207 u94 94) u125 125) u128 128),Z4916⟩,⟨⟨Z568,(R Z7296 u80 80),Z568,Z568⟩,(R Z1866 u104 104),Z3581,(R Z5138 u96 96)⟩,⟨⟨Z793,(R Z7539 u104 104),Z793,Z793⟩,Z2242,Z4030,(R Z5367 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17481 ok17481)
