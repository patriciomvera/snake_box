import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s21070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135007172595253302) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169894) (lf 9297978763947629002798) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122060220809366) (lf 9002893888271801679880) (lf 122060220809366) (lf 122060220809366)) (lf 2072827)) (node (node (lf 1188989884648439812) (lf 819750793317302288) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1107989974220161190) (lf 1135024762163822678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843877) (lf 1071934784022446094) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 10182836931262867980292) (lf 1116988373152940060) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 46734143692805) (lf 85221681332238) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040943819) (lf 1044925280483328036) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 12282355879) (lf 116554675683358) (lf 12282355879) (lf 12282355879)) (node (lf 130305886822541) (lf 16845045816) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664576213) (lf 127550328864824) (lf 139104664576213) (lf 139104664576213)) (lf 6442999836))) (node (node (node (lf 1597579) (lf 1135023667417153620) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715618958) (lf 9150548926545760272430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 761931) (lf 6493920523659648335884) (lf 761931) (lf 761931)) (lf 1148555360443547838)) (node (node (lf 15944059559941) (lf 100062001020944) (lf 15944059559941) (lf 15944059559941)) (node (lf 1548443) (lf 747682759421771784) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 1071938082557181972) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 14429905047) (lf 112156629106716) (lf 14429905047) (lf 14429905047)) (node (lf 1646665) (lf 1130534358286712852) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 8707655927592038826022) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3252619)) (node (node (lf 127555161342116) (lf 7895990184446622285868) (lf 127555161342116) (lf 127555161342116)) (node (lf 130856783528078) (lf 1130533261996294212) (lf 130856783528078) (lf 130856783528078)) (node (lf 69827109511223) (lf 1044949469739221062) (lf 69827109511223) (lf 69827109511223)) (lf 136352529055774))) (node (node (node (lf 10000343173) (lf 1144052856904466556) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 1144013269855109172) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 1071933684510556172) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 17043571204107) (lf 117654187327504) (lf 17043571204107) (lf 17043571204107)) (node (lf 8389107757) (lf 1071941932593037320) (lf 8389107757) (lf 8389107757)) (node (lf 15906676901) (lf 882787995034877974) (lf 15906676901) (lf 15906676901)) (lf 3309881)) (node (node (lf 10478164998020038606860) (lf 1144052852273938460) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259970569) (lf 882795697320525860) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976937) (lf 9076861025044543668262) (lf 7449976937) (lf 7449976937)) (lf 94568939094032)) (node (node (lf 15772016811) (lf 7822338316140471222316) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 138005219033176) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421687) (lf 1071984262045827160) (lf 140204310421687) (lf 140204310421687)) (lf 94564442988588))) (node (node (node (lf 4764852231) (lf 112155286552592) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675319574676) (lf 9150539935839179931724) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832804045) (lf 6494001589552452780046) (lf 14832804045) (lf 14832804045)) (lf 3293453)) (node (node (lf 10035244958226898321416) (lf 6442696732) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1564847) (lf 1062934733606715404) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8707610890496253411364) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 10773132750418740527108) (lf 1144009971319816222) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663115) (lf 1130537658029604902) (lf 1663115) (lf 1663115)) (node (lf 663601) (lf 8781587024572645507120) (lf 663601) (lf 663601)) (lf 138549404860432)) (node (node (lf 130303739076749) (lf 9298276000423524368428) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364932) (lf 630578720528236552) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131065) (lf 1116999921649516590)))) (node (node (node (node (lf 548871) (lf 954873085252239432) (lf 548871) (lf 548871)) (node (lf 97318524510351) (lf 9371846805035894243374) (lf 97318524510351) (lf 97318524510351)) (node (lf 1108007568553951382) (lf 1044909887320539144) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701)) (node (node (lf 13490004103) (lf 95663954444304) (lf 13490004103) (lf 13490004103)) (node (lf 66524279136309) (lf 1135043453861691488) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 747678906701889556) (lf 1876163) (lf 1876163)) (lf 3473695)) (node (node (lf 12147925125) (lf 963869282075574300) (lf 12147925125) (lf 12147925125)) (node (lf 97926681079912863791333380) (lf 1130534357884059662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501005) (lf 8560226089090658467876) (lf 8389501005) (lf 8389501005)) (lf 3342691)) (node (node (lf 8486322024707295297670) (lf 117654187327518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 138004547862584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104933028021) (lf 936856480001867844) (lf 139104933028021) (lf 139104933028021)) (lf 138549404860444))) (node (node (node (lf 1089541) (lf 1144031966183538774) (lf 1089541) (lf 1089541)) (node (lf 3288719377) (lf 1135002771931267118) (lf 3288719377) (lf 3288719377)) (node (lf 1007711) (lf 738667308461096972) (lf 1007711) (lf 1007711)) (lf 1040509)) (node (node (lf 42334217805837) (lf 954873077803057168) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564827) (lf 137997836550152) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 9076861015148939018260) (lf 7047258149) (lf 7047258149)) (lf 3457325)) (node (node (lf 1237129) (lf 116554675683356) (lf 1237129) (lf 1237129)) (node (lf 40136939708425) (lf 1130500273559961622) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 7674728331454972461094) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 127555161325704) (lf 9371729710346070769708) (lf 127555161325704) (lf 127555161325704)) (node (lf 53331750395921) (lf 127553751547974) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975162423) (lf 129749620555846) (lf 69826975162423) (lf 69826975162423)) (lf 139651063988254))) (node (node (node (lf 11074117765) (lf 100059182235664) (lf 11074117765) (lf 11074117765)) (node (lf 31339638579221) (lf 1135007169977778230) (lf 31339638579221) (lf 31339638579221)) (node (lf 1663131) (lf 1044912086343942156) (lf 1663131) (lf 1663131)) (lf 3326211)) (node (node (lf 9961448981879698046982) (lf 136347495694352) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2072765) (lf 1130538755527983112) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 82469278236694) (lf 1892455) (lf 1892455)) (lf 3440955)) (node (node (lf 10551960982613777399830) (lf 954857684640038942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333745161) (lf 91269867438118) (lf 57730333745161) (lf 57730333745161)) (node (lf 909417) (lf 1062946276330897456) (lf 909417) (lf 909417)) (lf 100066497314832)) (node (node (lf 26941055082509) (lf 9298077842039919706156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1130537662458789992) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 9076870070726705397868) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1135014320024813612))) (node (node (node (lf 9597689991) (lf 138546786844688) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 9371909871923351961676) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 78070023651342) (lf 1826911) (lf 1826911)) (lf 3408145)) (node (node (lf 1543675923) (lf 783720896249823260) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 1130537656284774412) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 792723700276658212) (lf 16577781927) (lf 16577781927)) (lf 3391821)) (node (node (lf 12148121765) (lf 1116991671687872542) (lf 12148121765) (lf 12148121765)) (node (lf 59928820162573) (lf 882802294390292528) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 1071953475720118320) (lf 16443662547) (lf 16443662547)) (lf 10938990620)) (node (node (lf 8707709976289488486540) (lf 7822230230848925761582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002017000365523092) (lf 675614715594063880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121032793) (lf 1144021519413788718)))) (node (node (node (node (lf 1335429) (lf 1144024269602144328) (lf 1335429) (lf 1335429)) (node (lf 131403519221903) (lf 9150503890549486485550) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332287348809) (lf 1044909887320686600) (lf 53332287348809) (lf 53332287348809)) (lf 1139548161054703836)) (node (node (lf 1006739467) (lf 900818886352863248) (lf 1006739467) (lf 1006739467)) (node (lf 171531867463732) (lf 85222084272148) (lf 171531867463732) (lf 171531867463732)) (node (lf 1892547) (lf 792714904183635988) (lf 1892547) (lf 1892547)) (lf 3260709)) (node (node (lf 1237015) (lf 100062001020956) (lf 1237015) (lf 1237015)) (node (lf 8412670172896167502018) (lf 1130494775867523092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127639725) (lf 9076734923155465437220) (lf 139104127639725) (lf 139104127639725)) (lf 3309929)) (node (node (lf 11879637129) (lf 136347495694366) (lf 11879637129) (lf 11879637129)) (node (lf 16040730767) (lf 107762541969476) (lf 16040730767) (lf 16040730767)) (node (lf 139104664461493) (lf 936856480538820676) (lf 139104664461493) (lf 139104664461493)) (lf 94568939094046))) (node (node (node (lf 4630585349) (lf 138546787385411) (lf 4630585349) (lf 4630585349)) (node (lf 11879702701) (lf 9372080992216517935150) (lf 11879702701) (lf 11879702701)) (node (lf 1810643) (lf 8707610877302113878028) (lf 1810643) (lf 1810643)) (lf 1040481)) (node (node (lf 112711552835717) (lf 963882476215304208) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056371) (lf 137997836664840) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 8707601875600417259542) (lf 7852564517) (lf 7852564517)) (lf 3457327)) (node (node (lf 237595) (lf 1117010363385823260) (lf 237595) (lf 237595)) (node (lf 57730333745223) (lf 137998776188950) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584176538450182190) (lf 1044926379994955814) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3359103)) (node (node (lf 7181017131) (lf 810742497369554988) (lf 7181017131) (lf 7181017131)) (node (lf 5436416017) (lf 138004682096710) (lf 5436416017) (lf 5436416017)) (node (lf 136905775538359) (lf 1108013059601662022) (lf 136905775538359) (lf 136905775538359)) (lf 819749701120606252))) (node (node (node (lf 13221798021) (lf 6442680336) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864341) (lf 9372080996614564446262) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321741) (lf 6493920524759159963662) (lf 6510321741) (lf 6510321741)) (lf 3514795)) (node (node (lf 26939175854093) (lf 1144050653250650128) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564735) (lf 738675560435449868) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 1107967979624644630) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 319523) (lf 1135001672419213342) (lf 319523) (lf 319523)) (node (lf 114362699776136) (lf 137999849930790) (lf 114362699776136) (lf 114362699776136)) (node (lf 909361) (lf 936845484885590064) (lf 909361) (lf 909361)) (lf 112163272884240)) (node (node (lf 90671650296583557193433100) (lf 9298113870836938735660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 64327135043605) (lf 1099008061853302892) (lf 64327135043605) (lf 64327135043605)) (lf 9372058511608756486326) (lf 900827139535339566))) (node (node (node (lf 11208351879) (lf 819749693805658128) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 9298276018015710412876) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 936826793187917838) (lf 8523604055) (lf 8523604055)) (lf 3195157)) (node (node (lf 14161207443) (lf 963864884028997660) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1130484879860072462) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 936838887815708708) (lf 136904835915977) (lf 136904835915977)) (lf 3359063)) (node (node (lf 99517413499013) (lf 963880277192015902) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939109294114897932) (lf 96767425839152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007157) (lf 936856480001851448) (lf 2007157) (lf 2007157)) (lf 107214061027356)) (node (node (lf 26941189316623) (lf 9297969756748374245422) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254343) (lf 747672309632122888) (lf 65426915254343) (lf 65426915254343)) (lf 136905775554793) (lf 1135014320561684532)))) (node (node (node (node (lf 1335431) (lf 1135019269370642508) (lf 1335431) (lf 1335431)) (node (lf 7010555477762724118670) (lf 9150539919346505515054) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526963769417) (lf 1107960283043397640) (lf 66526963769417) (lf 66526963769417)) (lf 2089087)) (node (node (lf 13624270987) (lf 1135006070465789968) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558540946620442) (lf 698139315229851656) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925283) (lf 882786896731209748) (lf 1925283) (lf 1925283)) (lf 3211559)) (node (node (lf 10256777044238822162438) (lf 1135017065582231580) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027664485213765386246) (lf 1130517865612050452) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130307497500845) (lf 1107975676206186532) (lf 130307497500845) (lf 130307497500845)) (lf 3457393)) (node (node (lf 15637815461) (lf 1144050653250650142) (lf 15637815461) (lf 15637815461)) (node (lf 122059750981774) (lf 138001863344196) (lf 122059750981774) (lf 122059750981774)) (node (lf 9150688575524852891828) (lf 1071964470836396100) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 109962102112286))) (node (node (node (lf 2483200005) (lf 1135043456478969976) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 9150503893848021368884) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 9002803818478277361676) (lf 1827027) (lf 1827027)) (lf 991329)) (node (node (lf 112161729912970) (lf 116554675683344) (lf 112161729912970) (lf 112161729912970)) (node (lf 4094074925) (lf 1044920334828765192) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 7674638250666331865110) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 1269899) (lf 138546787385372) (lf 1269899) (lf 1269899)) (node (lf 57729796874309) (lf 1130534358420930582) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 1107976775717666854) (lf 17114718439) (lf 17114718439)) (lf 3539327)) (node (node (lf 11745468587) (lf 819749696624312364) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 127553751547992) (lf 5839167571) (lf 5839167571)) (node (lf 136905775440087) (lf 1098992666073038928) (lf 136905775440087) (lf 136905775440087)) (lf 954857689941966892))) (node (node (node (lf 2617319431) (lf 94560953024528) (lf 2617319431) (lf 2617319431)) (node (lf 103915996881045) (lf 1144024264971386952) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369941) (lf 6493992582353198022670) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 44533509398543) (lf 98959536406556) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228243487) (lf 85221546852364) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 9076861016248450646038) (lf 7986798663) (lf 7986798663)) (lf 3260741)) (node (node (lf 1466531) (lf 963865983540641822) (lf 1466531) (lf 1466531)) (node (lf 7181279307) (lf 1062940781927301158) (lf 7181279307) (lf 7181279307)) (node (lf 892977) (lf 1098975073886847024) (lf 892977) (lf 892977)) (lf 10939531280)) (node (node (lf 90673421238059478307602444) (lf 9371909854331165917228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117112149942421) (lf 1108015258960576620) (lf 117112149942421) (lf 117112149942421)) (lf 66528440295513) (lf 95668451147822))) (node (node (node (lf 40133315338247) (lf 94564442800144) (lf 40133315338247) (lf 40133315338247)) (node (lf 100617327796375) (lf 1135023662652194900) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587351) (lf 1071934784022298638) (lf 17114587351) (lf 17114587351)) (lf 3391773)) (node (node (lf 29139004465171) (lf 819750793317302300) (lf 29139004465171) (lf 29139004465171)) (node (lf 1663171) (lf 792718756098211854) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 7674728330355460833316) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359067)) (node (node (lf 30239724199943) (lf 112156629106718) (lf 30239724199943) (lf 30239724199943)) (node (lf 130306960662733) (lf 107762541953080) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727329169461) (lf 127550328717368) (lf 68727329169461) (lf 68727329169461)) (lf 112163272884252)) (node (node (lf 61026049810471) (lf 7822239238048180518958) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 882780298453483528) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712106216) (lf 963877534855512118))))) (node (node (node (node (node (lf 155653) (lf 1135014320695902262) (lf 155653) (lf 155653)) (node (lf 91277957880799342247591950) (lf 9371765740242601426990) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1108007568553951382) (lf 9076680864566774104072) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089211)) (node (node (lf 1188989885118226438) (lf 918829986595848208) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1107989974220161174) (lf 1144031961552781398) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106994141370981130044981282) (lf 9076861011850404134926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 10182981046450943836164) (lf 1135002771930857500) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042086981) (lf 1130531059349127182) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444023324234301610) (lf 1071946878650204196) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3514795)) (node (node (lf 15503581351) (lf 1117009263874179102) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132676) (lf 127553751547960) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664576181) (lf 129749620555832) (lf 139104664576181) (lf 139104664576181)) (lf 13087014940))) (node (node (node (lf 1335443) (lf 1144030866671910996) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 9298122879135705120814) (lf 1450033) (lf 1450033)) (node (lf 1007709) (lf 8707529812508821061644) (lf 1007709) (lf 1007709)) (lf 1148555359906676926)) (node (node (lf 24740957921293) (lf 1135007169977434128) (lf 24740957921293) (lf 24740957921293)) (node (lf 2056381) (lf 1130494775062216712) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 1107966880113016852) (lf 7315726437) (lf 7315726437)) (lf 3326251)) (node (node (lf 963870385950048390) (lf 1117004865827602460) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120453701) (lf 1130538756333289492) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135037413930401964) (lf 91264163184678) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3449251)) (node (node (lf 1044931881714614408) (lf 783720899605282860) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1712209) (lf 1130538759554515012) (lf 1712209) (lf 1712209)) (node (lf 66528440148023) (lf 1071971067906097222) (lf 66528440148023) (lf 66528440148023)) (lf 138549404860446))) (node (node (node (lf 11074084997) (lf 2013495312) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 9372062981116543303732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 7674728317161321299980) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 17043571204103) (lf 1117010363385823248) (lf 17043571204103) (lf 17043571204103)) (node (lf 8389107741) (lf 1130534357481406472) (lf 8389107741) (lf 8389107741)) (node (lf 16443547845) (lf 7674728322658879438870) (lf 16443547845) (lf 16443547845)) (lf 3326265)) (node (node (lf 85837127663780156267462668) (lf 783720896249823262) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333810761) (lf 1130517866685792292) (lf 57730333810761) (lf 57730333810761)) (node (lf 909421) (lf 96761721323568) (lf 909421) (lf 909421)) (lf 107213926793232)) (node (node (lf 8633859947400709554314) (lf 7896125292435443646508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 1062977065811017832) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323383) (lf 1099008059235991640) (lf 140204310323383) (lf 140204310323383)) (lf 107213927219244))) (node (node (node (lf 2617434119) (lf 116553869934608) (lf 2617434119) (lf 2617434119)) (node (lf 1098977826827436180) (lf 9371900864724097204300) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353237) (lf 747675608167006222) (lf 16980353237) (lf 16980353237)) (lf 3162383)) (node (node (lf 10035389090457605750796) (lf 136347495153692) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 2089151) (lf 1130533258238197772) (lf 2089151) (lf 2089151)) (node (lf 15638257831) (lf 792723698129174564) (lf 15638257831) (lf 15638257831)) (lf 3260743)) (node (node (lf 10773348927599370608674) (lf 954862082686615582) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1679437) (lf 1130538757541249062) (lf 1679437) (lf 1679437)) (node (lf 13577299093589848621104) (lf 9076734929752535203888) (lf 13577299093589848621104) (lf 13577299093589848621104)) (lf 138551552344080)) (node (node (lf 6936768500368374268044) (lf 9372062976718496792620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990909030104334484) (lf 7231790284410349322248) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528306077785) (lf 1135002774548742190)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880284506996808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 7822338317239982850094) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287348821) (lf 1062924286098456584) (lf 53332287348821) (lf 53332287348821)) (lf 8389566573)) (node (node (lf 1122437) (lf 1116988373152940048) (lf 1122437) (lf 1122437)) (node (lf 171527639580724) (lf 1144050653250650208) (lf 171527639580724) (lf 171527639580724)) (node (lf 1876131) (lf 747678907909849108) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 14295408773) (lf 98962489376796) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115941660810297348) (lf 698140415546802196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389500973) (lf 8707800041680603316260) (lf 8389500973) (lf 8389500973)) (lf 3178857)) (node (node (lf 11879637157) (lf 1117010363385823262) (lf 11879637157) (lf 11879637157)) (node (lf 14027415695) (lf 138004682096696) (lf 14027415695) (lf 14027415695)) (node (lf 136905641205973) (lf 107758045675588) (lf 136905641205973) (lf 136905641205973)) (lf 138551552344092))) (node (node (node (lf 872488965) (lf 136350381572192) (lf 872488965) (lf 872488965)) (node (lf 3288702993) (lf 1144009971320225838) (lf 3288702993) (lf 3288702993)) (node (lf 680011) (lf 7674584201973245181964) (lf 680011) (lf 680011)) (lf 8523849825)) (node (node (lf 81000833945388945089052676) (lf 963880277192015888) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2056383) (lf 882790748243132424) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 738672806958759958) (lf 7315693637) (lf 7315693637)) (lf 3506477)) (node (node (lf 1220745) (lf 1135023662652096540) (lf 1220745) (lf 1220745)) (node (lf 48933703852103) (lf 85222217941014) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960495) (lf 882796792335859750) (lf 7449960495) (lf 7449960495)) (lf 3391869)) (node (node (lf 1400875) (lf 7527082324569524437036) (lf 1400875) (lf 1400875)) (node (lf 5436448785) (lf 138004279394374) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 130849266401350) (lf 69826975031351) (lf 69826975031351)) (lf 783720904101576748))) (node (node (node (lf 13221601413) (lf 109955994845200) (lf 13221601413) (lf 13221601413)) (node (lf 29140480991253) (lf 1144014369366736950) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956932425629850) (lf 1071933684510818316) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935)) (node (node (lf 11745222795) (lf 138546787385360) (lf 11745222795) (lf 11745222795)) (node (lf 12685058221) (lf 698136016963354636) (lf 12685058221) (lf 12685058221)) (node (lf 7449944167) (lf 1044917583901933590) (lf 7449944167) (lf 7449944167)) (lf 3473723)) (node (node (lf 10551960982613777399822) (lf 963864884028997662) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035269) (lf 137999849816102) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944145) (lf 882802288686039088) (lf 7449944145) (lf 7449944145)) (lf 109955994902544)) (node (node (lf 59926672416805) (lf 9371864818334892130348) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327403610181) (lf 1130538761970434152) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372063017957968232630) (lf 9076897092324469669996) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1144008874291871788))) (node (node (node (lf 10134560903) (lf 139646432690192) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508519) (lf 1117004865827766348) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338135) (lf 78071231610894) (lf 6510338135) (lf 6510338135)) (lf 3457297)) (node (node (lf 82814444134824463330082835) (lf 810742494416699420) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564849) (lf 1107970729880502284) (lf 1564849) (lf 1564849)) (node (lf 1108016365787996326) (lf 8707655926492527198244) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457357)) (node (node (lf 11611185285) (lf 1135006070465789982) (lf 11611185285) (lf 11611185285)) (node (lf 59928551661581) (lf 96767425691696) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 1107982273275953200) (lf 16577880243) (lf 16577880243)) (lf 94568939094044)) (node (node (lf 8707709974640019669132) (lf 7896017207143898185774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269653250196) (lf 675614716802023432) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121032761) (lf 819754099167117364)))) (node (node (node (node (lf 1597573) (lf 963882483530252364) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 9371864819434403758126) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769431) (lf 1062924286098604040) (lf 66526963769431) (lf 66526963769431)) (lf 1139548161054703804)) (node (node (lf 5033287691) (lf 918833285130780688) (lf 5033287691) (lf 5033287691)) (node (lf 499755) (lf 129752774959212) (lf 499755) (lf 499755)) (node (lf 1892515) (lf 8707655917696434176020) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 30238650327059) (lf 1135007169977434140) (lf 30238650327059) (lf 30238650327059)) (node (lf 8412634141899923931268) (lf 792718756500865044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307900154029) (lf 1044925280483475492) (lf 130307900154029) (lf 130307900154029)) (lf 3342697)) (node (node (lf 15637815463) (lf 138546787385374) (lf 15637815463) (lf 15637815463)) (node (lf 16040681615) (lf 138001863196740) (lf 16040681615) (lf 16040681615)) (node (lf 139104664330421) (lf 8560226106682844512324) (lf 139104664330421) (lf 139104664330421)) (lf 95668450738206))) (node (node (node (lf 1409392645) (lf 138551552344160) (lf 1409392645) (lf 1409392645)) (node (lf 1450159) (lf 9371846808334429126708) (lf 1450159) (lf 1450159)) (node (lf 1810635) (lf 792710503989641228) (lf 1810635) (lf 1810635)) (lf 1024121)) (node (node (lf 94567463469188) (lf 112156629106704) (lf 94567463469188) (lf 94567463469188)) (node (lf 1400987) (lf 936833943771676680) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 9076536757075279380502) (lf 6778560549) (lf 6778560549)) (lf 3506479)) (node (node (lf 253979) (lf 1135024762163740700) (lf 253979) (lf 253979)) (node (lf 48933166964745) (lf 137998776336406) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718443) (lf 1062940778772873254) (lf 17114718443) (lf 17114718443)) (lf 3383707)) (node (node (lf 3154468875) (lf 9150395803058917769260) (lf 3154468875) (lf 3154468875)) (node (lf 6510223377) (lf 138005219033158) (lf 6510223377) (lf 6510223377)) (node (lf 140204444672231) (lf 1108015258624950342) (lf 140204444672231) (lf 140204444672231)) (lf 900814494413422636))) (node (node (node (lf 1105927) (lf 136347495137296) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 7822338331533634011208) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 666610814874189838) (lf 8389402717) (lf 8389402717)) (lf 3178761)) (node (node (lf 44531361898509) (lf 1144052852273938448) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228309039) (lf 747682759690207244) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 936831191771381782) (lf 7986864231) (lf 7986864231)) (lf 3547567)) (node (node (lf 1351843) (lf 1144008871808172062) (lf 1351843) (lf 1351843)) (node (lf 1044949476249731208) (lf 1130517866820010022) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 893033) (lf 96762929397808) (lf 893033) (lf 893033)) (lf 116559171977232)) (node (node (lf 90673421238059478307651620) (lf 9371900847131911159852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762089264516544363790356) (lf 1130537662727225452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2039929) (lf 918841538044854318))) (node (node (node (lf 11208417415) (lf 900814488306286608) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855654) (lf 9372062994310682837068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054815) (lf 78071231725582) (lf 6376054815) (lf 6376054815)) (lf 3277077)) (node (node (lf 14161436819) (lf 94564442800156) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 738675560569667598) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 90165859516452) (lf 16712016103) (lf 16712016103)) (lf 3424599)) (node (node (lf 125906229502117) (lf 109957605818398) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301381) (lf 1062946279485440048) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727329415221) (lf 107758045659192) (lf 68727329415221) (lf 68727329415221)) (lf 98966985670684)) (node (node (lf 61026184060967) (lf 9371756733043346669614) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106488855) (lf 7674638242969750470664) (lf 48934106488855) (lf 48934106488855)) (lf 136905708437736) (lf 1144013272338382900)))) (node (node (node (node (lf 1597575) (lf 1144026468625399884) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 9298113871936450363438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900403601495457864) (lf 9076861008551869251592) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 8523800687)) (node (node (lf 7453250302387237781643) (lf 1144013269854748688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564861) (lf 698140414741495816) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 936830091722801172) (lf 1990851) (lf 1990851)) (lf 3227943)) (node (node (lf 12282159251) (lf 1144024264971190300) (lf 12282159251) (lf 12282159251)) (node (lf 12027736542807803314182) (lf 137998642118676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104127393965) (lf 9076861023945032040484) (lf 139104127393965) (lf 139104127393965)) (lf 3482023)) (node (node (lf 15637717129) (lf 1144052852273938462) (lf 15637717129) (lf 15637717129)) (node (lf 130855844003982) (lf 1044942876092203076) (lf 130855844003982) (lf 130855844003982)) (node (lf 9298262528114529304756) (lf 1098986069003272260) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 109964249595934))) (node (node (node (lf 4630683653) (lf 1135043458626453624) (lf 4630683653) (lf 4630683653)) (node (lf 3691405331) (lf 9371900851529957670964) (lf 3691405331) (lf 3691405331)) (node (lf 1827019) (lf 936825693676175372) (lf 1827019) (lf 1827019)) (lf 3162371)) (node (node (lf 918828891447050372) (lf 1117009263874179088) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094074909) (lf 1130531058946473992) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 792716003695263766) (lf 15638241445) (lf 15638241445)) (lf 3178809)) (node (node (lf 10478020865789331144716) (lf 139646433230876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 44535120437257) (lf 1130538756467507222) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 936839987864404006) (lf 16040911023) (lf 16040911023)) (lf 13086515216)) (node (node (lf 11611234443) (lf 7822320301741961707564) (lf 11611234443) (lf 11611234443)) (node (lf 7718232147) (lf 138004279394392) (lf 7718232147) (lf 7718232147)) (node (lf 136905775440055) (lf 1107999865461997648) (lf 136905775440055) (lf 136905775440055)) (lf 963877534184423468))) (node (node (node (lf 4764803079) (lf 95660598870032) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 9298276015816687157320) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820701) (lf 738668408912248846) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 26939175837705) (lf 112155286552604) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341871) (lf 936833944040112140) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 747687702794911780) (lf 7986798631) (lf 7986798631)) (lf 3293509)) (node (node (lf 1351717) (lf 95663954444318) (lf 1351717) (lf 1351717)) (node (lf 1679563) (lf 1130533259983028262) (lf 1679563) (lf 1679563)) (node (lf 860241) (lf 1107982273275805744) (lf 860241) (lf 860241)) (lf 13087014928)) (node (node (lf 97318390243469) (lf 1116987273641721900) (lf 97318390243469) (lf 97318390243469)) (node (lf 134705007206597) (lf 1130538762238869612) (lf 134705007206597) (lf 134705007206597)) (lf 66528440295481) (lf 95663954616366))) (node (node (node (lf 1188959098322862084) (lf 1116987273641295888) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 105015642742935) (lf 1144030862041153620) (lf 105015642742935) (lf 105015642742935)) (node (lf 2089183) (lf 1107963581578133518) (lf 2089183) (lf 2089183)) (lf 3440925)) (node (node (lf 46731190509587) (lf 954858784151683100) (lf 46731190509587) (lf 46731190509587)) (node (lf 1728707) (lf 85221681070094) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 882795692824231972) (lf 7449976939) (lf 7449976939)) (lf 3318163)) (node (node (lf 56628540203047) (lf 1117004865827602462) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 138001863180344) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104933028083) (lf 130849266253880) (lf 139104933028083) (lf 139104933028083)) (lf 116561319460892)) (node (node (lf 34637770711055) (lf 7896026214343152943150) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038389123694614) (lf 7674728314962298044424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1024123) (lf 100066497658934))))) (node (node (node (node (node (lf 155655) (lf 1144014371850010678) (lf 155655) (lf 155655)) (node (lf 91277957943850287122169870) (lf 7896107279136445759534) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135254360342678) (lf 936823494653034504) (lf 135254360342678) (lf 135254360342678)) (lf 2056435)) (node (node (lf 1188989885118226436) (lf 954858784151683088) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1107986125593821334) (lf 9372062999808240975958) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892581) (lf 738671707447132180) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 10182981059645083369476) (lf 1144009971319816220) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 46734412128261) (lf 1062934733740933134) (lf 46734412128261) (lf 46734412128261)) (node (lf 1941613) (lf 1107975676206039076) (lf 1941613) (lf 1941613)) (lf 3162467)) (node (node (lf 12282290311) (lf 1135023662652096542) (lf 12282290311) (lf 12282290311)) (node (lf 8117504253868195217548) (lf 138004279394360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104933028069) (lf 130849266401336) (lf 139104933028069) (lf 139104933028069)) (lf 136350381572124))) (node (node (node (lf 1597587) (lf 117660831187030) (lf 1597587) (lf 1597587)) (node (lf 26941189365777) (lf 9371909855430677545006) (lf 26941189365777) (lf 26941189365777)) (node (lf 778323) (lf 675616915825278988) (lf 778323) (lf 778323)) (lf 9408965512754617893054)) (node (node (lf 42333143965709) (lf 1144014369366392848) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564851) (lf 792718755695558664) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 1044916484390453268) (lf 7852597349) (lf 7852597349)) (lf 3375405)) (node (node (lf 1237141) (lf 1135019264605519900) (lf 1237141) (lf 1237141)) (node (lf 48933166964805) (lf 738675561106538518) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298226494919463764140) (lf 91265371144230) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3187075)) (node (node (lf 127554490237064) (lf 9150368781461153497132) (lf 127554490237064) (lf 127554490237064)) (node (lf 53331750395977) (lf 10402594886) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260727) (lf 1107999865461932102) (lf 69826975260727) (lf 69826975260727)) (lf 138551552344094))) (node (node (node (lf 13221568645) (lf 95660598853648) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 9372080995515052818484) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 882782498684698636) (lf 1728667) (lf 1728667)) (lf 3285391)) (node (node (lf 25840603766799) (lf 1135024762163740688) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548469) (lf 1098963530357309448) (lf 1548469) (lf 1548469)) (node (lf 16443547813) (lf 882787996242837526) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 10551816850382935736334) (lf 810742494416699422) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933703852041) (lf 1062939682415673380) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976913) (lf 936845484885475376) (lf 7449976913) (lf 7449976913)) (lf 95668450738192)) (node (node (lf 1417261) (lf 918828888426643500) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1130533264412213352) (lf 14430134419) (lf 14430134419)) (node (lf 140204310192311) (lf 1108015258624950360) (lf 140204310192311) (lf 140204310192311)) (lf 1116987276527599660))) (node (node (node (lf 4764917767) (lf 6442696720) (lf 4764917767) (lf 4764917767)) (node (lf 1098981675319459988) (lf 963882476886474828) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980353229) (lf 792711603501269006) (lf 16980353229) (lf 16980353229)) (lf 3244303)) (node (node (lf 10035389090457605734408) (lf 138546786844700) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12819292335) (lf 1071941932861472780) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 792723699068698660) (lf 16577847527) (lf 16577847527)) (lf 3293511)) (node (node (lf 10773348923200854310916) (lf 963869282075574302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 96767425577008) (lf 44535388921925) (lf 44535388921925)) (node (lf 111830139851395719213236274) (lf 1044931877553242160) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 139648916504592)) (node (node (lf 8707709976289488486564) (lf 9372080991117006307372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269653364884) (lf 666607517547266056) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66528306077753) (lf 1135014320159031342)))) (node (node (node (node (lf 1106053) (lf 1117002671837872200) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 7896125293534955274286) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106603593) (lf 1098953083654291464) (lf 48934106603593) (lf 48934106603593)) (lf 114852565098911132447113276)) (node (node (lf 13490004101) (lf 1135002771930857488) (lf 13490004101) (lf 13490004101)) (node (lf 1405189058262908980) (lf 1144052852273938528) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1925351) (lf 792714902975676436) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 14295670933) (lf 1116991671687872540) (lf 14295670933) (lf 14295670933)) (node (lf 117111747322053) (lf 738675560972320788) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315497005) (lf 8781587017975575740452) (lf 7315497005) (lf 7315497005)) (lf 3211625)) (node (node (lf 11208532105) (lf 1135024762163740702) (lf 11208532105) (lf 11208532105)) (node (lf 16040845521) (lf 138005084799032) (lf 16040845521) (lf 16040845521)) (node (lf 136905641205941) (lf 1044942872669372484) (lf 136905641205941) (lf 136905641205941)) (lf 139648916504604))) (node (node (node (lf 1409359877) (lf 138546787385379) (lf 1409359877) (lf 1409359877)) (node (lf 1369121227842879504) (lf 9298276001523035996206) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 104576584825608356753915930) (lf 8707601870102859120652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1040505)) (node (node (lf 81000834017446539126980612) (lf 1117002666804314128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466539) (lf 1130511267736879112) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 7674584207470803320854) (lf 7315693605) (lf 7315693605)) (lf 3359023)) (node (node (lf 10067542152) (lf 1144030862041055260) (lf 10067542152) (lf 10067542152)) (node (lf 57729796874311) (lf 137998776074262) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735143) (lf 936839987327451174) (lf 8523735143) (lf 8523735143)) (lf 3416479)) (node (node (lf 3154485291) (lf 7822230229749414133804) (lf 3154485291) (lf 3154485291)) (node (lf 6510223433) (lf 129752774836294) (lf 6510223433) (lf 6510223433)) (node (lf 140204444672243) (lf 135247849783366) (lf 140204444672243) (lf 140204444672243)) (lf 878297596391964716))) (node (node (node (lf 11074183301) (lf 116553869918224) (lf 11074183301) (lf 11074183301)) (node (lf 31339638464533) (lf 9298276005921082507318) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 1107962482066653196) (lf 1810525) (lf 1810525)) (lf 3449251)) (node (node (lf 95667109314694) (lf 139646433230864) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091061) (lf 698139315498287116) (lf 16980091061) (lf 16980091061)) (node (lf 7986815079) (lf 1062931982679851030) (lf 7986815079) (lf 7986815079)) (lf 3506491)) (node (node (lf 86441664369572064459407374) (lf 94564442800158) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912455598217) (lf 1130511269750145062) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944113) (lf 7674728336952530599984) (lf 7449944113) (lf 7449944113)) (lf 109962102112272)) (node (node (lf 59926672416781) (lf 7896161321232462676012) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933972254741) (lf 1071986464089030764) (lf 48933972254741) (lf 48933972254741)) (lf 9150697582724241866934) (lf 810743601377476654))) (node (node (node (lf 11208302727) (lf 783720896249823248) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508503) (lf 1135019264605683788) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523620447) (lf 882783596988366862) (lf 8523620447) (lf 8523620447)) (lf 3358995)) (node (node (lf 10134659219) (lf 900814488306286620) (lf 10134659219) (lf 10134659219)) (node (lf 1548465) (lf 1130538755796418572) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 9002803831672416895012) (lf 1908841) (lf 1908841)) (lf 3424597)) (node (node (lf 12148056197) (lf 1144013269854748702) (lf 12148056197) (lf 12148056197)) (node (lf 100344827885064449117683724) (lf 138000521019440) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16309182643) (lf 9076861030542101807152) (lf 16309182643) (lf 16309182643)) (lf 107213926793244)) (node (node (lf 8707709976289488437388) (lf 810743596881182766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 7674584199774221926408) (lf 1761367) (lf 1761367)) (lf 8120901689) (lf 954870335466537012)))) (node (node (node (node (lf 1138823) (lf 112163273048140) (lf 1138823) (lf 1138823)) (node (lf 105015105872015) (lf 7896161322331974303790) (lf 105015105872015) (lf 105015105872015)) (node (lf 53332287332425) (lf 1071931485487562760) (lf 53332287332425) (lf 53332287332425)) (lf 1139548161054572732)) (node (node (lf 9597722763) (lf 98962489376784) (lf 9597722763) (lf 9597722763)) (node (lf 516139) (lf 698134917183275016) (lf 516139) (lf 516139)) (node (lf 1990891) (lf 882786895523250196) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 47832447049751) (lf 954873077803057180) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412670170696942895236) (lf 85222083723284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590605) (lf 1062939679261392932) (lf 139104127590605) (lf 139104127590605)) (lf 3162479)) (node (node (lf 15637733513) (lf 139646433230878) (lf 15637733513) (lf 15637733513)) (node (lf 16040845455) (lf 936856485035114564) (lf 16040845455) (lf 16040845455)) (node (lf 9298276040563618513108) (lf 1044942872669519940) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 98966985670686))) (node (node (node (lf 2483134469) (lf 139648916504672) (lf 2483134469) (lf 2483134469)) (node (lf 1450157) (lf 7822338320538517733428) (lf 1450157) (lf 1450157)) (node (lf 2056413) (lf 792710506137124876) (lf 2056413) (lf 2056413)) (lf 8389599329)) (node (node (lf 112159649513604) (lf 1117004865827602448) (lf 112159649513604) (lf 112159649513604)) (node (lf 2056363) (lf 85221278679048) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 747680006213517334) (lf 15906709733) (lf 15906709733)) (lf 3309873)) (node (node (lf 221203) (lf 1144031961552699420) (lf 221203) (lf 221203)) (node (lf 57729259986953) (lf 1130531059885998102) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 1071947978161831974) (lf 140203773485231) (lf 140203773485231)) (lf 3408255)) (node (node (lf 7181033515) (lf 9297969755648862617644) (lf 7181033515) (lf 7181033515)) (node (lf 14027432137) (lf 1130531063778312272) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 1108016358136594502) (lf 140204444672215) (lf 140204444672215)) (lf 918828892922937388))) (node (node (node (lf 1006706695) (lf 138546786828304) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 9371900862525073948744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321693) (lf 6493929531958414721038) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 26939175854089) (lf 94560953024540) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228309023) (lf 1130494775330652172) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 1044917583902081046) (lf 7449927751) (lf 7449927751)) (lf 3178821)) (node (node (lf 1368227) (lf 810743593928343582) (lf 1368227) (lf 1368227)) (node (lf 127556839309448) (lf 137999850078246) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315726385) (lf 1044931877553094704) (lf 7315726385) (lf 7315726385)) (lf 117658683621392)) (node (node (lf 90673421184014633310388236) (lf 963864884700430380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400632852) (lf 1108015258624950299) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147497) (lf 954858789453594670))) (node (node (node (lf 747680011046158471) (lf 954857684640038928) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 93696104730989123407855638) (lf 9372081008709192351820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523603999) (lf 1044913185855422478) (lf 8523603999) (lf 8523603999)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 1116987273641295900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 747682759824424974) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 1062939679261130788) (lf 16712016101) (lf 16712016101)) (lf 3178841)) (node (node (lf 8412526040113556504708) (lf 954875276826345502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323589) (lf 1071953478740197424) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528305913909) (lf 114354578571320) (lf 66528305913909) (lf 66528305913909)) (lf 100066497314844)) (node (node (lf 61026184060943) (lf 7379517380278345973806) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426780905495) (lf 792708307113869320) (lf 65426780905495) (lf 65426780905495)) (lf 16712122612) (lf 1144021519816441908)))) (node (node (node (node (lf 1204363) (lf 963886881576763476) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 9371900848231422787630) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 778333) (lf 6493893502061884063756) (lf 778333) (lf 778333)) (lf 115457101795695841518534718)) (node (node (lf 1155085) (lf 900819985864507408) (lf 1155085) (lf 1155085)) (node (lf 1548467) (lf 1130485978969063432) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 81369766608916) (lf 1990819) (lf 1990819)) (lf 3260711)) (node (node (lf 14429642899) (lf 954875276826345500) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 1130531059751780372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135037413930598604) (lf 792724798580326438) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3359091)) (node (node (lf 15637815433) (lf 6715398563727063498796) (lf 15637815433) (lf 15637815433)) (node (lf 1071978771065159822) (lf 1130531062973005892) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023543) (lf 9076861041537218084932) (lf 2023543) (lf 2023543)) (lf 10939531294))) (node (node (node (lf 4630814725) (lf 1144050657881211000) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 1116991671688233012) (lf 12282405043) (lf 12282405043)) (node (lf 2056415) (lf 1044912086343680012) (lf 2056415) (lf 2056415)) (lf 3187075)) (node (node (lf 112161729912964) (lf 1135023662652096528) (lf 112161729912964) (lf 112161729912964)) (node (lf 8389107765) (lf 1062934733338279944) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 8707655918795945803798) (lf 16443613413) (lf 16443613413)) (lf 3211577)) (node (node (lf 10478164980977407000588) (lf 1135043453861691420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745221) (lf 747687708499165220) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718383) (lf 1044926379995103270) (lf 17114718383) (lf 17114718383)) (lf 10938974224)) (node (node (lf 15772000427) (lf 900814489917128748) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 129752774836312) (lf 14430150867) (lf 14430150867)) (node (lf 136905775308983) (lf 9076861048134287851600) (lf 136905775308983) (lf 136905775308983)) (lf 94564442800163))) (node (node (node (lf 1543626759) (lf 98959536406544) (lf 1543626759) (lf 1543626759)) (node (lf 846776247694688404) (lf 9372081006510169096264) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6241755165) (lf 7674584203072756809742) (lf 6241755165) (lf 6241755165)) (lf 3195149)) (node (node (lf 44531361882121) (lf 116553869934620) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523341855) (lf 1044920335097200652) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 7674593222366639472676) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 29140078338053) (lf 1116988373152940062) (lf 29140078338053) (lf 29140078338053)) (node (lf 15772262603) (lf 1071947981182058534) (lf 15772262603) (lf 15772262603)) (node (lf 860209) (lf 936845485422542896) (lf 860209) (lf 860209)) (lf 136350381572112)) (node (node (lf 130304007577765) (lf 1135001672419639340) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 1130538762373087342) (lf 121510330671253) (lf 121510330671253)) (lf 66528440164409) (lf 107214061436974))) (node (node (node (lf 9740205138888510980100) (lf 1144008871808172048) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135801968320663) (lf 9298276022413756923988) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288977) (lf 936826793724870670) (lf 6510288977) (lf 6510288977)) (lf 3473693)) (node (node (lf 29139004465157) (lf 963865983540641820) (lf 29139004465157) (lf 29139004465157)) (node (lf 1613893) (lf 882790748645785614) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 936838887815823396) (lf 16040960235) (lf 16040960235)) (lf 3375457)) (node (node (lf 10847144907794593103878) (lf 1144026463994478622) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 16844898360) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905641320661) (lf 135247849635896) (lf 136905641320661) (lf 136905641320661)) (lf 6442737692)) (node (node (lf 61026049777679) (lf 819750796135940142) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164759) (lf 882780299661443080) (lf 135804116164759) (lf 135804116164759)) (lf 1040507) (lf 1116992774085738550))))) (node (node (node (node (node (lf 286727) (lf 1144021519950659638) (lf 286727) (lf 286727)) (node (lf 91277957943850287122137102) (lf 900815589428756526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135254830145686) (lf 74772696842248) (lf 135254830145686) (lf 135254830145686)) (lf 2056427)) (node (node (lf 1122439) (lf 963865983540641808) (lf 1122439) (lf 1122439)) (node (lf 1107989974220062870) (lf 9372081014206750490710) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925349) (lf 7674584206371291693076) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 14295408787) (lf 918833285130780700) (lf 14295408787) (lf 14295408787)) (node (lf 97926090784102505085681668) (lf 1071941932995690510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389501029) (lf 936838888352776228) (lf 8389501029) (lf 8389501029)) (lf 3309923)) (node (node (lf 15503646887) (lf 1144030862041055262) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 129752774836280) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028053) (lf 1108015258624950328) (lf 139104933028053) (lf 139104933028053)) (lf 136352529055772))) (node (node (node (lf 7158066364012550996100) (lf 1135024766928781398) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719405) (lf 1116988373153349678) (lf 3288719405) (lf 3288719405)) (node (lf 778315) (lf 8707538819708075819020) (lf 778315) (lf 778315)) (lf 8523849849)) (node (node (lf 42334217707533) (lf 918844280247222288) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564843) (lf 85221278416904) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 1098959680724205588) (lf 7047258181) (lf 7047258181)) (lf 3391789)) (node (node (lf 10134659209) (lf 1144026463994478620) (lf 10134659209) (lf 10134659209)) (node (lf 57729259987013) (lf 1130494776001740822) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135037413527748780) (lf 882796791127900198) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3219847)) (node (node (lf 127555161342088) (lf 9297942734051098345516) (lf 127555161342088) (lf 127555161342088)) (node (lf 6510223437) (lf 16845045830) (lf 6510223437) (lf 6510223437)) (node (lf 65428660084791) (lf 127550328864838) (lf 65428660084791) (lf 65428660084791)) (lf 139648916504606))) (node (node (node (lf 10000375941) (lf 98959536390160) (lf 10000375941) (lf 10000375941)) (node (lf 31339638579237) (lf 9371909859828724056118) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056395) (lf 936825694213242892) (lf 2056395) (lf 2056395)) (lf 3293443)) (node (node (lf 9961448974183116652550) (lf 1144031961552699408) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548461) (lf 1107970729612066824) (lf 1548461) (lf 1548461)) (node (lf 15369543845) (lf 936831191234428950) (lf 15369543845) (lf 15369543845)) (lf 3391803)) (node (node (lf 10551960965571011592206) (lf 900814488306286622) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874249) (lf 792724804284579878) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976881) (lf 96762929283120) (lf 7449976881) (lf 7449976881)) (lf 98966985670672)) (node (node (lf 26941055131685) (lf 9150503889449974857772) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929188018558074372242) (lf 1130534363923857512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372063017957968363734) (lf 9076861061328427384936) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1135001675037114412))) (node (node (node (lf 4765048839) (lf 136347495153680) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 9150548943038434689100) (lf 1499191) (lf 1499191)) (node (lf 138553297895628) (lf 792711604440793102) (lf 138553297895628) (lf 138553297895628)) (lf 3375377)) (node (node (lf 1204243) (lf 139646432690204) (lf 1204243) (lf 1204243)) (node (lf 17114325175) (lf 1130534357749841932) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 7674638258362913259556) (lf 16040911015) (lf 16040911015)) (lf 3342663)) (node (node (lf 10773348927598900822020) (lf 98962489376798) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388872717) (lf 138000520904752) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 1062946276331159600) (lf 16577896691) (lf 16577896691)) (lf 139651063988240)) (node (node (lf 8707655931444491223180) (lf 6715425586424339398702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098995421161226388) (lf 6124994647185017716744) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528305946681) (lf 1144009973803499566)))) (node (node (node (node (lf 1138821) (lf 1135017068199903304) (lf 1138821) (lf 1138821)) (node (lf 105015240155279) (lf 918829987938271278) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426882133) (lf 936823495189987336) (lf 66526426882133) (lf 66526426882133)) (lf 139104664527069)) (node (node (lf 1646729) (lf 1144009971319816208) (lf 1646729) (lf 1646729)) (node (lf 171531867463734) (lf 9372081032898448162936) (lf 171531867463734) (lf 171531867463734)) (node (lf 1990887) (lf 7674638249566820237332) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 954862087049461892) (lf 1144013269854748700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289221) (lf 747682760227078164) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127639757) (lf 9002947946860493013028) (lf 139104127639757) (lf 139104127639757)) (lf 3260777)) (node (node (lf 15637733541) (lf 1144031961552699422) (lf 15637733541) (lf 15637733541)) (node (lf 14966988943) (lf 138005219033144) (lf 14966988943) (lf 14966988943)) (node (lf 136905641074869) (lf 1071964470836248644) (lf 136905641074869) (lf 136905641074869)) (lf 139651063988252))) (node (node (node (lf 2483101701) (lf 138549404860512) (lf 2483101701) (lf 2483101701)) (node (lf 11879702701) (lf 9372062977818008420398) (lf 11879702701) (lf 11879702701)) (node (lf 1827037) (lf 9002749775282748817420) (lf 1827037) (lf 1827037)) (lf 8523817057)) (node (node (lf 112711552835723) (lf 954875276826345488) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466523) (lf 85221278531592) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 738672808166719510) (lf 7852564549) (lf 7852564549)) (lf 3408175)) (node (node (lf 1269787) (lf 117654187327516) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 1130511268676403222) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 91265371258918) (lf 8523735087) (lf 8523735087)) (lf 3539325)) (node (node (lf 3020251147) (lf 7896017206044386557996) (lf 3020251147) (lf 3020251147)) (node (lf 53331750363153) (lf 138004547862598) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905775538391) (lf 1071984262045827142) (lf 136905775538391) (lf 136905775538391)) (lf 810742501865848876))) (node (node (node (lf 13221666949) (lf 117653515763728) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864357) (lf 9372062982216054931510) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321749) (lf 9076861010750892507148) (lf 6510321749) (lf 6510321749)) (lf 3482023)) (node (node (lf 9346855575561) (lf 1135043453861691408) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 1130484879725854732) (lf 16980091053) (lf 16980091053)) (node (lf 7047274567) (lf 1071939182068809750) (lf 7047274567) (lf 7047274567)) (lf 3522875)) (node (node (lf 303139) (lf 1116987273641295902) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 91269867552806) (lf 128107132035209) (lf 128107132035209)) (node (lf 909393) (lf 882802289893998640) (lf 909393) (lf 909393)) (lf 109964249595920)) (node (node (lf 59926403915789) (lf 954857685445673004) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610133) (lf 1130534364192292972) (lf 64327403610133) (lf 64327403610133)) (lf 9372063017957162926262) (lf 819750800632234030))) (node (node (node (lf 10134610055) (lf 810742494416699408) (lf 10134610055) (lf 10134610055)) (node (lf 30239992635415) (lf 1144026463994642508) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338079) (lf 882783598196326414) (lf 6510338079) (lf 6510338079)) (lf 3424531)) (node (node (lf 12013723795) (lf 954857684640038940) (lf 12013723795) (lf 12013723795)) (node (lf 12752224432) (lf 698139315632504846) (lf 12752224432) (lf 12752224432)) (node (lf 13282196222757368004680) (lf 90164651556900) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539285)) (node (node (lf 15369412773) (lf 100062001020958) (lf 15369412773) (lf 15369412773)) (node (lf 100344827939109294114947084) (lf 936845489918836784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224480056519836713138) (lf 107756837699640) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 95668450738204)) (node (node (lf 1433647) (lf 9150395804158429397038) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 738665111585325064) (lf 48934106587207) (lf 48934106587207)) (lf 66527500640313) (lf 1135006073083625524)))) (node (node (node (node (lf 1204359) (lf 1117004870861127756) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 954858784957300782) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769429) (lf 1098953083654438920) (lf 66526963769429) (lf 66526963769429)) (lf 1139548160517701820)) (node (node (lf 11476787339) (lf 1116991671687872528) (lf 11476787339) (lf 11476787339)) (node (lf 417835) (lf 698136016694919176) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 7674728321559367811092) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 10256777031044682629126) (lf 109957605818396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412670172895966150788) (lf 137998641856532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127590573) (lf 1071946878650351652) (lf 139104127590573) (lf 139104127590573)) (lf 3285391)) (node (node (lf 11879620745) (lf 1135043453861691422) (lf 11879620745) (lf 11879620745)) (node (lf 130856783577290) (lf 107762542116932) (lf 130856783577290) (lf 130856783577290)) (node (lf 9298276040563618513076) (lf 1062957271447437380) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 100066497314846))) (node (node (node (lf 4630618117) (lf 139651063988320) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 918833286473154612) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 8781442889593360089100) (lf 1810587) (lf 1810587)) (lf 1024097)) (node (node (lf 918828891447050372) (lf 1144026463994478608) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227824150015983770) (lf 137997836812296) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 792716002487304214) (lf 16443580645) (lf 16443580645)) (lf 3424565)) (node (node (lf 1269907) (lf 136347495694364) (lf 1269907) (lf 1269907)) (node (lf 48933703852101) (lf 1062934734277804054) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943791) (lf 1098969576328708134) (lf 16040943791) (lf 16040943791)) (lf 3506559)) (node (node (lf 90068884478223274941366282) (lf 9371756731943835041836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027423944) (lf 1062963871671484496) (lf 14027423944) (lf 14027423944)) (node (lf 140204444672183) (lf 1044949469739286608) (lf 140204444672183) (lf 140204444672183)) (lf 918841537910636588))) (node (node (node (lf 1543577607) (lf 139646432673808) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025196665124454420) (lf 1135017065582428232) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241820749) (lf 675618014128947214) (lf 6241820749) (lf 6241820749)) (lf 3260681)) (node (node (lf 44531361898505) (lf 95660598870044) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341879) (lf 792718755963994124) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 1098960780235833366) (lf 7449927719) (lf 7449927719)) (lf 3195205)) (node (node (lf 1400995) (lf 954858784151683102) (lf 1400995) (lf 1400995)) (node (lf 127557309112456) (lf 1130531060959739942) (lf 127557309112456) (lf 127557309112456)) (node (lf 893009) (lf 1071953475719970864) (lf 893009) (lf 893009)) (lf 117660831105040)) (node (node (lf 90673421238059478307651596) (lf 9298122878036193493036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704470319301) (lf 1108015261108060268) (lf 134704470319301) (lf 134704470319301)) (lf 8121147449) (lf 95663954444323))) (node (node (node (lf 1122313) (lf 963864884028997648) (lf 1122313) (lf 1122313)) (node (lf 93696104730988573316399126) (lf 1117009263874277460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827031) (lf 1062927584633339918) (lf 1827031) (lf 1827031)) (lf 3375389)) (node (node (lf 1220629) (lf 1144008871808172060) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 1130494775464869902) (lf 1614019) (lf 1614019)) (node (lf 16712016073) (lf 882795691616272420) (lf 16712016073) (lf 16712016073)) (lf 3211609)) (node (node (lf 1368103) (lf 963882476215304222) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1130538758212337712) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329300533) (lf 5906153528) (lf 68727329300533) (lf 68727329300533)) (lf 109962102112284)) (node (node (lf 25841409253391) (lf 7527091332868290822190) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151174) (lf 74772696727560) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712122600) (lf 900827140072210486)))) (node (node (node (node (lf 1335435) (lf 116561319559252) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 963865984212058158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 761939) (lf 6051198665889813790732) (lf 761939) (lf 761939)) (lf 1148555360443678942)) (node (node (lf 24740152582155) (lf 918834384642424848) (lf 24740152582155) (lf 24740152582155)) (node (lf 1548459) (lf 738675560167014408) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 1044916484390305812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)) (node (node (lf 14429642887) (lf 963882476215304220) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504384708614) (lf 1062934734143586324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413930598572) (lf 792724799788285990) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506547)) (node (node (lf 96768164659336) (lf 7822203208151649861676) (lf 96768164659336) (lf 96768164659336)) (node (lf 130856783577230) (lf 1062957274601717828) (lf 130856783577230) (lf 130856783577230)) (node (lf 69827109511255) (lf 114355115524166) (lf 69827109511255) (lf 69827109511255)) (lf 13087014942))) (node (node (node (lf 9463472261) (lf 1144052854756982908) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 1135006070466150452) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 1062926485121597452) (lf 1826971) (lf 1826971)) (lf 3195139)) (node (node (lf 1171471) (lf 1144030862041055248) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 1130533257969762312) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 82468070162454) (lf 15906676933) (lf 15906676933)) (lf 3277113)) (node (node (lf 10478164998020038606868) (lf 1144050653250650140) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166948361) (lf 792723704772952100) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712696983726) (lf 1062940778773020710) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 10938990608)) (node (node (lf 11745452171) (lf 9371846803936382615596) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 138005084799064) (lf 16309199059) (lf 16309199059)) (node (lf 140204310421719) (lf 1062977062656868440) (lf 140204310421719) (lf 140204310421719)) (lf 94568939520044))) (node (node (node (lf 2617368583) (lf 109955994861584) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574692) (lf 954875277631717452) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389369885) (lf 738668410120208398) (lf 8389369885) (lf 8389369885)) (lf 3244301)) (node (node (lf 44533509398537) (lf 117653515780124) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564855) (lf 1130531059214909452) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 747687704002871332) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 55528894341157) (lf 1135002771930857502) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925323) (lf 1130534359494672422) (lf 1925323) (lf 1925323)) (node (lf 7047094321) (lf 8560226095687728234544) (lf 7047094321) (lf 7047094321)) (lf 136352529055760)) (node (node (lf 130304007577741) (lf 1144008871808598060) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704470204565) (lf 1130538762775740532) (lf 134704470204565) (lf 134704470204565)) (lf 8121131113) (lf 1116988376039227438))) (node (node (node (lf 9740205138888510980100) (lf 810743593928343568) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855784546461073558) (lf 9372081013107238862932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12986944728738600517712) (lf 1044913185855569934) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490077)) (node (node (lf 46732801187861) (lf 95663954444316) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 936833944174329870) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 90165859631140) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 10847144912192639614982) (lf 963886874261880862) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306960629957) (lf 10402594872) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905641320629) (lf 114355115524152) (lf 136905641320629) (lf 136905641320629)) (lf 10939531292)) (node (node (lf 91276186993368266130636814) (lf 9150404811357684154414) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135254830145746) (lf 8560172030501967134728) (lf 135254830145746) (lf 135254830145746)) (lf 1007731) (lf 1116999922186387510))))))
set_option maxRecDepth 524288 in
private def p21070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7140e78c73199903be13380db01ba01e402c805b00aa014c0778c711aa234b410581550312139c271818b024a368c6d08cfd1aea326c10a8d9e81df03cc133805900b6015402980f11a4e2d3c6318b5105ee03bc066838b071e0494007801d1912048c104c209069612e436d8c7684130fb402c805b1a5e0154631838f07162d445a780770412112c1de8cb9041f0bdc233420980b2016c6918d310bde015463183911a6a0bdc104837f0a8234ca104c07900b2016c1e483db0dee094469b40ef81b6016402d80f11a3a01546318209041e2d445a7826700a60ff409180ef05da0ada1fec05900b601540788c6301e6349c06d8d1d01960e3c1c58d2f042234d40f782f716a22d3c03c80530012001c0008125023a32246918d8f19b609344df8d31069612e436d844b07fa0ef469c831109a60dd469984fb039e12b40b2868d0c7a1c1438a84830b4a14c26c7c2f702a601440134c77862a31b61de844a81e303cc13380db00f2016c02a8053000e00040aa80f10312121424684c909d2138c6298c6d18ce31ec63a818b18b631a425485db09de1c34320868f02ca07140e78c7718e70dd42904c5382aa014c0c484e309ce13a4066838f024a003c00e812307fe0ef46298d8b1b1e352c6c68c951ade062c10a8cf698a712442428467862e0ed418a40f181b6016c02a80f118ce083463c805b00aa0dce0928c5318d231cc03c805b00aa064c0c58c7518b6085612689be81e3016c06d820b16da2dac0798d4b042e0854109826700f2014c0028001024a32346a18d5307160e3c0658cef024603bc07882b708960dcc164846707920f6c2f68d5904a20a44584c10516121af2677cd531a86049464682f71aae2db45b5815500a60fb408e802700a2339412689bf1aaa0d2c25c84e319de112c1e183bd093e0c441ba850299df12e41a582f706e60c441e485ed0ded26fe0038001099617bc25489be9973131c0d2437f897e0dfc18b46f7800a000437b4b098e4e19c2583cb09160e112a642c4a9049a26fe2778167137b272438646db86e60eda341c6fb0db503ce079826701ba015c02d89bd198e036c06e807900b2016c02981251aa234b46ba8d9f02aa062427384e30316368c3418da0937b03cc13380db00f2015c02c805b00a6246465b8cb502aa062427484e709c6062c6688ccf199632ac4df8cbe9233036c03c805900b6014c0928919137a033400e801f0722048c1f686951a5e348c64485ed02070f34002800102051a5602980050002062427484e303161a546d38d79193e36c468083cd0bba093437bc1051bf6106a34ac0070002129c34a8db51a0636ac6508d7b0bb609341e6841b02ce1bdc4e4c7270d1d1a564e48d7719de35f42ec869493931a0c6d68cff137f176c34a46838bde1a0c34a83cd190926f603c805900b601540298c6318e6314c634815503120f3427384e318f21a0c63a491980b2016c02a805318ce34746468d431aa60e440aa8189079a355c27186831aa923b62b385cc8d2b132c2538007000237dc27780a70e260594325c64b0d29026e09c809a8db30f34341c0090002129c26585ef09de15a41854103883637f437b8727014a19c408146738332336a079c0db01ba01e404e86d90ce60294170826700ae016c02a805304661a0c07988ed12322712079c2e101e60d6c17e89bd19720e14092846508c2323c6ae83cd139e18ac4e849bd876a18c44de49198c560bbc16489c88d07015402d805704660b8413380530d0623b470789ca8d070b8434180f3858e03cc6a8491782d6009a079c1b903c6054c6f9835b196e0de46338b6b16da032c1c782b71bda03cc0778171004d1a0e1ad82e105fa1a0c1da8cb9070a04942308c8f1aba0f3470789d28d07383c4df456d8ada1a0a476c2e11c1519ce36c82e101b601e411988ed04660bf402b805900b601dc0038005000232dc68e8125191a0d546a983cd0206063c3398ce50c8a12cc348816491db382c47646d981b6037403c80a3014e385c11982e10db2245c31582ef0592246236cc0570466386c0048005000232e40928c8f1aba0f3408186d9060d386e1da86311241385e1708e171c1e246a70bc05b0466385c70cc53d08f60b8470a4e17924e0ed46a84e158c06188a709c15503113846163823505dd15b639986fc8217041c0858026848711841f140f3837237cc15b8379089615b407982429c1f180c23d853d0c45383636b87270d79382e16382ee9c1317ac2b1465f8e42197a6fbc4cb1bed1b6636c8e078e2e19ca6fdcdfb0ce1381630086169c071c9c36b46f18e661bc2379c6790dfd1a9e39686a68c9b19343794e0184660bba6ffc6db0df61a4a6fec00900020c1c20d86d71bf71c9c37b4df989ee17da6fbc0090002129c18484ef0ad31b5c393870c878f15a41e3471989ca1722327c64f0e3137d60ab8159056d37ce0dc81e89be3193c33580e28cf31cb433c4def82d20b2c0f14ded85f20bec2254deb8e9e1d340134de9881e0ee41ea4de78a16075a6f2c13108be04fa6f1c4c3062937863468ddf8e4a1a5a358c71b0d611ab639986ac9bbb03b40134ddb877a0f92395c72d0e55376639986829baf1cdc345c7030d151cc639987309bab0b2c0f246518ca219fa6e9c131014605046e8c0e31b9f19e439686689b9b37344e380a510f5373605180a91169) (ReplayFast.packedGroup 6 0x179c0404d1d8dbe1c9432980809a0b1b443734d038df61a7a680c4950a7d0c260ef80b706c60e0467c8031061133be00680150946342c25381df19f20e0405b4ce5894613ba66dc4ef19a30c6c667c6250e151b060168cce8a6b07cc0be421385e612bc1e5830a8307060c0c0835106ae12e427b819317da0c8467e85351a1a33f402d86c10102020c014821319451b0626a805b0bcf196c36886e7063514d65f68d0700b60bdc6738155042e317406a80830cb6196436886fb0dce1b0466683f307e232b468885350ace343c2f3829104a2333e0928c86999b0bd418c45358b9214d424f421399ce035462e89190426319c1c082c703c9101e17a86e3063110162028439080d332e1de8402997f04ac6434cb9879a0c2a65bc2f71bc532ae02b811900060202651c02f005630aa08bc2f5063a045c13286e2994313641fa831c993f31d402d87218e220204143c6fb0cb10a1614282a5050d17660a785d88ccb1c843324c8d8db20202644c15101d209a40bf81190d3a099638b867484c7099414e8262990b11dc1ff4c7b869612e427c4c79886a10bc17386208a4f0d6c1cc45238a4e121c29146a98e361aa263bc39f072e02640664c75899e13ba639c1ad040931c6263817487b30f642254c6989fa14fa633c0950165318e172827e98b71214243853e98af029c4904c538da21c4a0b2c14f006a073c0b24b4f812a03322e7c095016d172e2e5848f0b9d2c260aa89bf89d20622367c2990da61b3a35cc7230d71246604a80b491db04e405a41bb82ae06ec013467380b619ca38ac26b02fd1c3e00c849e8e0b137418dc2f506351bde17a806706391bb611e82b68db70554273849e8db3377c329468f80fe1a3c35fc7270ca91a566ef870a8ce70bd418d867180fe191636f87250ca5190639186ec8c7f03341cc463d85e60c22312c7250dbd188e21b84490709185e0a781648bb30934254803902cd14c6253833d09dd132e0a8806304d205f4233c28d03731a5c39286ba812f06e404b80cc817b164c30a40b98172003c05e43f98752038a1edc461061a0e121ebc60308f2171431043c785c60dc630185ad0c410db61b6842106e10e2e30182e30c450dce1fc864d0d0d0ba63148633151509ee314899484f318cc49b421588ca185a107c35f0c0e11ec2998623054e140a104c6010c2a185c2b384bd093d040e32a81018016190431f40ef8c0616b431084390add01e617480f2801312e4188400789520592002c0dd00ae016c02a8005198e315c0038391199d001e002805700b6016465a80db196e064c66580070bd632fa003c00500ae016c02c8cb501b632dc0c98ccb0996001402b805b00b232d406d8cb70326332c0778079031632ac0818cbe800b036c06e807900b2016c02a8053000e00040028c711aa234b41058155032636840048da309ce062413e818b1aea369467e84cd0bb612a4277870d0c821a3c0b3824d024a326a004c1931b42049464d8d751b3e08540c58cfc800b016402d8055000a318c00483911a69002602c805b000a002469785ed1a45002602c805b000a036c68e80ef00f20024691805900b601546318053019a04946448d2f001e016402d8209020219ca104c05900b60154631838f07162d445a780771a62069436c8d27098e083c1e4846704a234dc1eb83db0895002602c805b000a348c02c805b00aa0014631807901de036c68e820901960e3c1c581250242046c6448d2f04f234c4339805b00b22d445a7824d0012119c69383c9079e0bdc1a58d370db60f1a13cc07900b2016c02986d9042a349c6c78cda82030084007805900b6002412681011a4d082613c805300aa016c02c800518c62d445a780cd07160e3c007801d0042049448c812319120824693427980b6001402c80db04663472002c0db00b601540298155000a319c13d8c79041a139c0c9818918ea09f46348c7b099a176c13c427b81b6016c02a800506e6319a13cc05b00aa036c633819318ea03bc03c818b18b631a4081c4a909de1c3c32286bf051d0016077807900b6014c0818005041603341c8838f001e0074092812304fa09ec13c81930bb236d46d78d7b0bb614c22ecc1930a6218942ec8da70bba35e22ecc5d90bb635da298c0f3000e00040c9818b0c7a36d46d78d03194214c46bd463d8bee18942a48da71af2327c680824d0c3600242338a431b1a0f2413184c3041d18966be8dad194636c410a818b1a09001608180db00b6350c6a980050ba617bc2ee85e71aaa356c6ac84e304fa23b2002c05b01b603bc002410188ce0d2c25c83c9062900161c88d571a8604946468007000a000414786bd0c8219c434785491aaa063c672824d0201040e06d807900b6189408180db00b6350c2f68d528207036c03c805b02061896105839107da055409281210d2a314a081c3ed01b601e402d8125024232346a981031a96314c10b821307160e3c0658cee878f0f1c2254531899a3212080c1010146058227dc9c90d79134e16682cf02e9119e002800116120a32004c4b3001200041e6824d0616383414643fd9b9a248c05388f481e7180c31240f18e2e1afa077c26701b6037403c805700b2016c02a8053000e000407980ef198e315c6608cb7196a082c0aa8189090a123426484e909c6062c6688ccb195632fc25485db09de1c34320868f02ca)) (q (ReplayFast.packedGroup 6 0x1c7619b832b19ed1c6e217843307311c5e0338d54822f019408b4709866a327a383c2bf1ba51c162688bec8e071354677446780b2119a37dc0670e2d1be61608de683db0bdc0f646eb86623422374c0590ce91b4e0338d368da30bd465043eb80ce0faa003c14f000d02f630080bc827f04c409f4145826605120a5c133029518362fd860c82c7053c0b14161829e05820b3c14f02cd05060988140828704c40a1413b826204ea09ec13102790c1e1798306829b04cc0a64149826605220a3c133028d0c7617a831c82fb05440be461d8bfa187218fc2f5063d1a8619e86a08d031b4c34041b78da206da324c6d10c911b0e36886c28cb71b4432d46478df6191a372c6fb0dc9198637d86608d9b1c6c375466b8e3619aa321c7230c851ade39186b68cdb1cb433646cb8e5a1ba2364c7330d9110b6399842c81d71ccc075465d8e4e197231dc7250c75159638f85648d931c742b244838e12120a363c707090510b637c842c85331b3414c46a38d920a62337c6cb053119b63638298836f1a8c0db40eb8cda03aa321c66f01d5002e321800a8c7718ec00546478c8e002a324c64900151bd60308b428d2b019c6ad44db8666136a256c15318e1059625681648c43019c38242158c020852269c15309a50dfe17b837e80130bdc00440f5826e03d22b7c6050add070e0ab81c28c3f180c30f46158c0618820bac15302e90c5e17b83168a07181c28146138c021852308c6010c2515a6300861086270bdc189431185ee0c4203cc47b00f10f5e17383d6830713440c141ed86ee0c4a0c1c33d0ad1000e0018129030505fe26881510d2a05fa0c1ccad0306019467e41e783ce0a7c0f646df8122031a350c03b0e4119fe25f8c2a883719fc14c87030d990c5636886a08307000c0958cfd030633c468385ef0662321c26782f5000632e465683f3063a1b7c39286f508360f241e783cd1a1e33e426182f7008a023c18a4cb98252000a651c4e509fa127a2b4c03b0a6215a43904bed8bb6021434ac69509dd000e5f681831a62000a390c2f3094e32e2001c00319e10f760aa81a48007341c5f681830bde000c1f684ed19fa0d5c17a84cf00b60c741ee86e50dbe33e437d87250e22194c2778ce5010212846858c2b19451b0617a8cbe87bb00c4390853087b30f741ec400397da33c467e805b000632b46ac86c080072fb467e805b030613b41ab8d0719a2339c38b83f319ba000c502820b1a9531761e8830b85e60c2a36bc15102fd0c260a884d11a39000e0f78183099e0bd45f6805b063a1b7c39286530dc21c9c36b8001010200a40018ca3022e0c240628c5c9a9708341cd4d23841a09f2677c151168607f46a549bf819e01fa13ec07302aa09f44df430999a2339c5f68183002a33bc1848d229ab3196c36886e70306355e267831a9a1312942f18c7499a315740c146c18d82020265fc3f3063914d60a885349913134433a4c53899e3342362cc530cb501e629e80788d7f1afc040443b81aa01ea1cfc06319110e6e1cd843b073d1a5e13580850d2e1c9435d828e88cf09ac23380848cc71c94331418399fa060c6838cf10d8a33741998bed1ab2137403383f3191232fa362cd0703063424199819517d90c6639986c50531060e0c183191a1119d60a88d56863333f418c806d19ba1374678806b195a09a417a80530ce91c5e1f987169b4b12d4041431997da33f4029831900e633740928c871afb00b4682471785ea1c5a35ac2cd04b90c6667e8cad17da33c417a80531a0e0fcc18c86b519ba1c5e26e8d7d07d51ad603886b486330fcc17a805300020c6432d43eb84d2356a1f3c3e708620faa26cc06709b11b8e16381e28ceb341c1f9831d0dc61c5c33a811901d232fa203c5bd0809060e6848183080e2fb26d1c2f7062935f6681831c9af7110421d83fe880f101c67e4c5d969e3172203c195080e35660948cac880f337426e806719e20bd41348d591ab5060e684840703053476134817e98570bdc0258d1c89b313646818084880f101c678408582a20212203ccfd080e339c06d8c2b01aa317403b819f169e339c10b8d7a9ab31a8436886e7063a0fcc68346b598ba035435a4d398922124c0134d3785ea09c46508d5b1a07340c37244078326337402c8d391a66000c36084071a0d34ce02c80809a3b0e041894d1188ee112a203ccad00b209a41f981190cea1c5c2034d0d80b2341668e87049687135418d4715808e02d218ccd0506311ad60c98ce68cb316b424f44db80b61362116c01d017506260a88059010b136c38a408389fa1482000c083000202120c1c1831ab233720c1cd371a12060c271815519fa016c25a8b431a0e020c32d86590da21bec37386b509b234442f88d330312064c0f78ce7045a07142a88d0d09fa148428f8465059218520c1ccf11a12138c0aa8cfd00b634dc25a80771a0e020c32d86d10dce34cc0c4818309f134ce26c8d1105ea34ca6bdc5511a1935e633c86848d7f1afc36b42138062084a69bcd371a11356e0a884dd02fd35666a18cfc9aaf07c40be4d3384fa34cc6564d5585ea054426e817f063a099c1f685cc9a971b94681817c9a6f33f46858d3719ba350e02d80831a73196c36886e70e0934de0c9855919cd136617a84d907e20c7269ac2f51a670fcc18c45e98bd213ba698c3491a0d348e2a98d0a8bcf) (q (ReplayFast.packedGroup 6 0xd046e94cf780a233dc2564d358cae03c432a89c90066306c0168cf9049a17640b382911b8e12cc2e984df18f6367262ec655139200cc60d802d18ba346c12685d902ce371c25981ed1b39317662e8d9d06ee02e262ec6551392380c0198c1b005a34d425084bb18ba0d046e34d358092195c078817519ef09140cc8cf70521346611682351ad9058612681608abf00cc60d80551a3202040678c4f0abe36ca116cca90066306c03e8d41005a320c02a80d500f6194c6ef822c9a13035c03d86530c4a340e3108db28abb131c6d8422d8cea13746d9407d8aba371c6418d031ada33e42738de719b201f46ce8d871a9600cc60d84b901aa01540178de3049a34641278ca90ca6372c1ef804f0c4a37146d183211a6a36ca03ec55d1b8e320c6818d6d19f2139c6c3818f1a36378c0198c1b0062320c02a8d031ada03542ae8dc71a1201f432a89c9031e346c2598cb3189e15746e3822d0966352a116c2450066306c0188c8300aa340c6b680d50aba371c684807d0caa2724701830b0c7a0f241b18dc5020a32a4023818f1a36185c0e2822d021d379e2ae8dc71906340c6b68cf909ce361c0c78d1b1bc609340928ca89bc700cc60d802f01aa015403d8655139234746e584b70cae03c4329862502ce12046d784f90ba60a426d7c033183601541908dae9bb711ec30a455d9a06157262ecc5d0076346a2aec55d1ad9374e3398db298bb128426384c518ba36726acc0d51ab137260198001183536d62548cb29aaf131c02883169a07340c0c98dc69a07320c0198c1b1aae340c0198c1b00aa062c68d802f0101355e0198c1b190601546d986530c4a00cc60d83351aad26fe0158055137d001600280009b6301446d14daf863636ca6d6cdc71a070d246e24cf99a0633e46e341ed89720d2c02581ec9ab300c43394d4b831e346a29ac4d70a6934761278d589a07340c6b685511b913466019807b1835340e68c8d031b6534666e481931a82135c0198c1b1a32313c0158d1d1a95356e259863c9ab312c40b344d589aa3556194831a9a97179c6d94d378cb60202698c10d04c10d761ae8502851b13ec1464d1d8066306c02c81931a8134660c98d410066306c02c81991a3600bc6d9855f1a09344665b86528abf00cc60d855f0652012c6ce4d0f8066306c1a28dc49a173674684c03318360cfc6e24d078dca0c6a62ecc5d1b95340e0198c1b066637122afc03318360c8419783290abd06e612682690d7606e41454cf78bd6371a659c0350392185a01dc03b049a059a4dec0f105211aee03182690dad1a860328ce6899700f41938167137a31d2184c10d1bb5079e1de8d10823300f42598105049a1b743258166820b0f341854033825200ca073c24d0bb2017627d8290806736cc66c80e7190601740198c4f1b8a0fcc18481051a8206546e3818d099e0cc46c38d1b063a17bc2548118820b0fcc02e803f19ee35b40f884dd0996371c08286e7062a079a082c3f3063a0414192855f9b7a367425c81ec89971374198872106390c261908cd907e6320c02e83091b8e133c18e86e11c06132c6de834d1b3a1a8468344cb8612371c67b855f1ad90c261908cd907e6320c02e8ccd0dce0c5418481e787d6361a08ccccf18e9039e6e28033189e361c2f680e6820b0fcc195831c81cf336407381050d7a1aec4e48ddf03ce04646e381951a821a546d941198232346a0f3c06919ee35b413382691a82065410b8d091b8d041668d810504ce079c1348dc7061306546a041e780d233dc6b684ed0342085c68441198bb2341a082c28d049a341a073c09500d206340cd8d871a82371c03184d1061209a42f7869d1bbe099438585311b3a363c073811907e636ca019ccd91b8a023c6818033013a33dc6b68d1b03ce00d40e488731a1636746c380450256346c65480e9049a21bc0b082630d22130c7038da307920412019ccb31b3a01140958d87195203a401984cb1a06346c12681610d22381c08283c9079e368c2618dca9a0706346a08d031b65132e0228cf71ada07140e482251a3606340cd84ad1a82371c12284d10bde132a659ccf71ada00dc6858d0f0392346c0c6819b1966361a687c12b1b0e32a41e68d0f1a3606340cd8cb39a8232cc6e34d0f8966185c6ff830a9a170c946d94d098a9a372267bccf7032235022f4c4d113921c342f44cf79b8a34240958ca9033a065c6e38d871a3613442ec89bd19ed34266e2819d1b8e0cc46d94d07825632a267eccfd1b8d340e26e81290256361c66c8ca1195132ce0318269196533f667e855b1b7933f61c88cf98a92372267bc1971b0e346c2f784a909dd32be26e806703e61c92183c03b060d3226644835b085e0e5a10bc21709ce384a656ccad07e632ba360c0650d8133c62bd849e99df10fc224839899cf133c2538cda822f137417a805f02a203a401d81010182045a183c3cd060d33761ad838299a30b9c15b4cbf80c60c2265cc70b196f18943104cb3894e17bc0bf40c7894a1794277400b8016031a657c3f51a3132b665783f1196532861f9839e993f09a4399400b8cca002a644c35b0709321e1ef8cb698e3191c34f4c2b8c761b525f6c05f19112d0e268817c8e671884396cd030d291c9e2fc85670bed1c9639086208e4712fc1894439887211041cc47218dce1c7e18a817c8e3b1c7467f832319f5) (ReplayFast.packedGroup 6 0xe1c0fa81f116b90e1e224843f086e111457a81f3160d0da609c80cc83470d9c15082b303d2112409b82a9086e04e45b98ad716ea2cfc0d181cf07120bdc013815504362d1c62e81fd019a2be21b3c2a1056607a42248137086e04e41b38b7315ae1d4459f81cf03460e1c1c482f7004e05545a3816516d61a3426e80671bbe05f43c8839115f203143a041a3967e073c09b81390f6a0da41b58b6f16d20bdc013815509160c4c1a6834b03451d4656b8b7305420acc0f48449026e10dc09c81531b1e009c1c48b6906d61edc3bc80a30ea12fb65698acb15a207c40e58c5c86cf15641b346d98db201fa3dac13702721ed43db802686cf0a8415981e9026e04e41b3802715c2054c5a281c90ed62fb43da80a50e812fb65708153168a07242248437070e0e443a080d116090d9e15082b303d232a45ac8ae1089210dc17b8389173e2eb401b84dd00ce2fb45a281c909661edc30b83670d1a2edc6ef867507222c125f6cb59175a137417b8b9f006e2fb45e1819b157a036c194867297db2d645d6806709ba0bdc5cf83271a0e019c26e81390d3e2fb40be8b0503de0332654c449026e10dc09c8155004e0bdc1c4855915c22e7c5d6803719522d140c6818f157a2f0c06d8cb58682133c3394ca983921edc643c76d190702943a14add85ee2b740e687b706d62d040c7855517352b76568818f0aaa2b7262ec13702721eb43d58026989f072c56840bd88c60b3405e4c1b81520502456c415082e22b25f8c2fb08011406303850108950f4e12d83d297d3160c2c8849e83b311545f341d583b20a4c0ea4be7857e028c0a04bdb86b60e221e9c4c502e90d96215836507a508862da84790c29087611082a704390a0e2e2828297b315e412a4bd5859238120a6c47505ba16ac0a64b43844e06b428680a903ad0a0e09082828e47091c18c46fb88f20e2a04dc36101351bbe2478d00829b045430e8dd702991b1618c86a503a51ace2c4825e8ce319c410246a388f60e2a347c5b70c2919c634586b28cdf06b411381d68cbb162430946458c8e1b1a1e0c6b90d0d03d61e080f48c871a0437745e982d2097a298c3bd080106de0db848289730a9c0f2443b884e0dba1f7c0a907dd0fe62d5811504e90fbe17f814307de0db20a1c2b908ae02a407f814287df1b3433e43d9809e1c8a1cac1810431018e05380c5044a052c1fc866b0d11015e02b806300ce01945f3406380ae2fc40318be880af015c02c805b19690e4e02c833309ba0204322831c851b12cc659423b9a3a093c146407d80aa10ea019c06f1bb9000600083ef00fa33e40198c1b17b62f5c1ca8393047600a40178031005a346c6ce8ca909760f646d1423b897233e403e8db30066306c1c88dbd065e08ec29844b999f201f40008db30066306c1c88dbd065e08ec1f786550ca6380c4e486250c420c6c6a084810326063c6b68d1b1b0e32cc0178d1d0c2e059c6278dcb038a093404a8ca9008e321c6ce863d06c602ea000c23b07de01f40198c1b064212e417b8db31b8a000432a865313921894310831b199a350424083f302aa01c40c9818f19b235b468d8d87196600bc0b38c4f049a02540258ddd195100061f784b9069636f4190823b0066306c000853180fe14c406f8d6c80030fbc25c834b1b7a0c840198c1b005e346c0cc8d6d01be00022f1c4dd02f912e619080331836367401884b91ada14c61f781931a8208ec0198c1b1a0a36ca25cc0331836367401883ef064208ec03e8cf9072236f46d980df00fe19cc32a848109ba380c4e4863d1a820d8c1b3818f189e346c6c380950c2e00ec0e28ca9008e02ea11dc0330476306a1f7ccfd00f908ee02d8db2842f01c410b41f7895200bc32a86531392377c003816716860ae40d681f6845b00bc06d868f1b690016002808083ef134402c8b4303ee1b5a0fdc6af040907de11c82d3040a1ac433740ab89a217bc298407d9b8a02ac116807d1a8204946c38cd90df636ca055cd0b015637120a8c3190d4a075a055c0ab189e320c0198c1b02a2371c0f68dbd01ae343c0fd415182a202ac627807d1a8200cc60d8c83069207dc0fd80d501ae35b46de8377017207140ed8d1b005e17a400341fb82a237220fbc0ab189e08b40278c830066306c25084a9094a346c6e5825b02ea076c6b680d50001054603e8d410066306c64180550ca6377c0fb8dc709a205420fbc6530c4a02ac627807d1a8207b46de8d0f1a0502ae116804f00fa35046418033183602ac6e384d103ee321c6e584a51b8a0d242f189bf0d8a13ba0fbc07d1a8200cc60d80ab1b8e13446418321137e194c6ef805502a31b5c6c3807d1a8208b4134812519b102ae64180331836033c015807d1a8201546e28db309ba0ccc05586711b5d02ae1168dc50066306c6d9833300fa350426e82f50972320c06780910056013c07b815100aa2f545ec831306c626fc32a86530cba04046ef8625015a02ac0be86950d820c7415f81f703f608ec1f786430d45157e016833f020908b60198c1b045a36f46e283450066306c654802d00fa35046418055045a34246de422d9a3232a40198c1b1b0e00b46418055045a35b467b80cf189e3174040855f1b5933de1168d6d195234640198c1b1b0e01f46a0802d1906015403d865701e234d468d8cf71b3a352c0cc8dc69a9700cc60d802d09a2)))) (q (q (ReplayFast.packedGroup 6 0x2b8409b81391bd6033c55e819702562ef45c38b4502322c7a022c03f15c201f45e182b3026e0a8409c82f71b1e07ac0228027177a2eb41988deb0eee028c3d94045827204dc6c78b45008a013c55e8b1f03da0c3c5d6807d178600fc5708035029e058417a84cf066a016c0978b050122033c4df884b1152195407d8100825f04e409741ed827204dc6c7807d1786011455e82b3007e0a840f5816115c22eb4267833500b621cc0678b05025f03340f7820b06361c845ac403f975a01f45e180df176e0c545cf84a7027207b426a812f06c600fc05981c503b62d1401e8d5b0dba192c30b403f89aa037c5db8315173e129c014803f0c7a2af436e805b1a6d04be26780df176e0c545cf84a7027202d405c8029007e01240e28abd168a016c30b812f0d190c56025831489ab037c5db8335064e2af45cf803f062b0ddc47641ed80fa2f0c06f8bb7062a0ddc5cf832701be2edc18a8377173e0d8c03e8bc305660a8421f8445027207b455e803f01662ef409481e5166e10043da8b0683db129c267803103da18f218ac2b3054204e405a80b9009207920f6c05b0daa04be3128d5480fb2a4c06f8bb7062a07b45cf8031025e2dcc32d8b1f0d062d142598b8700761a343498625050e01f45828391175a2f3402d84d48d07037c5db81ed173e00c4341465b825e037c5db81ed173e00c415982a1008e196c0f28683831e2d6402c8bad0652341232dc139016504be06f8bb703da2e7c0188199168a2e1c32d86930d0608d406f8bb703da2e7c2598139025e02ca32dc4b30272185c01d81c5163e011c0594315975a0584570813903262d6403384dd15b6188437383150cb605f40f780cd160a26fc5494347868e2af256dc347152707dc55e434786662ef20fbc19d0ea1037e224843f0746037c1cc412f808e2c7c2af8bbc81bf04bc5b983a303ee01c45ac8bad074604bc5b981f700d22af406f8b45005e01bc59b822d967e2ef20fbc449087e04e40668211072d04be06f812f15c20e8c15982a1044607942248437027202e4059804b0705037e0978ae10746112409b8437027201240fb83a3089210fc1cc812f15c2012409c80df16e6076c05940df80d22af41168b59175a0d1c06f8d42868f2eb41958bbc845b0e8c224843f045a01c41cc422d825e2b8409c8049074610dc224813703ef363c1c188ec825f02745b48b05025e2d745b28b5900e2062c0b0412f95b62af401580dd16d22a4c0978b4516d62f0c1a38b7516b201642a5807f045a07da5bacb69160a027409c807102c22dc610580cc96d72dac5ac8b6f83261d425b5cb6516bb2b6c5ae8abc96cb2b6c55e8059005603745b2807e95b72da4582809d00d22b6c0b08211179a152c5b54b07826e04e45834b6b833a2f0a5b4c0bf074633ba5b2c6530c4a18845d64b5d868a2ef257fc47502952b6e09c80690199035e6e6885281a72bfc06b80cf01a62aca06bca9501ae2b6a57fca971596037457f4b4795ca2ae25a0c5b507fd2cfe1f9839296272cfc5898327067a2e9259fcb9117360cc45cb4b1397520c945dc4873914e212c0548872960f054c021802687b315ec30941a3896a10dc222837506960f6418885210a4612340d18c7a87a701341e94af995560c9455a4af595ea0ca419f8ba495eb2e441998b9695cb2abc1938aaa95bb2b741a0834717292b765598339155517562ea8ac695af2abc1988ab490db02a44364aa58b7e18524d5c4bf06ea020a002c02b00091f4e27e86da8f6f054c0aa81a08f6b0fcc405476d897e1db23b8c4fd1c291db61ba83128ea30a8415482ee870f161c3094369826e04e469c42af891a14920d1c58707c905860d1816116e62b5c1578b69008a2a945b8836906662daa1b4c045154a014459f802906d20592157c16115ae2dcc0d1802909560abc0e78b3f008601345528b1316e20cfc2af86dd0cb60012157c43708920bf41c4816115ae2dcc1b581a305420acc0f482af009a2c4c17e8437088a0e1c5b842af886e112417e838902c22b5c5b9836b034600a415082b303d20abc5528b3f06d612ac0b286930d0618f419f8b70855f2cfc0208b13055e09345b242af85420abc3a8428d864a2ef20b0c559034605840458abc82c315640d18161173e2b8401480db051a2f0c65a8bac851b2e7c3b88b9f051a2d143b686530c4a2eb4310818f16b10a361468693050e00143b8c32917590586570802900a201140278779168a2af458f81610edb2ef400283331759058632a89c902c22e1a3a8c25d135502b604880d10159151e0308391152d0e1e1f183cd13810da6349828700090d9e1b38051008a2a7a1b3caab00862d020d1c13702720d9c0d181531b1e1d440138369070e07342a34387886e11241c482b305522b845e6838704362d640f987d301521dc21c3c18f0a9a2f0a1b4c2a1056607a40d18139026e054c01384370892363c1c487b50eda1edc15082b303d210dc2248139026e068c6c7838902a6009c3a8815b06ce0aa456e821b06d1068e1b382a1056607a409b82a90272068c1c387790f6a0da410d8155004e2b94643854695cb1de43b687b799062b821b4c369089210fc1d045478a8e2b923bcc779189e2b821c3c1a306ce0a8415981e9089204dc154843702720e2417b802702aa086c1b4838718ba1de45f68ae08ef307240e68b44870f) (ReplayFast.packedGroup 6 0x10402780071566152c56084e50ba9013e02984c90dc20c6a003c041091a12140218ab9007e380c4e4807d000e1482022c041091a1214248848f089210fc022804f0db60e82027caaf008a2a5c0308aa7089210fc5508cef07420104246848500862ae401f84e5158e021434c8e031392001c4d58521168e01f2022caa700820da455784c900862ae43a88139019a01140f78aa100ce05f403f869915ca0c9c4e4804f06ce176454c4041808201ac560407d86ea01f2035c04300d501060218ab900822b1c266803f09fa1d4421f82a90c2a14fc0f7820d04222a8454b805f02fa1a6434d89c90cca001c04380ab13562b92055c321022e2a5a043c185155d01f6555836306fa01f401b8a94800f010c55c8751007e07140ef800680832abc043832102e22a843108043157200fc27e86e113920104055804315721d4401f89ab062a0714003c1dd152a2a7c01a80068083010c3a8803f15560d4c1da8041038a077407d4171807e13f40438321155e061429f80431572064c0b885eb154d064e0aa84fd054210fc21b82f7097e1b6c10485c10a3a085c0c7c3b50a4d06163a881ef041a0414550408780862ae456b818500862ae43a8803f010e2b142ef8235135605c2043c185010e00fc27e84bd0ace0e445578a970a8e063c3a7879b101a031431687d10a7a20420c7c49f0db61e643a68aa1018a01fa08bcadd0cfe045a0c2c04301562ae2043c5d3007e05c425f808682e32abc0218ab90ea22aac57284a718ea1c2c65b8aa11a461a8454d4087807e13f40218ab9010e05861ba80ab8ab62aca043c2a1086e0c441c3851c808700fc1508437096a2abc04384fd09be0584021832109f217c455a8613064a0cac28e8aab06ea2aca021c751007e12d40b08aa7010e066454f84df09fa2abc5b78aa100ce04dc64f873300fe188454d826703de1b8429f8043155605c427c80ab0b6a02ec091417185ee112409b843f09ee0d2c5598399156a11f403785ed024620ac2df849e82c32b1c5578b6f154213740338aa7010a1a7c372831f07e22ad2043c449087e0e841cb8b6f15422abc01f813902c20334006806f010e2a6c5558ab5154e0c9464f4161889210fc1cb8aaf16de2a84033803f0ea207bc03f822f03462be2097c5f10805045e06986df1529010e01e8e031392356c06f8363038a010a082c06700fd0406033870281f72a7c06fc03d0966185a05dc01b0e1d02ae21f82a906e1021e1a5876c810710fc1548e1480ff1374392403b896600ea03ec4a70c7901d6242808280e7043c096406b8a922ae2022c13916e1010e25a852080830a8421b85230a4212f4309403f807e037c5db806b157a2eb41a78bc3177a010c5cf8045168a12cc19080411c061c3463a85ef170d010601f80df176e01ac55e8bad069e2f0c5de8043173e01145a284b3007a0c8409b830b020a0f2458f8041021e09145c385ef099501ae5de8bad00b6010c5cf8045168a00f401f8321010200fc03b804306aa2eb45cf8045168a12cc01e8321054210dc32a86531c061894109830b09b62f441e48bd7096e159c2f8806a808b010c5cf803f0642037c5db804517860d3c55e8bad0062016c0c780811a222d62035ce050b29011601f8045011e2af2022c04300ee13b41aa803e8087037c5db8043062a2b82021c0df176e00fc1a68abd00562eb402d834b1786133c19085e6807f00fc021806b160a01a4022406b808600fc0398b3700d60112039c03f010e044405f807300ea00fa039c043007e01b4022c3471759010e01f807d175a0bd40398b3700e22c140228abd00862e7c02980df176e0c54570802b019e26fc048885f0e9619540c281010226227203ec045157a010c5cf803f01be2edc5ac807d160a01bc18a8bad166e2b84015822c80fb2d640228abd00862e7c06f8bb7175a137418a8ae10056033c3394045807e014c21f844500d201b40358b0516b22eb459b8bbd080213741f986c112e222ac37380c50e3d010e01f807d00da2af4018804516e601c458280d5175a010c029800d05660a8409c807f0caa380c4e480ab0902133c31e8bc306c6063c5a281e50c2e02ec3bc40ab807e01f45d68071160a010c0228b7300da356455e407d808a010c01f807d157a00c45b98b59157a2eb45de805309ba2cfc59b806f160a035436c86e880fb2d640228b73008600fc159843f05521114034806b160a08645d68b37177a10040f883f314090116021803f087e11140228abd00d201b40358b0516b22eb459b8bbd080213741f986c111561b8408b812b163d011601f804516b200c402180530102194c3128bbd007e01cc59b8bad0d82133c0c98bc2808b00c4021803f00a62ef45c380810caa194c1438e031bbe18943888bad042602140558bd117ae2f0c27085670be21c5a021c28d175900fe03e8bc3008a2e7c0f6803f15c201f45e18161008a2e7c07d812f160a0244253803705e610dc224838905660a840218abd019e21cc425874b03d601340b88b1f112203fc07c830b00aa30aa021c0fb008a2e7c21b8449007e0e2457082b3054211140208043177a0f8c58f81eb079a245452980a9137504be09c812e81f701145cf803f02c201f45e1813901f604be0668bad0416133c1938b5900ce04ba07dc045173e01f45e18b0501f607b61938bac81f701145cf803f02c2)) (q (ReplayFast.packedGroup 6 0x1efc035456581de1f643ee806a88af115c31044bf81460afc09a86770d4a159425f458d81460afc09a825f04c2056c3bb85648b070a0c2d844b58506107611281ad01461be21b3c63313b508461088367083a12d42c1879d0f3e10ea2c1c2e3035a08942c982c5018a15142c1877f0f0610ea2c1c6a50cee0afc051844903ae15fe28282148a8b0b646ec86ad0296081423485e2896b0d9c20e85930b121d3436c84b5018a06b411282bf014615fc53d845b030a1c1c33b867d0d5a1aa4102854503ad15fe1a786850cf206143168a76896b24ec256c62d126d112615f8185069910762c487d90fba107421dc6e70d451076513862d14550d9e2c885830b261624162813511e61f0c3df894d1346276c4e780c505b2116c114862d13be0b8c1b3814b0d0a1a2433c86b108f60b8c70a81df0a52085410282930b850d9e23486e71c2908462b88135087608a422b82e3096a06b410889930b7611241f384ac842304d42b8843b035a115c11480c505b20d9c49c874b057e0bcc6ec826f06162924540823d04210bce15f86670cee1a94071818517ce014c33783a3076229e42268a6d0a0a0bcc52b436785b203140d6822906ce08f410887b3083a18cc34489370d6216dc0bb81fe86cf0b0416c81ad045215c43d9891104de142c3198729126e18342c78366896b115c09a89dd05c604d43df87c30c66276c2c6857f00d5040e081808088af04d4114874d0f3212d436e8939151a264c2df874b057e031422b46dd8f3208a436e87b3835a028c14186f98cfa1aa437c479993ba1de631489de8eef0f9c0e847718c3a16742fb443b945223fc4d1843b08be0b0c28586c98d021b223b6c2e305dd18863108a288e9b0b6416d89948e97277405189388b77253405188e0896b199c6ec84b50b762a3225ac6690cf2199c6ec8449069e12d2392c67d0d520752390c0a318391c7e2d18717877205f6239817c8dcf14cc37347159b9e0392387cb4f001a2462386c2e105dd12e625c82ee80970c5c6ab804b03c51c0e170823105dd1ba6273853e862b11ec70a86150a660c52373c53917d11b8616585910a2e184236fc62d144d1b664ca86d18c5a2642341c52f11fd04f6052813c826b1a0c170813489c728ac3138a26826b1a0c16f82a7054a0b2c36886d902d237bc09a81e509c6097236ec6291275138e25e81690dba144c1be8381025606a41a884e31c2613e42bf80ba8dbb1c5400a8e130256138c0d44371878616bc2bf83708db31b4434182a5059605a40cf86d582560972368c2eb0d0513a627485f68d931cbc30646a18252067a341c23505960bba33fc42f08660e8233ac35b0741025e04b8b4f03d119ce11b866c8ccb11dc1cb465b8a521a8a035c47b015601ac70a46598c5220da325c633144d18863148a2a8bff18a452545e98b1a179e27a85f88b6f08f42db82808bc714a470a44b789ca1bbc2e444a9818a0d3c29784a90d110686062830b02962a0423484b680db06a40d0806d1611171621c840081e7171407945df8a5e19c22eaca27069e26422e1c05317ce27122e0c94d030a26022dfcdd90b770d3c4c945b1830a29e22b3c59d0a5218722abc5b718f2184a22bc6a501c6155c337442984c6098426082a50ee214821b2c3ab14c90d764ea847306b907060e0836480ff0eac22b807e84df3764062826f0852052a0b6c16d04c5159607b810d027e04ec22d80a3139d14ae0da852b0409156e50380c512e5151e091812c89ab13dc2fc44cb886211041c444bf83a2056c13144b78b6a1852137c1331bb21ab41378318869f11d41a744b593be0a0c49d44b38b6e376a256c6f91299074e28581ad03a512a63588206883b107447f448f91c2031447f417382e61634131447d9be21a2222cc5050c1911264a6828311c110ee4d1828311fd0f6e1ed89b8884305a40d0441d91c20c2c4974273883a117c0a588e083f30a5c0fc827287e70b640a5430b818a0b6418543e78d5219f21edc28312210f3647f8053141d0e561b4849f035a1f721a3c461068d0d764dc89d506ba25321c1c2ad053e097a1b9c08f03510dc611f856e86d31efc3e1849e81df08fc2bf80ee86cf1164494436586be140a137c1ff04de051218ac5c306290d7608a814886a708fc15b434f818a052a1a6c92900a6297a1a5ca27018a26421a3c30d07050c6e18683e6862b170424f4311837a0d7203cc5b700f10c2e239814a85eb0ed41ed42f3861a3372159c11508e60522146c10d07cd0a0e22f8be6845f16c42dd849e845b023c0b481a880c70b64031421988420d92109c32719cd08461738282826b0b2c2f4405f80be19d2075c13501d508362ff86c8841717fc2b241f1857e068a08bc2cd022d03ee16180fa815711ec05541ed80ce178a0f5c0650da10116260804483c3014425641df85c60e2c65186148347117460d41938302318a0c2c45b17cd014e22e805282fb0dcc0a4417184561c1a0b0c2e50729045e2c4861081f7117c0a040ab8a7216cc30f40878756038a03fc0e30cce19a46ec86cb0876052a038c071161101f628d821480d714cc24f4053814a0502027c5b30cb1011602481e102e9010e230804186b6079a003c043157201042648aaf008a014c56b800719b6010c55c803f008212342428751094e12a45558a9f03ba0584290400780862ae40228ad7155e) (q (ReplayFast.packedGroup 6 0x2f9c50b844d1456184c2c3862d069501d6051895b14560b7416486770cfa19ec6ec86a90d6e051c316813502f202e4507850d00ea30fa0bcc2bf08ca085430985050ae2161c0eb8a17052e03fc12a41478cee37644ad8a2b05ba028c0a380b9141e0eac3168549187604d461e84f7076d051e2328a2b0cf61adc33e86a90cee37644ad82dd01460afc10a86130a0a15c40eb829704aa03fc50b85870c5a04d2070c0a305ba11d415f814b0d0a1a2433c866b030a0f3407080e3142e01dc1d183b1140e0c341a840a1813e028416482e308f6385430a85290a7214cc0bc814705b21e743cf8209089a11940b883ab12f105e6062879d0f3e0824232846312f214340e940a1835a028c3a680a10cd21a140bc8995018a0c2c09e814701c62a0c537852907460d6c3324179835a1d34050868501460afc04f82c9069e05e42e084630c5a184c2c3813482f30b2433e86a903ae1414286821512f1051e0d681fb0143028c33c80a108462f9a09dc2b9048d03f633783e7034503e6282850d042a283a079c5050a1a085451b40a1857e04c433c86a70cda04ec12581d0813f027c4ee899312721d2c0508a291c322a344ee80a1145203cc524802f147e08e416e84750bfa08cc17082bf026220c4416862d15120bbc14f82a10546051c34286870cf219b435c864d00a6160c5f3813b035e29b420f80f901fa010c54081150b560fec13b816180ce31c40f6414785ba11d4419882f0baa0acc0a480bf1502044410f85290a7614dc0a3859d0b5e187424f873509ea19e42fc858b0b05051e23b85f7080613d41e1858c81e70b7423a823305c206040a3868b0e6e0bbc14e829f0502159c10d40a184560afc0d680c505b20bcc6ec86ad04de0c2c2ea814b040a29245408a8d08d214a416f80f2813f0284373809e82a313dc0d3414784660b7423a85d5029202fc088819302c1027e479822b0a1600bc48582bd11c204cc3c0877d0bf623fc24781ad05b21b740a38911047209bc14c866d0d8a0544394868b0d5e057c0ae809f04e6051429581ff0c1a044c25f414788f603ac13c40a18142051c2b240a1828e06844d1879904520d9c171894d018a00bc4d889b904720b543e087bd0586117c09885fb0cb608841ae89d50d0a1a2434586790e5619b435880fb1bca06cc0da8203014203e40bd81790c8e082c2bb85730d8d082e30685070d8e169c1dd820a8343051c3cc82e506cd051e0a3827b1c320a0c25a81a085070b8c14186771bb208841ed84b5143e0acc4ad427b8dba09ec310823305c20bbc15082a30cba17fc20e80a30781107614186771bb20acc156865d047219ec35b80a305861a3c3148a7b0456010c05c8c32855b18a45414147883a051a0c9c2ad0325107617284b51c320682172c2e70965051e14186770dba09ec31082e51bb208cc177829d053e064c0b08111017e051c2ea847302422a0a0e3c1c70631091e33b867d06321aa41234177850205dc1004247852e091c0e843db93fa244420e83da897f15cc25f43c18a1608ac322824f07811be63138a3c8dcf18a470c893a840f11d43b84203840e0a5410146d983d206ac33646c9824211dc665468f81fe2f62339c58b0bf119c615d845b01fe04fa159c2d50565198e27085d08783028c141860b0e4909d608a847304ea0f040a4465d805e18a4520464b8b16127a322c45f05861b2407d463b803e004405a45e785f60bdc1f045e38042004c05945df88ea0b740a445d585ba2bfa2e2c50b007d170e1d580a701c9159670c8778805f00bc11985648b7f11dc2e241bf861a090a04dc1bf013516ee6a48ce3039e30ca2dbc4c10a3d16c62d5861c8b1b14dc29d849e8acb00bc271c2c50e19115e49b862712750d4e302835284c7011c024826288930b3432e442988c231b21e2c3c511e602944e243c58146315a160c3c5089501fe286807e84bf130412f407f814e01fa108c52f179d04f60538086826b175454540ef89c628a2075c2e70d1d024e0628092819309ec4c940938bbe0d3a02ac5290ce100be01788ff026a23cc11280ef059a084405e86110c2624a4282842f08ca24840538093071613f4290816f04be08f448882d300a9024e01780ef04220b343098465124204d447980a70c22141405e892911fe089449d82db00ab01544704075988213f403a853e805f04d4017822901de0b3410880bd0c22184c282842f089a11940e989c50756029404989df085203dc09e867d0cd6038c062894c8127029409a80bd139e0b6c4a68055818a01fa017c135134608ac05182bf0fb61f5c07782cd0422091405e86110c26285c282844d08ca061450786770cfa0eac33586a90d9a05c41b780e506da075c0ea842b012601540178303052e056c131825f01ee08f44fe81670d1a198c31d80c9022603aa0e9c2bf014608940d6844902db0f9c0eb40ef88ae03bc47f813511e6089449c821111c2123c23d82d902660b8c16285fb058206b42a2838b0d4a14a40e9820502b61abc339825e821304240b644bf82f605e432240ef81de0684114845705c608442b281ad097e1ecc4c980c50a89159609a836713b90da623d8e150a6614e41b441a18c9628a2077c2c50262084409a845705c603bc17782230bce15942d882bf035a163425f8237047a068416982d912dd06866ec83190bf606844c945b18f86) (ReplayFast.packedGroup 6 0x8cc4448895046a21e415c852f035a2194099847505be03cc0c982c902ee22e4338885081e70b6c2fe86770cf203cc18c41938012061e4668629119505e611c80ee82bf0b8c6ed40bb898a165a00ec0750176127a00bc01d002e033205dc0bb004203320aec5170b0a18420adc2d504e9053623183e0828b163c69840c985ae032209ec2db069d04be164809282270b240bb410384e2052207dc5af07860ffa079c7350d5e18742ce815e81df06b415c866c81cb0af430640c389e617da060c477074101fe0b5807e81630b3c1ec4075803e00640664009801201d4043c2c7046a1db203fc0b103c50026004807500fb0b1c07c4009801228ac4ca80c5127600bc52082bb00fa29bc05280530cfa19ac020c229010d002600484ad00121b7c004804100ea03043a6834f0d0a19e40bd807f0c5a29aa060c0090da101f6020817b00e900260208075001223fc3a688e1059e08d4049807d1222248447f834f0d161cdc23a8683045212a41d582070c3a13dc13583b71a89002603a8041005e00244b389ed05b20d3c3428679005e0b3c03e8a3700ff014c149822900fd002603a80410012256c16e82bb026217f403a82cf038a08d4049807d02ee27f450783cd142e08e422e80a50cee19f433d865101fe0a6433586cd0d6e27f46ec82b3143e0b7423a8149022604442ea80c3018202fc398823902ee285c50787db0fae0eac07780e50aa2156430e836f06da16a42d28359060606da077c07701de14141b682ff060a040a077c47717aa18440ad8431025d00263a682cf046a024c03e817701de19dc6ec834f001103be15d867106990026167817700fa1d3415d802f12de25e44c082290a5e08e40528053075603fc33b867d0cf61cc433586b701c6039405f80770192262423b818709ee00241db81930ab5032623885b0808301d402080c905d22a32064c0ef019200bc37c8a3e819304f43a6813105760ba45448993058e08d423a834f0d0a1a1c34586b90e6e03240498a48819317f411c82890b4219b40fc861c808301d40648a8d127628ac4ca82350e9a05742ff8145046a03ec04e8751005e290415d805314de19c453d846108be379407b82c71456265417782a7055607a428280410d0a1cac306857106b6079c1f285f501e617e2020c461061601045414145805e290411480c50cee19f433d86811bb21ab433586b70e5e0c2c0a28a83029a29bc0528086829b0b1c11c845f05760bbc15482ab008629ec2bc868f0c1a09a42a18202819300bc064865d147d032603a862102ba0324314893881930aec0a6874d01920d3c342867900a618a4536414d846a0b1c17782ab055206843a680c9069e1a2c39b82290ce206943a680c9069e1a1423a85fd029a05e452484a90a5e09ac30e41798e560aec22f8de502f2094422c414d808605320d2c62914f105363a680c9069e1a1c35c80c5034a2924540852f029906962ff82ad04720fe20d0c74d0cee37641a780c883270bfc6a64187859e01f40ad81a70352144402286e9186d056e0bb8e050c2210cc2b8858504ae056c0d2839907420edc2738e1306aa003418b417b859e01f20bcc131057a19e407d8de5013a092436c417788c60e1a0afc297046e05da0aec2c7046a024a0a3c4850a7d04f622b89388277027c02740f389e60efc2e8409f88ca03ca03ac075013e04d616480f985c2380203ac09f00ea268c4a680c5045204ec47980f9026a277a09dc02f136223cc15d83c5138a014c1d58dd0826b0b8c164802f1362119410a86130a2a04d434286790ce2273c2c08368826b0b64062830b029627542348aa506d103e64d182d9005e26c415d834f0d0a19e40298671138a273c232862d13b6161c164861281e714542c285688143119410a86130a1e1454678409385be0bba03ac09f059208ac03a878311c21dfc47f848f035a01fc49d82e30a8a11ec3338e150c2a04f429c853312421194104407581460afc04f82c9005e01d44b389ed018a06b403f8a4105c6151407986a50cdd01fe16c809280eb0afc04f82c901421f643ee807500fe0b8c07c867d030a2f9c1e68a17089a085430985150b0211ec0ef40f981f21f743ec80a3057e180433586a90c9e075c0d5847b1c2a185429485390a66082421b846508c60adc5078a170ad60eac09e83ef072a3824503834b01c3161426a407f813e0b24515807f030a2f9c50b844d0c26161c36f407f814604c451585fd12b60b7409d81b1052e19f436686a90cd619dc04f80e1018603043ed87d7059203e40ea815b02be0574127807f141e11741d585c306de0db4215862d08ea0b7433b8dd9029204d438981470cfa193c33b87310c3a158c266834109dd051e296861b041a120a09ac6c30c92044c147407f94561b7c16482150a2a143c232861312b628ac23a82dd1bb2052408887310fb215ec1ca807f0c3a167413689fd030e0a1203fc4f30a9e039403b84e9034901d605087dd0fb2256c05182bf013e0b2403a82e300fe0a5416a89fd01f2075c3558651079a085428a831480ff1f743ec895b01460afc23d8e150c2a14a429c85330b3a0824226846508c62f9c5078a170cee19f433d850d075603fc03f86f10d521b3432786b706de075c2b1836d0186109c215829704aa15d41e5834b042608841fb8a1e80eb02844ad809f059228ac0708075030a))))) (q (q (q (ReplayFast.packedGroup 6 0x6645b3805709be019202bcb671696015c032ccaf1715015e30386030a7e07bc082400580ca00145a58b2d05a62aa40cc8b8500ae01645be8c5316fa0b4c5548199170a015c26886050c02031c5c6807b02d2077405d8b890ba63392063c6eb170101ee5be83d3162e00b459f8b8080af0d245c0400580ca0664169805703e600145ab805903121a7c143807b173a00c414f808080f706645ab81890d3e0a1c2ce82bd00f6078412284670bba2eea03dc19916ae01640ed8adf005601ec06780dd16062ed41c884ea800b015c03281f30bb61334042800516b62c9c25180c709de1c2c31281eb16a1031e19a8b50810b181c30080c6800b01640428ddf0e161a7c14385db099a119c122821b0e0a02040028ce5094200a40ba81dd03b62b8a10dc349066a2e9a0f9c19905a62aec5518a9d15621b4c1988ab682ff181c3008541157e031e0ee85b680af01940cc82b1055609fc16980c7057a0bcc02b86050c0609940f98abb15462b2455682690b92129c2e9817e83e7099410d81f284cb18143018b3516762cc459782af0ba217241f685d3063a333c14c421b84d2086c1f58cbf1755086e30286030d3a1a7c1328287195602041f680310ba22e8a0f9c6050c062d5c5a88b63169a172425380310ba61c22063c2d300ae01940cc84c903e62d5c5518b2716a20cd4063821b0ca5031e19a800501022b5401681db16220f4c5b080c70e16086e31286c116a907ce26482d300ae01940cc81f309ca2f2c5648b3b17660cd465f869f1bbe0a1c38580050102031c576802d17be076c1e98b2283e70b4c02b806503320ac4155827f09d607cc134821a83e710f4221840103e509b61a48ba683e7132436b869d01e207ca10dcb350a922ce20f9c6030b96174c147406585620aac13f82d3056a10f430086030886054c0d384bb05d20c0c26484f309be086c2048065171e2d8c5bb8b3b17ba09a40f989ff1402189c501406580ae0aac158827f04e2019415a82ab0436180c5b68b51176209ac0f982dc80cb0ad4155821b0c0601945938b5f04da0fd416e852f148d0196301808504d61a7c372806516720b740f98b2885bb27fc4fd859f140509c615a82ab04360ac413f8b6716962cb45be8b8b04e20fd416e430382a60ac4155827f05a6069c25d82e90c0e181415e849f05620aac13f82f3060613dc18f8aa916962cb45c08b7d060a2dea18fc43d0886102418f8b2716a22d545b183f104da1fe218fc2f3087a110c204831f16762ccc26c8b30863f180c13488070ff21ffc2cf8ac917662e8c5e0830580622cfa181c43d0886102415882ab04fe180c3fb880b102216ac5c78b6304d22cea179c2f3156e2e9c1948b9885e70bcc556833317250bce192833f15610ba63038605087a180c27085d117e2127a16bcb4b17160b5c29a42dd83e627ea16dc2db064e0cc45cc42db974e0cf45c942d796fa019c5a542d3832e0b0e15182ab05dd0af6303860502a60bdc263849e855f133c2688b50855b17ac14c429f97562e741948aba853b137402f8de101bd0a66253832718e90a5e26884ee80cb01941fa831e852b0b8c30a428584d21faa141c035039202b413d866109021a4c659427b80be02b432f869a84f3137437b42779aea0c946b84275807a34720b3c4fb02cd09ce1d683b3114d09be16384b884c7304c3058c1684af1bcc23f425585921842125c23d1a61057622a815d03ff18e4429415d88aa113c426811303fd04fe15d813e81970b3c0ae409b8196026a0e0c5370381092648f840b1239091e16a82dd140504860908406846f087c405840b1011087e20884151039083e236846f08d6263a106cd4d17e60ca46a8420b88da11bc4354207818a0fca102c4770801080e50d840b144508064c6840b130903566ae80d518f907e60a981f883ff114c22a885483f7115438341d583aa36541948da683f3055c0f241df83aa2ff41938c0683ab0cd41a08d8a83a7098c2e741d188aa1144227891c836f06dc209841712fd06de4c1840b1315068e21781a2836b054c1ee41ab82a606aa0c3cd691a3e32ec64881871a8d06ce24282ae8363114c22a84511249003e007800d019906be2298455089e24aa0d5c155033d06a62b68148834b180c11e8cd081b322b445d84191151035606a80d9181d068e219839680d301bc034812c834305a40cf41939a3e09a465d418789ae0e7a09dc671020735e415940fd8afa192a055c0ab08f603f4287820e81fb028409d829b0c2903ce054850d01f90396079847b071614e42998e190012222408188a1112a0b8c30a88650eb61d644288e11057621e40d6822701ca232c164820908ca118c45988b9015214340b6814281cb089c0d682bb02660b4c11c85fb08be142c18c86c50cee1ca407282531bc9040e44a82e30c2a0f5c07588c111922144708887902060aec3ad875905920824226846508c622cc45c81a30aea03fc3218de8820718cc46540f3820603cc00488cd112a18a446582c905de0b84444852f10ca21440c9847511420b5c0bb88b90ce219dc6ec87310566052430e88c102221674202410381e6002404982c9030d03ce00488cd10ca11d4099823510f208cc44481ad05b614bc44a82b90bfa088c07988a104720a64367866d0d161ce4357861d02060802079c009119a03cc0c9c62d119103ce1118009119a) (ReplayFast.packedGroup 6 0x1624063805d183211ec1c68101182a0bfc30d881a80bb0be417d846508961224009817b02ea2fbc2e9817f17ca093402e803a82ff30646038125080a2fac23d83f503c1041602c80ed064212442448325067a302427c85f1020a161c0bf818a820b0164248832101da0c9419e8c09091213e42f88105033206ce318863710820374413419985f6209441983ff0c5211e441b41058822031a02cc0ed092e122408283ed03320c94208818b00b2053440a851d106614246054199833206cc02c881f03d618dc41041eb85ee020417982f905f60776232844b08f604020d9c321076e02120a6c2f705f605320ccc1b3182e03b41e88be506020f24190848909220bdc0ef8c1109f204141f680250026043c2e98491093617d42e8826703ba066412c809283bb2fdc60b823b17dd06ce60b80ed07a22f941e483210912124417b81df182213e4042808105e6051c0d9847b1bda0de41bd8c1304c61e2c5f08763014615643e4823517e906ce244849106420bdc0ef8c1109f203b424b851d0365051e0128013021e112423283b6820b03b417b82f3020a02040a381dd104a207417f881303d6062623d8ded08ca06220f5c82503c318c441441dd85f63214076810505ee077c608814700b60c84244849109f216d406386310c6e21040edc2c908ca184a02dc48909220c8427c847700b6040417f881503a718c440d41018202207a0d9cc170912009400982630366045c308810f09a62f945f783d104a61fb20d9c82105fe20620a3c48909220c8408282f703be304427c849705f601641f0842f08c61474609814700b6098c0d9410581da125c24482f705f60c94082818b00b20f84231851d028e302a082c48909220c840768325067a302427c8c0d092e0bdc17d810500b20f84217846300b61474605860b036720cc3188840820b03b4192848909220c8419e8c0909f20f2c082881e8317087c412840d103d03b6244849106420bdc5fe8bf906622ffc27c80ed0be2300c1f8817f104a087c08981898c6e209a0bfc2fb190903b617b8bfd180203b42068415079e20945f1847705f6049420041479026142441340ed8912124419082f717fa2fe41988bff09f203b440f821f020b11dc02d81018c62208a076c32105ee2ff40248059076d037623d805a818f00243ad40bb814a206a042c2f7010a2ff46038323181d021617b8085065e0cec6c5408585ee36441948d9e81030bdc57a8ab480cb0ecc3b1404d85ee0132024c04905ee01945fc832b17f5019619b83251809012619f804880b70bec5a0405988c2179a02bc2f700a313dc0478354809b2e645cb8dec80930bdc1a283331b1100c66b583f5197500b6242848d0a4100ae27e81470a3900a62dc83fe800b00140c582c2800b0b4c0028057005a016c02881a716ae00a42fb8bab005600c45ce82bd09ca2f1c03281530c0e0bdc5d585b9045e01640248101160601bc0768122809335f458e403180ca0b4c17e8031053e01245dd8d330caa380c0268bc5095602042af83d316390136303860103ba14941e98363060e2c72024c2d305fa0a7c0248085178901265e484af00ca0a8c15880810092049413040498a0a2f2417e8447086a110c0ba804d00922c741f48adf071209441e8836b14690206018805903b62b7c1b586bf0c79019602c82d30c0a180c24284c7173a00c45d5829f09ba019436b82670ba20fb41c98bba80cb00c4646402980a200b401482bd16ae0b4c5d5829f0102181430185c70b920fb413380648053016c016805116ae0b4c0d38603010213945d58bc70052172c133873300570ccc5dd402987da2eec1998393020200a40158b0315be076c6334081805a01445ab805705560ac41408bcb04d6175c3008603149e18a4526407b85460bba032c72d04f1016e01682d3157601460cc82c2805b015c169802d00a22a8c5568ab1055a0c9c0338c5280a300b416984ed034e0144032805b04260cd4267807b066a016c6294065805a01945c9407b99ca02145d0406580a20d04253803116a20a5c388828700ca2e9a028c5eb00ad00b616984ed034e015c03d80bb005a01442f785e5177d014602b82d309da069c03d80bb005a014404084a3094a02145e9408180561c22016c02d07be0202028c2d309da069c02882bd0c02128c2528ae917a6076c1c081b280a3015c16984ed034e01ec05d802d00a20cd465c829680a30cd415e8b5500a200ac56a81db03c20f4c5b086eb0e16189426d8b6309ca2d7c37a854b15ee2d4c1bb81d280a3041438481dd094a0f4c5b0402d80a22d5458885ef005a02140824051866a016c15e80511a0a0cd40168b1b1632136459184e50a962c82028c335057a014406e802d018e2c6c0ed837709b2173c5918af109ca04045904081866a016c263805109da0b4c3028601062e15742ca859b06ae174c122825b06ee031c04089bd0cad04165ad84a30e11037619a8d0c818f00ac0168ace817701ec16984ed034e015c55182d3057a2adc19884d9159213940bf8ac280f70b4c558805705a613b40d382bd010a2d445d78059094615045d884e5176609b43824065869234ca02bcb7d00ae2dec15e82d3155201945c2819909c2137c5b38b8f05ae1a7c37284db1701019616984ed00ca069a02bc2d300ae069c5c28065810a154c5c4405785a62aa45be83291696)) (q (ReplayFast.packedGroup 6 0x14c3b140ad8f1619c43f84091822a1c5a042c455089e1dea005c47b00360be4010800a80f30214405879b10121d3c235844f08fe1bf46ec82b306161fdc03c87d0810b0ecc1d6874e80cf0e9c13940618d9a1c0202fc6a104fd01762b6847e80b318e43af404d8c721f82024c6710c860f5201ec1491af219c201dc2e3044100e62328448806f08e414485a302b500d616f827e806318dc06340258b1e0a32005ce190c7d001629f82108007166c2fc4001800200140c58003004a0c8417b82fb0256090c1db400585f6040410240038002000c0028325067a0cdc6d040038002009417b800b064a0cdc0cd8195000634b413b8337064a04a409585ed198e326c134803b09f60a3a005c2f7001600940cd81950006349c6b7803105ee04a40958cc103723252018c2f7001600940ca8d270336000c17b84811ade04a40958cc1192a09a401c824d02ce0a2a005c001004a0bdc19581951a52137400082f70656009413b81951a5204a40958cc31942325a002c2f7000a36341a18d88800b0cc41958d928003017417b8025000201240028d91033a158402c400585ee01740008025009200140cd8003033a0164190849109120c8c27c85d3032a34ec01e800b044e07b434c869d139203c468e8db90be236ec135828e8017037c3468ddf07d604a466940059ae60c8c6bf400180ba009417b80050016066c0ca8037000235cc6928d8319e600d401880670d1a31ac6ef85350109000601b855900c2017402f8067009a002c0028321012217c434b80008123124424484f880c3002c19084910912018202fc037004a002c0ca819b000a0c84248848905ee34ac66f8d3f006a1a44078805f00c3174c27c405f8336065466f8291049a04ac645404d806e00940058195000a01342ac8d3e809b00dc012800b000a017c34c804c80bf066c17b89c90122018402f84b1039600d40b1824f1ae502462ac8d1480bf365c13a8d82809b002c1908491091213e402e84dd006e017c03385350ba60134635808587223612026c05d09ba00dc02f80670a6a0094005819b000a0bdc1f5804d18be0e4468b404d809a0a4435e89c900c212c468e8163007a072c6cb40619b3600d46e1404d849a093c653812719ad00de012800b032a067402e8d471a3e00dc3468ddf0d2a04a40c9403785ee0094005819d1a9e066c67480051ace037c0b281c50bc630d201ac1cb01bd00c60e5829c8017002c02e800505ee0c9c2a98d968017039c17b8b13000a01740128d951b7e12ac0058d65032e06446c08d131a7a00f426e80310c2e1a346ef86bb02523352018c01305f20bec01081c5039e312405b837b08960e342a18dc0801700142ac8dbe800b0c84002837d076d001608280eb06f20d8c042802505f20bdc17d80050896002c1c68dc1189606740cd81951ad2345c018838f190100c601a81c9015a1984349861701be120413d8d2a80170be4075837905f602140128105000a112c1b1805d05e2013423d8477071e00c46248c7f006e0184048810119aa04ac65280e9025e359406881f50e76002a097c05d004a0bc40cb81911a2634f40a781fd02c10406094802480630094294805d033a066c0ca821d0102146c248849b025204ac018812f0ba100c60188101195a04d40e487ad04521d0a09acc4d07ea3092080c75704561eea018c031030d001624b84890c020a8c15a80051776147c0ce81e2809b009417b8d95188a01340ce819b032a353c67d8d2b05060402082c0eb06f2017401282f7064e01340828d4f032e06446b98cfb1a560e346cc838f18de07f40f68699139217640958c98820b0de402e8327009a0bdc2a6838d1b3104061c78c6e81d70c841db40e785ee0b6c5dd4085804a0bdc0fb8b1280bb009402e8d2f1aee063467f81951b4e17ac073808480bb35dc02e802519fe0bdc6c581290256332464e82690076093427d828a810b04ac64e405d8642009417b8d8b0336369c19c8d9f032e354c5d38ba5076e15342aa8dab1b520e341bc8dec80b335741918d4e80070bdc38e8002809301246c883271b6d012619683231b29009619082f705e6012402c8af5010a03ac06381050912124427c805d00b6040409a80ed059203e402d80250036004c01083b7019a119433a861308ee151c2c4810e826b113c02e82c901f20e8c24b82f905f6008409782df046a0edc0e18465056e112c11e846908fe1bfc33c863102471fd43c780ff027d041624482f700b20214248832109f20b94082848905ee01640428491064213e406e80c70092009400d86370246200c02d81470259041624482f700b20214248832109f203740638af500920bcc012801b04ce048c082813503120eda09ac1150c6e1e941db847b08ca37b2082c0eb00b20bdc6648329198903b624b8491010204d429f40eb80b20bdc04283210912124427c8af500920bcc0638411082a0be417d83b70366016c0ee408583aa0ccc1a4833f1b19016e2c3814c8093012404240598642124424482f700b204140ef8c1109f217c402d815f0103017432c883280bb18c431b884080b7041417b81df182201642448491064213e45fb85f1010203b417980250036004c2c38589018e017402d817502fe03ac087854682ff040417f81d282eb0414042832105ee0bcc0768081091212440ef8c1109f201642f88bf70b0e) (q (ReplayFast.packedGroup 6 0x56430182e3056d01d60ac81530d65001e300800700ea08d409740cd814a01ea03ac2eb0202033201ac22900f5001e008801f0166033411980cd05d618041648df50246088c04a848b02aa0044003812b0252067404780e3006a01d406785d30226368c31183a301a603b407987af0ee603c40fd40ed96922c545c18b7903062dfa069c77501461ec2067c63901d901d603a815315b22b2c07e80f0800f01d416482150a0a1194309800701a606d41ba83b50926122c008802302a613e42e981130b1217c40878127019e2c045798afd15de2bec19f8118824f05540a98ad915a62bac07e84668247180424c848b00320b241758df5086e14845ea406388de018a077c2bb00a5038e0ac81530d6903360ab81530592078c00c407b81a2031423e40778772012202fc11501c500660d5801902a6017c14d81590da9006600c805f05c618a431b88348033017c00c82e10f261e443ca81ad05720b7c3cb82d104720b8c3d385fd0e7e1e743b481310836076200cc05f05c20b7c17181550032054c00f80770fe61f2c40287e7035603343b280c5044a31646308c6504d23154126812718a101de02f82e10032007c066813305be0b4409a807b029a051c03b813d0eba18bc3ac4077847217f434280ef00ed01ee099813500be0b8400c801f019a0b7c00880b3029a01ec3d8874902461dd20a6c011003e02cc3d787470ee6048e11280c50e4101ee2fe813300be0b4411c807b0d0a04f43b087410226048c3a9407b80be0b7c168814d01de044c03d413580be0b8400f85fd05be0b44008802302a61eac3f187cd0f9e1d1415c823902b6044c3ea810f0ede02cc0c280a301fe04d20adc2e10fbe18bc3ec414d90021f1c0bc87ee828f1ff431787fa826b19dc60f81c71841048e11c8133057217f40d680ef06321a1433b813d0ce21cf203dc05f05c20b8c3e587af0f221eac3dc876b0ce219dc6ec813d0e8101de3e2862f0f7d017e03d815702b2017c164812280bf053c09a82c5035601dc02f814d028e1edc27b850b0f121d84417880f014607641d7822b0e29051e245849d02a6165c0a3816102c6072c0ad8c2882c714140a9815b0b7505860a981cf039a338c0adc60b0bc220e20a3c147039e0734676414d8022007c0594147985e072c61c413582ae0564091405f80be1d8431b875880bf1d446fa81ab028e004400f80b3058a05540ac8153029a04a4095805f02b630b46188c3f184e04d4611415b82aa054c0a781c90146338467a8cb104d21dd20a7c7c70c6e1efa0a6c4990916147a0a3c4990916147c162815302aa067c6a48d2119d60564095812900be324c65e8135849a0a12097c15702b20b1c091c751056d042e28d82cf03f104163c486290f1900d60aa815900690406008801f016605ec31d40fd959a093456840f382aa054c079824d164a09a459e40f3961e09a458540f18f2a03143e640ed8f0a028c3e240eb8866140a045c08b02d6067a074c5930611005605380a511ed003600a800d0169039e23b818e81c7103c38f40df804a1852068c46f040d031e051816d03b1012622d80ff009102560048758811b11ec1e34089811a022400d40478c2610bc21b86151bea013a000c095008e0002058c2cf0162032c7028511004100962728e0509fa009205dc46f035211fa019c5cd034a171a000c001006502ae00080aa816f000407e40a180020282035c00100d502b6000843a810b000418a404f8002013a040c0010fa501e6000822e80b700040854059800206ea013c0010db5009600082088043000424f401b8002009a009c00103d2079404a89168003016404080c70042009400086310fd100060638021004a031c00980010c621ea2000c229018e0ecc00082d9018a052c344866b01c602dc00d863102f602ea02bc2e30015006e31880790f1d000604080e70746031c00084970922122417c849b00360084012805702260edc042801d08ca0e84224846908ee08dc23f86ff0cf218c40684021818e016c00086a28037031c05680e701be178c040800100360bdc0108057076e2f6c066867e8103000407c82c90d46020202dc63900b5039e00082f701ce178c64440e7892e1224290800101ce031c05bc0b70101039e0d18bd481bf125c244851e81bb086421640d18246208a05bc025015b18dc31c883a80f30094056405b8c6220f2026c2bf01e5004e236846f0f51002e16482ee8003031c00982f705f6008402c8079000201341a8800b004a0204094805b0766081441188290f1e02dc205881b016a0294623400b818e002c31c883c809b031c0768025009a02b631c8786809b016406380ed004a01e400083b501a2029429e804d074618e411487a1015a11bc16c847d0295034631c881680f318c40634059818e18c402c4001818e0004408802500f101660638767004a016205bc2f905ee0204232817b0bc60e12056c0c7009a18e43d080c50ebd01e606380010c722032012c00101ba009402d8057046e01e2032c40b0063095c3384025804a0b8c06e8031104e102c235878b08aa01943b1847f0dfa1bfc6ec8679015a076416287c90f4a0bbc18582310fc9009601880dd104e1e2c22a82f705f6208401287f1016e090c07b87a5027e19dc6ec82b305ca200a05bc031103202dc33b8dd90062037441382e510060acc3d240b78576) (ReplayFast.packedGroup 6 0x41db82c705de0aac154804308ee0a9c049807f000613d42798011005203ec0b4817f1ba9004623b8391024603ec0084029858e0bbc15582a900860d6c23b803b0cea03ec0c3817f015e0dec1378007026e066c03940038bee02ac0014001858e08d417782ab08ee000400c8067054e00ec014870f001e06640f1831300d2066c04a81a9041900a6163823505de0aac23b80010032019c01482a7012600ec0d2800d1c26022c05a8361073a316c015831304de01a40cd80d5012a06a46a6833f17e501a60338095035235746af833d1a99000603682c7046a0bbc15382a5034601a41b881691bde375412e8001037501a611a82c70346005c17782a700da01fc049803b0006043c27a84f300d2368c5a7809703c6061c0bf819b0b5e0ecc0c48c0f188e036c6ae41898352358c6a68d6117e6323c30d833f0311068e03684770a4d01b6163823505de0a9c049803b08ee01b4387800f002e07a46f7810f005601a463b406d834a01b40b481a31ba901b60068477000613cc709808b016a0d841cc40038bee17e400184c500d9047e308811f0be9013e071804f0be906ae2fb81ab0bf103ae06585f70e4e16e4071814d00d606f407541bb82fa05fa02ec46f00ba0342001c727000506e631b8a50836b18dc3188a7e836737e426a84f700da06ae26280e2835318dc3188229146106960f481a380560e6a0cfc5010a7d067607185f6833307a426081e2830f1bbc29f817f030d00c622a8415006103a623180e8832f053408b4195801a07a20c9c63112f9064627b822c831f214c20b884c823b0b3c21883c30c260474702418d8ce2225a0c5c631117d04de09b82c0831328cc48d80ff14a9061e0de81e88307140c008417f8a32144c008417d8b72101208fc5af0299001e08f8006823b145c2cc4007823a001a0bcc6370c72233a0bbc63910cd059631b8639132d058e3188637133505860b089990c6a266a0b0c62b0c5e265a09ec6310c6e234a08cc11902ca386408c812502f604140b0813d02ce18e42378a67015a28820b0c6391261046609282c90e060414092817702a6083c08c817b027a058c056816082ef04940b6c0cb02d905d6042816482db0b8c01f416b89be069a0b3c6391315059631c86311509058e3188a6882c318c4512415f8c72288200dc01b0be9056e6bc80d082b3032c00e406188a2105417f847f00c20db20aac0a70a1a075a0a6c5170a220042092c105024a05340aa822b13ad055e114822b134104960a68a81024a0534540810502aa38641d989d71446055c0fd893282af03144c6414185760502066c3a9019905560a68a810c62021c54341538c6224d20a7cd7903b105360118104828f051c05380a511e1051e4e180a3123d04f61d983648273199c33485450cf20a4c02941358462138a019c353006504c631889d8824b18c454341198c62263a085c637150d041646081250232231c171810b118a0414065803f88f600fa082c87711820414092c6391185041608c88c7020a213c08c88c702162314026805b1161046631888c0821718dc460403f8c2a16b401f41059c32221a046c2e3011a04ac01f41018b7217d2071c5b90b5e004206fc35b05e900662308018819f0d6c1da8664816f0ed41a3408588f6021200cc35b03ce0ef409c81370032047c29840198032001c18783e2809315d402440b3858a1bb2058c2cd0b12155a056c0a5040e0314114847c815705a403640a188da11bc4c3408985c60b242328088812b025452c863714b90256318862914ad001600280a08113001406f4085800a040203cc00502310006002800080eb00140444025800a0092035c0050161004e002801280b70014055404f800a02da01fc00500d5008600280ac803f0014042401d800a013a00dc00500f10066002805a8023001401040078036001600280190022007c00e82c7016a042c3b68006803b00140ab81530dc60062003c01d106a18a44174005812a001c00e8e19046a001200ec6370c6220fa002c00705da01d406782eb000a12642498011003e02cc082853f003a37d401f87c7107e028c2978ae6807f0014011c63700110076003848b0932147c008801f01660014249849d007e0074011850b029d033e3f187e70c561f6203ac2ed000a001c24c84930916004424e801f019e02cc00e802300ea1eac28f85c480eb0bb4067849d09161264249801d0022007c0598005000e088c0a780230932122c0a987b30ed203145798acb039e147c01f40238fc61f1c3c487a301460314565400585d60bb400387610932124c2458233046a1d1428f87410a1600fc0678df5000a1d92003c2eb05da01d4003860102aa05646fa8445087e1cfc01180e3024a09fc5958749022a10043aa40238c0237d403a80070e7a0044011874702621d4c08780ff162904c60038177026901d6003873d0c0208cc16482350e8a37d439f8741086e0b640d682bf0c2601d40988587026904c63a3873d0262004401181530ea6043c33880ff152219dc3918b0c80eb001c03a81358eba18e43ac4029877a11dc01440a185920282097c45b01fe0f52095c4f50ce5049e2de86c880bf0b5402f4075859a01d2091c513062102161738084823311e4080c2c905c6037a07ec3bd040903ce088820481bf037c1c540f1844a01ea076c17d01a716740af40cf82ae)))) (q (q (ReplayFast.packedGroup 6 0x284c512801b001a223c2058a03022a01fa084c41502d5035630480c681a70e9c09440cf8816105450240bb80c2031c08b8449007200b4217843318d202ec318888e81770ecc05d80bf074102ee22a863102e226a2030c6311209007631b807900c200ac00e82e3007606544af8903111a0ecc16a811508aa02ec101810d02e600fa030c63700c102c616a806d822a02ea030c0790076174c06780d508aa018407e806d01622f9c33b8dd9056604dc0ca40b1911a044c442406d934e044c4cf406180f2033c06a846f00c2034c0ca80b111020f2408b84490b1200e4058810909aa02e44fb83b306fe27d41db806d02a9034e20582d5022a034c38b40618076288c08289a1022e162401c80a30a0a135450680611409035601d884511fa035408783b305aa0454227840b0175033e01d895f1286256446b885b022611ac22a8be712ae0ecc0674137822602c44fc410f9206044c47d40d5920602c447c401d8b1211240238117019610bc1528511029a00742f984df0c3d01861d2806080f30354034810f018211bc05e8639111628642058a2100560f5c03c818f13fe10c433b82d51bb203cc0a4410f88de04dc06080d908aa18e4510888b076611fc37e86ff1bb219e4159818f021e27fa09bc46f01d2065c06080d908f202240008137074e11fc37f867903e218e44d2419788aa113c47d419585ca28020c7c90103b226920c6c6f303b1061e22a8186812f18c404b41898c62243a067c40b019d061e1d98170830b18e449e4071817e17e403883a083071194224802682ff11940bd8449015d05de112814482d70ebc23f40298a0a00a2083c2cb020d05a6205847e828b06b401441078b1e051412585f90bea08fc33140838bd200fa012c437087e009404140f58482041c07a4161857e2d0a0acc6131c0a12f400f4025804a185200dc589003504061b885890202065a0a6c4310a22053430781590add01261dc840f0091032606482b282ab0bfc6214139818a08a40528139008104de31c8a10825b18e453341298766220a091c8b514c2271c0c28922823f18c442b40998c62026208ece1900d1042e318810a81931a2c39b80c8823321340f88874808f0b2c3018589022e032c2888046821f1b8400f40fd944628540898a20815718e44bd4073815601ca07dc631037102a631880a8815f18c405740eb8c6221f206dc631128102ae30c862f0155036631c890081ab18e44ae40cf8de6005a063c6310c6e28c2060c6390c6228ba05ac639147102ce31c894e815f18e44f140a980462792053c04d12a5026631c893e812f18e4521408f8c6e29d2045c6370c722782040c3a5006101be0d8811303a100361d4800c80db01b405280a711d101b64368844802b005442b80a910f9019e115815480870b7c059402b80020462014c2bf018d005e22a847e801f0b342c88610800f1144334866b0d961c041b7842708fd000616380f90001000e16c888e8003005c0078e1105520b8c00080070051000600180011c220b8c10582d1054e057400b800f017e08d4163817902ee05ec0a5870f0d0a37646f781990cf21bf408e83170056023c102835102220e8c05d818b082e06340c7402b81b2019c23f40039c220b8c1538001002e08d4163813d02f61c3c0f481e30a2206ac27980710005009e31c863111a1005e0138017058e08d4049800101ce023c708808b054e0b8c62d86ef096e01b464281a1077a047409e4029800204f2013c017058e08d404984f703661c9c24381bd01ce0d7c060806d0051005e000801702f605e400b800102f600ec09e4017876e005c163823505de0aa417183b708ee025c38d843918b61bbc0cf8501004e05aa00bc1290b7d004e318886a801b0e9c45b400180fa0b1c11a8093001a11dc1ad8081001e005c17782a905560b8c2148001019e023c10b81a7005601c40378012800300340bd835b058e08d417782a908ee0aac21481af05c600040214081801a05ec043800101ce0d6c23b82c7046a0bbc15482ab085206bc021c161012a012c1d784150086017404040438c5e18d452e8a3108320172006c00d0df6000431c83b3015611bc3188a2f14e602b449f400781fa010c04c8006815718c44cc4081810228ba045c0c108820d841028d7b0116001a04bc3b70735022e13e808a810318ac516407f80ba091c05d40698c7201a2039c639133101ae31c806a80e313f426f853e80d718dc52d400d858e08d417782e3001a137c04980010dde14fc38c84fd190a10c45ea81a900d50036163823501260032036c4e701020654709400d846a021c23b800118b61bbc38c800d0842069c0948ccb0806047402c400d89ce0204709800d058e07a41538e1080d7059431c8637127a28b40668a70809718e402540698c6e28b202cc6390c6e18c4547404b8c6e29f2021c60108c6079a015c12d080a043c03881a0803311dc00c401380b2004a000c2c70e060002014c08f02a1000e065806b0866047c2bd860f0305000600182c7046a0bbc1538001019605ec27b84f3076e01ac014870f03d2144430780e30be900a638d806a8023246c20a892c80070004089817b019608d416382ef054e012c07585f70e4e16e4012814d03d2014438783b70e35000611a84770002000c1de8531190a09f40948150800700041638235012613dc0014001846a) (q (ReplayFast.packedGroup 6 0x44c01f8003022200f408686310246223a01ec0190046009c089803f0592001423286130ae201dc0be8104800719c433b8dd9007a177c001403f8046062a00cc02301b604f402c816308de010c03e80a903b219dc6ec8019011e148c05c803f01f60acc16a8125029204440e0817d008a06d40408095080a135402884c301c50116095804e807f008c09e8019011e0ea402c804300fa02a401f81b500520484092403f80460164021813d00fa02a404d81d90cf21bfc22a80f5024e042c01f809500ea08cc08c4019804604f4021807d0152076433c86ff0cee37640b1846f008a03ec15982d5024a052c05f80e7012a03dc0da8019054603e2022c023027a0164021807d015201140da812102160ecc0144045804604f402c807d0152076433c86ff08aa0914093810b007e025406f80ab008a08cc08d40438046058c2378455027a031c10386851bb219e437e80ef03b20504338808f015202740da802b007e037c04a402988d600a201fc46b075e104423f403188160ee406e847e8053102c0534023810e38640218023009600ec17283b3005200c446f88fd00b603c2018c3b3022600ec2358031025e235446b806108fe0ae40d686ff0d4e019c02d88da80630ecc089803b0062044c30481970162043a018c05b02e100a6021802305920b94025803b006200fc0148958807f044c01d803f139a26840ad8670807f11bc1d9860900760b8c2e98187014e031407e803f01c2033a018c3b3022611ac029806912920554018857109aa251a034c46b07660764053867d08161aa44ab816100b625d2029c46b08aa044c0328069082201ec4cf89bb00a604e46fc407b81d2076408189f880d311ac22a805d014e05aa011ce190096008c1d980430076049423582e500d223944a880a7011a0802034c3b3007602340d7847b052a16740348903026e0b64048406980ca286c07489d08097021c70c804a80cb11ac032404b8c6e010c01d81050096044c17280691086216c4318859009a01dc430857103b501a6089803b020a01a442688451092102c1dc82d9022a03b2034c06910ea04ec438406980d20acc09d86850cf2016c05d40699102013402d889e809700ec082886910aa0b9404688a3027622f2021c2e31c223864034814500d2012c02186390766036447a822700f6021423280d680d70ecc02e40699c32012c0218093010a10c4231846500d202cc31c895d1306048c4bd406988aa01a431c80d7028219dc6ec80d113fe286416a80f280d301a40ab806a81270f5c02580430592024c111808508c6119403580b3036e0ecc053846b02cd01ae0348147076601ec0af406988de014c0ac83b301de19e437f80170816104c50c404b83fe010c0428e1908ca18e4445887b009a22d2021c17902ca0474015846f1c3201a406880b702f20ecc6ec86fd0d0a19e40bc824508aa005c07786710822104c025806b008618dc538411d82ca022e045811d02f2035606880c505b21a24358865b01a902c605888f882e3074402e840b0492018c477416b933e04ec4ce4053840e35e402940f1828e03c447841599422012450540538576014c07486711381055646a8077129102c620580b082a318e44b440f381e600f20a7c6370c6229120a6c6391219051631c88e2827f18dc4b54077881601da007c23d059a003c2c8825e812324ac04889128213118c0ac40f7889e0422006c363001902b61d580ac804b0a840124035848a00d2021c30d027e050407b809d028a0c6c25e8042828b0c6c0df83bf0b2d050e1648005013e085428784f1033904e62d98004807b11bc01e41379256102c499412f91be102c46e412d884a04ba094c2fd00a1046e27b837281eb046c07a412382860f9c0b041198302054206bc3fd01ad010e2658242805b112421b842f0072045c2c486010bea17e427a8da5071600b4290849509fe010c2e840e9829e0c2a05dc119115d02de31b818481570d6c05b40a7831a005a03fc2c501f100d6015801d002a00d403f846f074e029c47880ad0209029e031810480ff007400a812500fe247c4e1812d044e045c2828145020901fe01c846502e900d61628029820a049446f82290056252c02681450afe25da00ac029003a01fc00080ab0c620e9c0538015006902ae171803b000218e40558139009a21ea055c1ff00c623d2053c63110fa013442b407f80520074053807f02c9029e0558073020218c405388e6815700ec00080b30c7201344714029815600a400e408f8c62023a02ac6310c7229ca014c0010052015408680e90175043631888b681d311bc10386850cf2076431889ca817718c449340558052000401d805501d202ec33b8dd901a218e445a40bb8c72048a014c00108de02ec014813d040e02a4342867903b2036e31b80da80530b140bf8183007208540d682250052026206ac22518e502ee23c808900ab00ec00082d908de05e404586fb040e03140d6822500a902ae055803b0176064a055c0ab00e611e40448164817700e403fc03b02c501e61d7805c80c3115422788dc803b007403c89eb00c2255423786370c6227c44f9811313d2065c205887f076611fc37e8dd905660b944f3407980c2007401d863113e501b6205806c80c3007431c89ee803b01e400e80d50c62018422a80bb12c228c408b81130072032c0808511143a) (ReplayFast.packedGroup 5 0x1a8c01084650c2a14cc29c8255006614840b78382800300440b180050022016409e8003002e000409a802b020e00740d781b5081601e404a82350321005e0028011027a02a403f8005002204f40018035003a03a406d4011802e00440b24017810e022c008c005001b0b8c0414005800a0064006801102da005a006c00d000a0066001863112d9003600b803b0022044c00680050006258c4a28965076600a446c4017800a000c0a84011800a000c09f400d801a001600882c90032008c002817b0056005c20583b3000601bc02e87030039005e00b80110046044c00186311475005e002801102da008a002c011059203e400c8003003a03443428679000a000c0c481d90c6226da002c0190006007406886850cf200440118113007600144d781d9121100161d9801d01a2376437e846f002e016c002401791d626b420580168047000c04b8e19003200442378003003a008c0bd80b5015a0532011c0190006007406886850cf2008c0ec814c8047000c31c89b28033004400186311136008c0018631113618e444b801902da21ba00cc0030c62226c31c8897108e013402d88928023000c0a780870006053c0118003029e006406a80108047386400e4019800618dc4da4011800618dc44c400d80062172002c225018a018c0fd89068007006416480f90006006401180050132044c0068011076618c4227890511ce249c02e8063081600ac47b4011800a18c400c80230132044c006844f0006241447383b300ba0044205814302a500360118631125900160018019004600340898005007a00c431886710cf21bfc22a803f0766254c000802b041e05a201fc6710cee376422a80d101a626a4032802a8063008c0508031007e03bc33b8dd9040e18c44c3403f804618c4531403d804600f401f863112c201344be403f83b219e437f86771bb211bc06880f70c62034c0ec867d0d9a028c0118a1314121434094836c807b076433b8dd900460284018820702ee14344ba40058032003408982c9004605ec0028215013e119428786130ae200f401f80770262038c061403f804618c44e9403d80320b2423286130ae20854282800d0226000c0bb81d90cf619e432086ff006201dc01e80f7082a04b201ec0230c6228240a18a248063008c3188a1c801b000c00c82c900460304006805501de19dc6ec80d100e50036011821502f614140bb80ae8007006416480f9004600640138013023e044c01f86710cf21bfc33d86410cee03fc0ae81330416010c001810d007a00ac03280310bfa003201ec02301d5000e011811f0032009c0098113007e000c088803c8087008c00c80270026))) (q (ReplayFast.packedGroup 4 0x140058011009a005c065852f0002045c0808511020a006c0648026801700343148008800b00340048025000a0b84005802e806738640124031806200360068000806300040048039005f18a4008402d802600ae3168008800b08cc00240298c66004a000c00101c9009e00088a0804b00044444023800222ca010c0011171007600088648033000444a4017800221e200ac00110a1004e00088c880230004465400980022332003c001005e2194464805f1141001600080091111000e00480018002001400c8039002e004c1d981170a0a1124219842f0b12004405e8003002a04d4015801d0c6225f44738987014a102c003807100810056002807f003200040028003002a00b200cc017002201ca009c0170022004a00bc00500fe001400c8001002e11242268003003a01ac0008005002e004400c8003003a00d401c80bd081618c4114892d019a298a00cc00500fe00140008017002200e408683a70002001400b80110006005400e802d0dc2045c288801b05b200d4224844d017a18c445f806d1149005e2378011000a000400180270132005c057817f00fa0154056801c802f00440138005000602640ec86771bb2034403f801c80230004002805700220b8c023803b0059004611a8e19000a0004001801505c60094162808508f6) (q (ReplayFast.packedGroup 2 0xa2002c00700020054008802d08f202240118009000a005a004c001010e00b2003c001002600ac08280010012006400580bd0042001c007801e8017000400580128013041400080130012002e31980108013000400980150092008400e8037004e0b240844005809a00ca000c00d001200c4011801d002a) (ReplayFast.packedGroup 0 0x180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21070 : (runProg 6 (evenMask 217) (s21070,get4 s21070 0) p21070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h56 h64 h76 h80 h84 h96 h99 h103 h108 h120
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u20 := (R u84 Z989 84)
  have u92 := (R u96 (R u84 (R u76 Z1456 76) 84) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1170,Z5530,Z1170,Z1170⟩,⟨(R (R Z2237 u99 99) u108 108),Z6845,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4814 u72 72),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1408 u92 92),(R Z5855 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2490 49),(R Z7154 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3458⟩,⟨⟨(R Z480 u12 12),(R Z5112 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1727,(R Z6142 u108 108),Z1727,Z1727⟩,⟨(R u113 Z2719 113),(R Z7533 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3761⟩,⟨⟨(R u84 Z967 84),(R (R Z5293 u79 79) u112 112),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1969,(R (R Z6508 u92 92) u108 108),Z1969,Z1969⟩,⟨Z2978,(R (R Z7712 u92 92) u108 108),Z2978,Z2978⟩,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1199,Z5574,Z1199,Z1199⟩,⟨(R u45 Z2299 45),Z6905,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z258,(R (R Z4844 u72 72) u112 112),Z258,Z258⟩,⟨(R u93 Z1487 93),Z5978,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,(R Z7261 u99 99),Z2522,Z2522⟩,Z3506⟩,⟨⟨(R u76 Z548 76),(R (R Z5160 u78 78) u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1818,Z6220,Z1818,Z1818⟩,⟨(R Z2783 u120 120),Z7573,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3854⟩,⟨⟨(R (R u84 Z1037 84) u92 92),Z5425,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6552,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z3006,(R Z7770 u99 99),Z3006,Z3006⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4732,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),(R Z5646 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),(R Z6988 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩,⟨⟨Z302,(R (R Z4889 u72 72) u112 112),Z302,Z302⟩,⟨(R u29 Z1509 29),Z6014,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2555 113),(R Z7353 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3586⟩,⟨⟨(R Z695 u16 16),(R Z5192 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1834,Z6362,Z1834,Z1834⟩,⟨(R u56 Z2841 56),Z7625,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z3990 u72 72)⟩,⟨⟨(R u93 Z1083 93),Z5474,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),(R Z6648 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3038,(R Z7819 u108 108),Z3038,Z3038⟩,(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4775 u72 72) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1356 u92 92),Z5799,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2360 109),Z7095,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3378⟩,⟨⟨(R Z374 u16 16),(R (R (R Z5068 u78 78) u79 79) u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6082,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2603 113),Z7496,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩,⟨⟨(R Z904 u20 20),(R Z5234 u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6440,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7663,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩,(R Z4042 u72 72)⟩,⟨⟨Z1140,Z5506,Z1140,Z1140⟩,⟨(R Z2183 u108 108),(R Z6724 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u64 Z3065 64),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1177,Z5550,Z1177,Z1177⟩,⟨(R Z2241 u99 99),(R Z6850 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3158⟩,⟨⟨(R u76 Z176 76),(R (R Z4821 u72 72) u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1417,(R Z5866 u112 112),Z1417,Z1417⟩,⟨(R u113 Z2509 113),(R Z7218 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3464⟩,⟨⟨(R u76 Z499 76),(R Z5121 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1735,Z6156,Z1735,Z1735⟩,⟨(R u56 Z2748 56),Z7540,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3774⟩,⟨⟨Z988,(R (R Z5298 u79 79) u112 112),Z988,Z988⟩,⟨Z1975,(R Z6516 u92 92),Z1975,Z1975⟩,⟨Z2985,(R Z7733 u99 99),Z2985,Z2985⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨Z35,Z4692,Z35,Z35⟩,⟨(R u56 Z1211 56),(R Z5579 u112 112),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u45 Z2304 45),(R Z6948 u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z267,(R Z4861 u72 72),Z267,Z267⟩,⟨(R u93 Z1491 93),(R Z5988 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),Z7285,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5173 u78 78) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1822,Z6248,Z1822,Z1822⟩,⟨Z2787,Z7589,Z2787,Z2787⟩,Z3873⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z5430,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z2045,(R Z6578 u99 99),Z2045,Z2045⟩,⟨Z3017,(R (R Z7777 u99 99) u108 108),Z3017,Z3017⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4756 u72 72) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1310,(R Z5700 u112 112),Z1310,Z1310⟩,⟨(R u109 Z2326 109),(R Z7016 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3327⟩,⟨⟨(R Z326 u39 39),(R (R Z4895 u72 72) u112 112),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6024,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2575,(R (R Z7363 u99 99) u108 108),Z2575,Z2575⟩,Z3593⟩,⟨⟨(R Z747 u16 16),(R Z5215 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1838,(R Z6406 u92 92),Z1838,Z1838⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7638 u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1107,Z5479,Z1107,Z1107⟩,⟨Z2136,Z6664,Z2136,Z2136⟩,⟨Z3047,Z7844,Z3047,Z3047⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4782 u72 72) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,Z5806,Z1368,Z1368⟩,⟨Z2382,(R (R Z7119 u92 92) u99 99),Z2382,Z2382⟩,Z3393⟩,⟨⟨(R u1 Z408 1),(R Z5088 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1594 93),Z6092,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),(R Z7505 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3672⟩,⟨⟨(R u84 Z920 84),(R Z5244 u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1940,Z6454,Z1940,Z1940⟩,⟨(R u113 Z2927 113),(R Z7669 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4122 u78 78) u79 79)⟩,⟨⟨Z1145,Z5514,Z1145,Z1145⟩,⟨Z2187,(R Z6770 u99 99),Z2187,Z2187⟩,(R u64 Z3069 64),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4588,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,Z5556,Z1184,Z1184⟩,⟨Z2247,(R Z6863 u108 108),Z2247,Z2247⟩,(R Z3205 u128 128)⟩,⟨⟨(R u1 Z195 1),(R Z4828 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),Z5887,(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u113 Z2513 113),(R Z7231 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩,⟨⟨Z512,(R (R Z5133 u78 78) u112 112),Z512,Z512⟩,⟨Z1759,Z6184,Z1759,Z1759⟩,⟨Z2769,Z7544,Z2769,Z2769⟩,Z3799⟩,⟨⟨(R u84 Z1021 84),(R (R Z5304 u79 79) u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z2013 103),(R Z6534 u99 99),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2990,(R Z7741 u108 108),Z2990,Z2990⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4703 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1229 96),Z5586,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 Z2314 109),Z6966,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z292,(R Z4870 u72 72),Z292,Z292⟩,⟨(R u93 Z1495 93),(R Z5996 u99 99),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),Z7315,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3540⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5180 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1826,(R Z6260 u99 99),Z1826,Z1826⟩,⟨(R Z2813 u39 39),(R Z7599 u99 99),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3880⟩,⟨⟨(R u29 Z1051 29),(R Z5438 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u56 Z2049 56),(R Z6588 u99 99),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3029,(R Z7785 u99 99),Z3029,Z3029⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4763 u72 72) u78 78) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1323,Z5707,Z1323,Z1323⟩,⟨(R u45 Z2331 45),Z7041,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3337⟩,⟨⟨Z356,(R Z4902 u72 72),Z356,Z356⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨(R u49 Z2579 49),(R Z7368 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5220 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6416 u99 99),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7652 u99 99),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩,(R Z4016 u72 72)⟩,⟨⟨Z1116,Z5492,Z1116,Z1116⟩,⟨Z2156,Z6678,Z2156,Z2156⟩,Z3051,Z4384⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4801 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,Z5814,Z1380,Z1380⟩,⟨(R u45 Z2394 45),(R Z7137 u99 99),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3413⟩,⟨⟨(R u65 Z447 65),(R Z5096 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1659,Z6104,Z1659,Z1659⟩,⟨Z2662,(R Z7514 u92 92),Z2662,Z2662⟩,Z3716⟩,⟨⟨Z926,(R Z5271 u79 79),Z926,Z926⟩,⟨Z1950,(R Z6466 u108 108),Z1950,Z1950⟩,⟨Z2946,(R Z7689 u92 92),Z2946,Z2946⟩,(R Z4136 u78 78)⟩,⟨⟨Z1154,Z5519,Z1154,Z1154⟩,⟨Z2197,(R Z6809 u99 99),Z2197,Z2197⟩,Z3080,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1195,Z5569,Z1195,Z1195⟩,⟨Z2259,(R Z6867 u108 108),Z2259,Z2259⟩,Z3211⟩,⟨⟨(R u65 Z233 65),(R Z4836 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1483 29),Z5962,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2517 113),(R Z7250 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩,⟨⟨(R Z536 u12 12),(R Z5155 u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1787 u39 39),Z6204,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2779,(R Z7550 u108 108),Z2779,Z2779⟩,Z3829⟩,⟨⟨(R u84 Z1028 84),(R Z5311 u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z6544 u108 108),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2996,(R Z7750 u108 108),Z2996,Z2996⟩,(R Z4214 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1255 29),Z5622,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2318 109),Z6979,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4884 u72 72) u112 112),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1505 29),Z6006,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),Z7335,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5185 u78 78) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1830,Z6280,Z1830,Z1830⟩,⟨(R u103 Z2830 103),(R Z7603 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3886⟩,⟨⟨(R u93 Z1070 93),(R Z5449 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),(R Z6630 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3033,(R Z7800 u108 108),Z3033,Z3033⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4769 u72 72) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1350,(R Z5782 u112 112),Z1350,Z1350⟩,⟨(R u45 Z2335 45),Z7083,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3357⟩,⟨⟨Z363,(R (R Z5060 u78 78) u79 79),Z363,Z363⟩,⟨(R u29 Z1567 29),(R Z6058 u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),Z7390,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5229 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1879 45),Z6430,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7657 u99 99),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z1121,Z5498,Z1121,Z1121⟩,⟨Z2171,Z6683,Z2171,Z2171⟩,Z3060,(R Z4402 u112 112)⟩⟩,⟨⟨⟨Z148,(R (R Z4808 u72 72) u112 112),Z148,Z148⟩,⟨Z1400,(R Z5845 u112 112),Z1400,Z1400⟩,⟨(R u109 Z2420 109),(R Z7141 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3452⟩,⟨⟨Z465,(R Z5103 u78 78),Z465,Z465⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2675 u120 120),Z7523,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3733⟩,⟨⟨Z953,(R (R Z5280 u79 79) u112 112),Z953,Z953⟩,⟨Z1964,(R Z6494 u92 92),Z1964,Z1964⟩,⟨Z2965,(R (R Z7699 u92 92) u99 99),Z2965,Z2965⟩,(R Z4156 u78 78)⟩,⟨⟨Z1161,Z5525,Z1161,Z1161⟩,⟨Z2212,(R Z6839 u99 99),Z2212,Z2212⟩,(R (R (R Z3104 u92 92) u108 108) u128 128),Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4508,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1171,Z5531,Z1171,Z1171⟩,⟨(R Z2238 u108 108),Z6846,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4817 u72 72),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1409 u92 92),(R Z5856 u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2505 49),Z7165,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩,⟨⟨(R Z481 u12 12),(R Z5113 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1729,Z6148,Z1729,Z1729⟩,⟨Z2731,(R Z7535 u99 99),Z2731,Z2731⟩,Z3763⟩,⟨⟨(R u84 Z969 84),(R Z5295 u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1971,(R Z6510 u92 92),Z1971,Z1971⟩,⟨Z2979,(R (R Z7713 u92 92) u108 108),Z2979,Z2979⟩,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4672,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1201,Z5575,Z1201,Z1201⟩,⟨(R u45 Z2300 45),Z6912,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z261,(R Z4847 u72 72),Z261,Z261⟩,⟨(R u93 Z1488 93),Z5980,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),(R Z7263 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3525⟩,⟨⟨(R Z564 u79 79),(R Z5162 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1819,Z6228,Z1819,Z1819⟩,⟨(R Z2784 u120 120),(R (R Z7579 u92 92) u99 99),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3861⟩,⟨⟨(R u84 Z1038 84),(R Z5426 u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2030,Z6564,Z2030,Z2030⟩,⟨Z3009,(R Z7772 u99 99),Z3009,Z3009⟩,(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4751 u72 72) u78 78) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1304,Z5651,Z1304,Z1304⟩,⟨(R u109 Z2323 109),Z6993,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨Z305,(R Z4891 u72 72),Z305,Z305⟩,⟨(R u29 Z1510 29),Z6016,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2556 113),Z7354,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3587⟩,⟨⟨Z696,(R Z5208 u79 79),Z696,Z696⟩,⟨Z1835,Z6372,Z1835,Z1835⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R Z7634 u92 92) u99 99),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩,(R Z3992 u72 72)⟩,⟨⟨Z1091,Z5475,Z1091,Z1091⟩,⟨(R u109 Z2121 109),Z6654,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3043,(R Z7824 u108 108),Z3043,Z3043⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4777 u72 72) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1357 u92 92),Z5801,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2361 109),(R Z7098 u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3382⟩,⟨⟨(R Z377 u16 16),(R (R Z5070 u78 78) u79 79),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6084,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2605 113),(R Z7501 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3647⟩,⟨⟨(R Z905 u20 20),(R Z5240 u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1924,Z6444,Z1924,Z1924⟩,⟨(R u56 Z2863 56),Z7665,(R u56 Z2863 56),(R u56 Z2863 56)⟩,(R Z4044 u72 72)⟩,⟨⟨Z1142,Z5507,Z1142,Z1142⟩,⟨(R Z2184 u108 108),Z6754,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3066,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,Z5552,Z1180,Z1180⟩,⟨Z2243,(R Z6851 u99 99),Z2243,Z2243⟩,(R u64 Z3169 64)⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4823 u72 72),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5867 u112 112),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u113 Z2510 113),(R Z7220 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩,⟨⟨(R u76 Z500 76),(R (R Z5122 u78 78) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1736,Z6170,Z1736,Z1736⟩,⟨(R u56 Z2749 56),Z7541,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3793⟩,⟨⟨(R u84 Z1016 84),(R Z5300 u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u103 Z2007 103),(R Z6520 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2986,(R (R Z7734 u99 99) u108 108),Z2986,Z2986⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4698 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1217 56),(R Z5580 u112 112),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 Z2306 45),Z6951,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3267 64)⟩,⟨⟨Z269,(R Z4862 u72 72),Z269,Z269⟩,⟨(R u93 Z1492 93),Z5990,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R Z7311 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3533⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5176 u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1823,(R Z6250 u92 92),Z1823,Z1823⟩,⟨(R u56 Z2791 56),(R Z7590 u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z3874⟩,⟨⟨Z1042,Z5434,Z1042,Z1042⟩,⟨(R u56 Z2046 56),(R Z6580 u99 99),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3018,(R (R Z7778 u99 99) u108 108),Z3018,Z3018⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4758 u72 72) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1315,(R Z5701 u112 112),Z1315,Z1315⟩,⟨(R u109 Z2328 109),(R Z7018 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3328⟩,⟨⟨(R u103 Z342 103),(R (R Z4896 u72 72) u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1531 93),Z6030,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2576 49),(R Z7364 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3594⟩,⟨⟨(R Z748 u16 16),(R Z5216 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1856,(R Z6408 u92 92),Z1856,Z1856⟩,⟨(R u56 Z2846 56),(R Z7643 u99 99),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R Z4009 u72 72)⟩,⟨⟨Z1108,Z5480,Z1108,Z1108⟩,⟨Z2150,Z6668,Z2150,Z2150⟩,⟨Z3048,Z7846,Z3048,Z3048⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4783 u72 72) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,(R Z5808 u112 112),Z1369,Z1369⟩,⟨(R u45 Z2383 45),(R (R Z7121 u92 92) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3395⟩,⟨⟨Z429,(R Z5089 u78 78),Z429,Z429⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6094,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2626 u99 99),Z7507,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3675⟩,⟨⟨(R u84 Z921 84),(R Z5245 u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1943,(R Z6458 u99 99),Z1943,Z1943⟩,⟨(R u113 Z2934 113),(R Z7671 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4130 u78 78)⟩,⟨⟨Z1146,Z5515,Z1146,Z1146⟩,⟨(R Z2188 u108 108),(R Z6772 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 Z3070 64),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4600,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,Z5558,Z1186,Z1186⟩,⟨Z2248,(R Z6864 u108 108),Z2248,Z2248⟩,(R Z3206 u128 128)⟩,⟨⟨(R u1 Z207 1),(R Z4829 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1470 29),Z5935,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2514 113),Z7233,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩,⟨⟨Z524,(R Z5136 u78 78),Z524,Z524⟩,⟨Z1761,Z6186,Z1761,Z1761⟩,⟨Z2770,(R Z7546 u108 108),Z2770,Z2770⟩,Z3800⟩,⟨⟨(R u84 Z1022 84),(R (R Z5305 u79 79) u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z2019 103),(R Z6536 u99 99),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2991,Z7742,Z2991,Z2991⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4704 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 (R u84 Z1232 84) 96),Z5616,(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨(R u109 Z2315 109),(R Z6971 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4871 u72 72) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1496 93),Z5998,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),Z7318,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3542⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5181 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1827,(R Z6268 u108 108),Z1827,Z1827⟩,⟨(R u103 Z2827 103),(R Z7600 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3881⟩,⟨⟨(R u29 Z1056 29),Z5440,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u56 Z2050 56),(R Z6596 u99 99),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3030,(R Z7789 u99 99),Z3030,Z3030⟩,Z4330⟩⟩,⟨⟨⟨Z88,(R (R Z4765 u72 72) u78 78),Z88,Z88⟩,⟨Z1327,Z5754,Z1327,Z1327⟩,⟨(R u45 Z2332 45),(R Z7044 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3351⟩,⟨⟨Z357,(R Z4903 u72 72),Z357,Z357⟩,⟨(R u29 Z1564 29),Z6050,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),(R Z7370 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5221 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1867 u99 99),Z6420,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (R Z7653 u99 99) u108 108),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩,(R Z4022 u72 72)⟩,⟨⟨Z1117,Z5493,Z1117,Z1117⟩,⟨Z2158,Z6680,Z2158,Z2158⟩,Z3052,Z4388⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4803 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,Z5815,Z1382,Z1382⟩,⟨(R u45 Z2395 45),(R (R Z7138 u99 99) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3417⟩,⟨⟨(R u65 Z452 65),(R (R Z5097 u78 78) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6114,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2663 84),(R (R Z7515 u92 92) u108 108),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3719⟩,⟨⟨Z927,(R (R Z5272 u79 79) u112 112),Z927,Z927⟩,⟨Z1961,Z6474,Z1961,Z1961⟩,⟨Z2953,(R (R Z7690 u92 92) u108 108),Z2953,Z2953⟩,(R Z4138 u78 78)⟩,⟨⟨Z1155,Z5520,Z1155,Z1155⟩,⟨Z2198,Z6821,Z2198,Z2198⟩,(R (R Z3100 u92 92) u128 128),Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1196,Z5570,Z1196,Z1196⟩,⟨(R Z2266 u12 12),Z6876,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u64 Z3216 64)⟩,⟨⟨Z244,(R Z4837 u72 72),Z244,Z244⟩,⟨(R u93 Z1484 93),Z5966,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2518 113),(R Z7257 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩,⟨⟨(R u76 Z541 76),(R Z5156 u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1788 u39 39),(R Z6208 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2780,Z7559,Z2780,Z2780⟩,Z3830⟩,⟨⟨(R u84 Z1031 84),(R Z5312 u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6546,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2997,(R Z7751 u108 108),Z2997,Z2997⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1266 29),Z5637,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2319 109),(R Z6984 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3317⟩,⟨⟨(R Z298 u78 78),(R Z4886 u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1506 29),Z6008,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2552 113),(R Z7336 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩,⟨⟨(R Z692 u16 16),(R (R Z5186 u78 78) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1831,Z6288,Z1831,Z1831⟩,⟨(R u103 Z2832 103),(R Z7605 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z3894 u72 72)⟩,⟨⟨(R u93 Z1076 93),Z5466,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2095 45),(R Z6632 u108 108),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3034,(R Z7801 u108 108),Z3034,Z3034⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4770 u72 72) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1353,Z5786,Z1353,Z1353⟩,⟨(R u45 Z2336 45),(R Z7086 u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩,⟨⟨Z365,(R (R Z5064 u78 78) u79 79),Z365,Z365⟩,⟨(R u29 Z1568 29),Z6070,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),(R Z7492 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3639⟩,⟨⟨Z883,(R (R Z5230 u79 79) u112 112),Z883,Z883⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6432,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7658 u99 99),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z1133,(R Z5500 u112 112),Z1133,Z1133⟩,⟨Z2179,Z6684,Z2179,Z2179⟩,Z3061,(R Z4403 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4810 u72 72),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1403,(R Z5846 u112 112),Z1403,Z1403⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7143 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3454⟩,⟨⟨Z466,(R Z5108 u78 78),Z466,Z466⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6126 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),(R Z7524 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩,⟨⟨Z954,(R Z5282 u79 79),Z954,Z954⟩,⟨Z1965,(R Z6496 u92 92),Z1965,Z1965⟩,⟨Z2973,(R (R Z7701 u92 92) u99 99),Z2973,Z2973⟩,(R Z4164 u78 78)⟩,⟨⟨Z1165,Z5526,Z1165,Z1165⟩,⟨Z2215,Z6840,Z2215,Z2215⟩,(R u45 (R u29 Z3115 29) 45),(R Z4494 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1172,Z5545,Z1172,Z1172⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6848 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4819 u72 72),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1410 u92 92),Z5861,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2506 113),(R Z7206 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩,⟨⟨(R Z483 u12 12),(R Z5114 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1730,Z6150,Z1730,Z1730⟩,⟨Z2734,(R Z7537 u99 99),Z2734,Z2734⟩,Z3765⟩,⟨⟨(R u84 Z970 84),(R Z5296 u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1972,(R Z6512 u92 92),Z1972,Z1972⟩,⟨Z2983,(R (R Z7714 u92 92) u108 108),Z2983,Z2983⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4676 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1204,Z5576,Z1204,Z1204⟩,⟨(R u45 Z2302 45),(R Z6925 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3263⟩,⟨⟨Z262,(R Z4848 u72 72),Z262,Z262⟩,⟨(R u93 Z1489 93),Z5982,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),(R Z7272 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3527⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5163 u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1820,Z6238,Z1820,Z1820⟩,⟨Z2785,(R (R Z7581 u92 92) u108 108),Z2785,Z2785⟩,Z3866⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z5428,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2041,(R (R Z6574 u99 99) u108 108),Z2041,Z2041⟩,⟨Z3012,(R Z7774 u99 99),Z3012,Z3012⟩,(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4754 u72 72) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,Z5652,Z1307,Z1307⟩,⟨(R u109 Z2324 109),(R Z6994 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3324⟩,⟨⟨Z308,(R Z4892 u72 72),Z308,Z308⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6018,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2557 113),(R Z7355 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨(R Z745 u16 16),(R Z5209 u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1836,Z6382,Z1836,Z1836⟩,⟨(R u56 Z2843 56),(R Z7635 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z3994 u72 72)⟩,⟨⟨Z1095,(R Z5476 u112 112),Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z6656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3044,(R Z7825 u108 108),Z3044,Z3044⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4779 u72 72) u79 79) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1359 u92 92),(R Z5802 u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2363 109),(R Z7107 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3385⟩,⟨⟨(R Z379 u16 16),(R (R Z5071 u78 78) u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1590 93),Z6086,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),(R Z7503 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3649⟩,⟨⟨(R Z906 u20 20),(R Z5241 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1925,(R Z6450 u92 92),Z1925,Z1925⟩,⟨Z2916,(R Z7667 u108 108),Z2916,Z2916⟩,(R Z4046 u72 72)⟩,⟨⟨Z1143,Z5508,Z1143,Z1143⟩,⟨(R Z2185 u108 108),(R Z6757 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3067,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4580,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,Z5553,Z1181,Z1181⟩,⟨Z2244,(R Z6853 u99 99),Z2244,Z2244⟩,Z3183⟩,⟨⟨(R u76 Z182 76),(R Z4824 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5868 u112 112),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u113 Z2511 113),(R Z7229 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩,⟨⟨(R u76 Z501 76),(R Z5124 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1749,Z6178,Z1749,Z1749⟩,⟨(R u56 Z2750 56),Z7542,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3794⟩,⟨⟨(R u84 Z1018 84),(R Z5301 u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z2011 103),(R Z6524 u92 92),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2987,(R Z7735 u99 99),Z2987,Z2987⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4701 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1222 u20 20) u32 32),Z5584,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨(R u45 Z2312 45),Z6954,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z270,(R Z4865 u72 72),Z270,Z270⟩,⟨(R u93 Z1493 93),Z5992,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),Z7312,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3536⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5177 u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1824,(R Z6252 u92 92),Z1824,Z1824⟩,⟨(R u56 Z2792 56),(R Z7597 u99 99),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3875⟩,⟨⟨(R u29 Z1044 29),Z5436,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u56 Z2047 56),(R Z6582 u99 99),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3026,(R (R Z7780 u99 99) u108 108),Z3026,Z3026⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4761 u72 72) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1321,Z5705,Z1321,Z1321⟩,⟨Z2329,(R Z7020 u108 108),Z2329,Z2329⟩,Z3333⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4897 u72 72) u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1533 93),Z6034,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2577 49),(R Z7365 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3595⟩,⟨⟨Z750,(R (R Z5217 u79 79) u112 112),Z750,Z750⟩,⟨Z1857,Z6412,Z1857,Z1857⟩,⟨(R u56 Z2847 56),Z7644,(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4010 u72 72)⟩,⟨⟨Z1111,Z5488,Z1111,Z1111⟩,⟨Z2151,Z6674,Z2151,Z2151⟩,Z3049,Z4370⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4799 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1370,(R Z5809 u112 112),Z1370,Z1370⟩,⟨(R u45 Z2385 45),(R Z7128 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3401⟩,⟨⟨(R u65 Z434 65),(R Z5092 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6096,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2628,Z7509,Z2628,Z2628⟩,Z3710⟩,⟨⟨(R u84 Z923 84),(R Z5246 u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1947,(R Z6460 u99 99),Z1947,Z1947⟩,⟨(R u113 Z2939 113),Z7680,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4132 u78 78)⟩,⟨⟨Z1147,(R Z5516 u112 112),Z1147,Z1147⟩,⟨Z2189,Z6798,Z2189,Z2189⟩,(R u64 Z3071 64),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4604 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1191,Z5566,Z1191,Z1191⟩,⟨Z2253,(R Z6865 u108 108),Z2253,Z2253⟩,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z4833 u72 72) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1474 29),Z5954,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2515 113),(R Z7248 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩,⟨⟨Z531,(R Z5150 u78 78),Z531,Z531⟩,⟨Z1762,(R Z6190 u92 92),Z1762,Z1762⟩,⟨Z2777,(R Z7547 u108 108),Z2777,Z2777⟩,Z3818⟩,⟨⟨(R u84 Z1025 84),(R (R Z5306 u79 79) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z2023 103),Z6538,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2993,(R Z7748 u108 108),Z2993,Z2993⟩,(R Z4202 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4706 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 (R u84 Z1238 84) 96),Z5618,(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨(R u109 Z2316 109),(R Z6975 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4873 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1497 93),(R Z6002 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),(R Z7323 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3550⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5182 u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1828,Z6272,Z1828,Z1828⟩,⟨Z2828,(R Z7601 u99 99),Z2828,Z2828⟩,Z3882⟩,⟨⟨(R u29 Z1057 29),Z5441,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2057 103),Z6608,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3031,(R Z7792 u99 99),Z3031,Z3031⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4766 u72 72) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1330,Z5773,Z1330,Z1330⟩,⟨(R u45 Z2333 45),Z7056,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3352⟩,⟨⟨Z359,(R (R Z5058 u78 78) u79 79),Z359,Z359⟩,⟨(R u29 Z1565 29),Z6052,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),(R Z7377 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5222 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6424 u108 108),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u56 Z2853 56),(R Z7654 u99 99),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4026 u72 72)⟩,⟨⟨Z1118,(R Z5494 u112 112),Z1118,Z1118⟩,⟨Z2159,Z6681,Z2159,Z2159⟩,(R u64 Z3057 64),Z4394⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4806 u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1383,Z5816,Z1383,Z1383⟩,⟨(R u45 Z2398 45),(R Z7139 u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3427⟩,⟨⟨Z455,(R Z5099 u78 78),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2669 84),(R Z7517 u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3725⟩,⟨⟨Z934,(R Z5278 u79 79),Z934,Z934⟩,⟨Z1962,Z6478,Z1962,Z1962⟩,⟨Z2962,(R (R Z7697 u92 92) u99 99),Z2962,Z2962⟩,(R Z4142 u78 78)⟩,⟨⟨Z1158,Z5522,Z1158,Z1158⟩,⟨Z2209,(R Z6822 u108 108),Z2209,Z2209⟩,(R (R (R Z3101 u92 92) u108 108) u128 128),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,Z5571,Z1197,Z1197⟩,⟨(R u45 Z2297 45),Z6889,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3237⟩,⟨⟨Z247,(R Z4839 u72 72),Z247,Z247⟩,⟨(R u93 Z1485 93),Z5968,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2519 113),(R (R Z7258 u99 99) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3503⟩,⟨⟨(R u76 Z542 76),(R Z5158 u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1789,Z6212,Z1789,Z1789⟩,⟨(R Z2781 u120 120),(R Z7569 u99 99),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3833⟩,⟨⟨(R u84 Z1034 84),Z5419,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 Z2027 103),Z6548,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2999,Z7761,Z2999,Z2999⟩,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4728,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),(R Z5644 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2320 109),(R Z6986 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3318⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4887 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1507 29),Z6010,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),Z7338,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3582⟩,⟨⟨(R Z693 u16 16),(R Z5190 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1832,Z6350,Z1832,Z1832⟩,⟨(R u103 Z2833 103),(R Z7612 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R Z5468 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),(R Z6634 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3035,Z7810,Z3035,Z3035⟩,(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4771 u72 72) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1354 u92 92),Z5788,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2338 45),Z7087,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3373⟩,⟨⟨Z366,(R (R Z5066 u78 78) u79 79),Z366,Z366⟩,⟨(R u29 Z1569 29),Z6078,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2591 49),Z7493,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩,⟨⟨Z900,(R Z5232 u79 79),Z900,Z900⟩,⟨(R u109 Z1905 109),Z6434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7660 u108 108),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩,(R Z4038 u72 72)⟩,⟨⟨Z1134,(R Z5501 u112 112),Z1134,Z1134⟩,⟨Z2180,Z6696,Z2180,Z2180⟩,Z3062,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4812 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1406,Z5850,Z1406,Z1406⟩,⟨(R u64 Z2452 64),(R Z7145 u108 108),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3455⟩,⟨⟨Z476,(R Z5109 u78 78),Z476,Z476⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R Z7531 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩,⟨⟨(R Z959 u20 20),(R Z5284 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1966,(R (R Z6500 u92 92) u99 99),Z1966,Z1966⟩,⟨Z2975,(R (R Z7703 u92 92) u99 99),Z2975,Z2975⟩,(R (R Z4169 u78 78) u112 112)⟩,⟨⟨Z1167,(R Z5527 u112 112),Z1167,Z1167⟩,⟨Z2231,(R Z6841 u108 108),Z2231,Z2231⟩,(R u45 (R u29 Z3121 29) 45),Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4512,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1173,(R Z5546 u112 112),Z1173,Z1173⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z6849 u99 99) u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4820 u72 72),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1411 u92 92),Z5862,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2507 113),Z7207,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩,⟨⟨(R u76 Z489 76),(R Z5118 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1734,Z6154,Z1734,Z1734⟩,⟨(R u56 Z2745 56),(R Z7539 u108 108),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3773⟩,⟨⟨(R u84 Z971 84),(R Z5297 u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1974,(R Z6514 u92 92),Z1974,Z1974⟩,⟨Z2984,(R Z7725 u92 92),Z2984,Z2984⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u56 Z1205 56),(R Z5578 u112 112),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 Z2303 45),Z6927,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3265 64)⟩,⟨⟨Z263,(R Z4859 u72 72),Z263,Z263⟩,⟨(R u93 Z1490 93),(R Z5986 u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R Z7275 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3528⟩,⟨⟨(R u76 Z593 76),(R Z5164 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1821,Z6244,Z1821,Z1821⟩,⟨(R Z2786 u120 120),(R Z7588 u99 99),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3868⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z5429,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u56 Z2044 56),(R (R Z6576 u99 99) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3015,(R (R Z7776 u99 99) u108 108),Z3015,Z3015⟩,(R Z4250 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4755 u72 72) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1309,Z5697,Z1309,Z1309⟩,⟨(R u109 Z2325 109),(R Z7009 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩,⟨⟨(R Z323 u39 39),(R Z4893 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6022,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2558 113),(R Z7362 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩,⟨⟨(R Z746 u16 16),(R Z5212 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,Z6402,Z1837,Z1837⟩,⟨(R u56 Z2844 56),(R (R Z7636 u92 92) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z3998 u72 72)⟩,⟨⟨Z1096,Z5478,Z1096,Z1096⟩,⟨Z2133,Z6660,Z2133,Z2133⟩,⟨Z3046,Z7835,Z3046,Z3046⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4781 u72 72) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,Z5804,Z1360,Z1360⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7109 u99 99),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3392⟩,⟨⟨Z406,(R (R Z5072 u78 78) u79 79),Z406,Z406⟩,⟨(R u93 Z1592 93),Z6088,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),Z7504,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3651⟩,⟨⟨(R Z907 u20 20),(R (R Z5242 u79 79) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1937,(R Z6452 u92 92),Z1937,Z1937⟩,⟨(R u113 Z2921 113),(R Z7668 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4048 u72 72)⟩,⟨⟨Z1144,Z5509,Z1144,Z1144⟩,⟨(R Z2186 u108 108),Z6766,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3068,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1182,(R Z5554 u112 112),Z1182,Z1182⟩,⟨Z2245,(R Z6856 u108 108),Z2245,Z2245⟩,Z3201⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4825 u72 72),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),Z5872,(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u113 Z2512 113),Z7230,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨(R Z510 u78 78),(R Z5126 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1756,Z6182,Z1756,Z1756⟩,⟨Z2768,Z7543,Z2768,Z2768⟩,Z3797⟩,⟨⟨(R u84 Z1019 84),(R Z5302 u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z2012 103),(R Z6528 u92 92),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2988,(R Z7737 u99 99),Z2988,Z2988⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4702 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1228 84),Z5585,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2313 109),Z6956,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3270 64)⟩,⟨⟨Z283,(R Z4869 u72 72),Z283,Z283⟩,⟨(R u93 Z1494 93),(R Z5994 u99 99),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),(R Z7313 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3538⟩,⟨⟨Z618,(R (R Z5178 u78 78) u112 112),Z618,Z618⟩,⟨Z1825,Z6256,Z1825,Z1825⟩,⟨(R u56 Z2796 56),(R (R Z7598 u99 99) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3879⟩,⟨⟨(R u29 Z1050 29),Z5437,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2048,(R Z6584 u99 99),Z2048,Z2048⟩,⟨Z3028,(R Z7783 u99 99),Z3028,Z3028⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4762 u72 72) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1322,Z5706,Z1322,Z1322⟩,⟨(R u45 Z2330 45),Z7029,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3335⟩,⟨⟨Z354,(R Z4901 u72 72),Z354,Z354⟩,⟨(R u93 Z1535 93),Z6036,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2578 49),(R Z7366 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5219 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,(R Z6414 u99 99),Z1863,Z1863⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7645 u108 108),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩,(R Z4012 u72 72)⟩,⟨⟨Z1114,(R Z5489 u112 112),Z1114,Z1114⟩,⟨Z2152,Z6676,Z2152,Z2152⟩,Z3050,Z4374⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4800 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1374,(R Z5810 u112 112),Z1374,Z1374⟩,⟨(R u45 Z2386 45),(R Z7130 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3405⟩,⟨⟨(R u65 Z446 65),(R Z5095 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z6102,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R Z2652 u20 20),(R (R Z7513 u92 92) u99 99),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3715⟩,⟨⟨(R u84 Z924 84),(R (R Z5253 u79 79) u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1948,Z6462,Z1948,Z1948⟩,⟨Z2942,(R (R Z7688 u92 92) u99 99),Z2942,Z2942⟩,(R Z4134 u78 78)⟩,⟨⟨Z1148,Z5518,Z1148,Z1148⟩,⟨Z2191,(R Z6799 u108 108),Z2191,Z2191⟩,Z3072,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4612,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R Z5567 u112 112),Z1193,Z1193⟩,⟨Z2254,(R Z6866 u108 108),Z2254,Z2254⟩,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z232 65),(R Z4835 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1477 29),Z5958,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2516 113),Z7249,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩,⟨⟨(R Z534 u12 12),(R (R Z5152 u78 78) u112 112),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1763,(R Z6192 u92 92),Z1763,Z1763⟩,⟨Z2778,(R Z7548 u108 108),Z2778,Z2778⟩,Z3823⟩,⟨⟨(R u84 Z1027 84),(R Z5310 u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z6542 u108 108),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2994,(R Z7749 u108 108),Z2994,Z2994⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4708 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R Z5620 u112 112),Z1254,Z1254⟩,⟨(R u109 Z2317 109),Z6978,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R Z296 u72 72),(R Z4875 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1499 93),(R Z6004 u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),(R Z7334 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5184 u78 78) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1829,Z6274,Z1829,Z1829⟩,⟨(R u103 Z2829 103),(R Z7602 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3885⟩,⟨⟨Z1065,Z5442,Z1065,Z1065⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6610,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3032,(R Z7797 u108 108),Z3032,Z3032⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4767 u72 72) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1332,(R Z5781 u112 112),Z1332,Z1332⟩,⟨(R u45 Z2334 45),(R Z7059 u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3355⟩,⟨⟨Z360,(R (R Z5059 u78 78) u79 79),Z360,Z360⟩,⟨(R u29 Z1566 29),Z6054,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),(R Z7380 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5228 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6428,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7656 u99 99),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1119,Z5497,Z1119,Z1119⟩,⟨Z2170,Z6682,Z2170,Z2170⟩,(R u64 Z3059 64),(R Z4401 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4807 u72 72),Z141,Z141⟩,⟨Z1386,(R Z5844 u112 112),Z1386,Z1386⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7140 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3451⟩,⟨⟨Z459,(R Z5101 u78 78),Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6120,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2674 84),(R Z7522 u99 99),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3726⟩,⟨⟨Z936,(R Z5279 u79 79),Z936,Z936⟩,⟨Z1963,Z6488,Z1963,Z1963⟩,⟨Z2964,(R (R (R Z7698 u92 92) u99 99) u108 108),Z2964,Z2964⟩,(R Z4150 u78 78)⟩,⟨⟨Z1160,Z5523,Z1160,Z1160⟩,⟨Z2210,(R (R Z6832 u92 92) u108 108),Z2210,Z2210⟩,(R (R (R Z3103 u92 92) u108 108) u128 128),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4656 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R Z5572 u112 112),Z1198,Z1198⟩,⟨(R u45 Z2298 45),Z6903,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z250,(R Z4840 u72 72),Z250,Z250⟩,⟨(R u93 Z1486 93),Z5974,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),(R Z7259 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3505⟩,⟨⟨(R u76 Z547 76),(R Z5159 u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1791 u39 39),Z6214,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2782 u120 120),(R Z7571 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3840⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z5424,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6550,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z3005,(R (R Z7769 u99 99) u108 108),Z3005,Z3005⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4730,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),(R Z5645 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),(R Z6987 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319⟩,⟨⟨Z300,(R Z4888 u72 72),Z300,Z300⟩,⟨(R u29 Z1508 29),Z6012,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2554 113),(R (R Z7344 u92 92) u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3585⟩,⟨⟨(R Z694 u16 16),(R Z5191 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1833,Z6354,Z1833,Z1833⟩,⟨(R Z2835 u120 120),(R Z7613 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R u93 Z1082 93),Z5472,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),(R Z6644 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3037,(R Z7818 u108 108),Z3037,Z3037⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4774 u72 72) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1355 u92 92),(R Z5797 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2339 45),(R Z7088 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3375⟩,⟨⟨Z372,(R (R Z5067 u78 78) u79 79),Z372,Z372⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6080,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2602 113),(R Z7494 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩,⟨⟨Z901,(R Z5233 u79 79),Z901,Z901⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6436,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2859 56),Z7661,(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R Z4040 u72 72)⟩,⟨⟨Z1137,(R Z5502 u112 112),Z1137,Z1137⟩,⟨Z2182,Z6704,Z2182,Z2182⟩,(R u64 Z3063 64),Z4410⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4813 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1407 u92 92),Z5852,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2457 u16 16),(R Z7152 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3456⟩,⟨⟨Z478,(R (R Z5110 u78 78) u112 112),Z478,Z478⟩,⟨Z1723,Z6138,Z1723,Z1723⟩,⟨(R u113 Z2714 113),(R (R Z7532 u99 99) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759⟩,⟨⟨(R Z960 u20 20),(R Z5292 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1967,(R (R Z6506 u92 92) u108 108),Z1967,Z1967⟩,⟨Z2976,(R (R Z7705 u92 92) u108 108),Z2976,Z2976⟩,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z1169,Z5529,Z1169,Z1169⟩,⟨(R (R Z2236 u99 99) u108 108),Z6842,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R u45 (R u29 Z3124 29) 45),Z4504⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21070 ok21070)
