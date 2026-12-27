import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s24329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783709901133471768) (lf 57349) (lf 57349)) (node (lf 1302683) (lf 864777995511398430) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 6125057697579801018376) (lf 855787295240175770) (lf 855787295240175770)) (lf 1990851)) (node (node (lf 1122313) (lf 1008913530592428078) (lf 1122313) (lf 1122313)) (node (lf 8486322024707362447522) (lf 900815588623450158) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027664485213765386246) (lf 108864805060676) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1957999)) (node (node (lf 7526974222789667537028) (lf 7379454313390888255504) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 882790748511567884) (lf 1433647) (lf 1433647)) (lf 130305886871693) (lf 17248821441)) (node (node (lf 86321931657363) (lf 783709903683698712) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 747687708499165220) (lf 31339772796967) (lf 31339772796967)) (lf 6510272597) (lf 3408193))) (node (node (node (lf 1597579) (lf 107212853379100) (lf 1597579) (lf 1597579)) (node (lf 10551816850382935736334) (lf 7895990182247599030312) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548445) (lf 6051207674188580175886) (lf 1548445) (lf 1548445)) (lf 15906676933)) (node (node (lf 92919001325701) (lf 918844280247222339) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751766537) (lf 1008905279020630068) (lf 2751766537) (lf 2751766537)) (node (lf 5436416071) (lf 17181884534) (lf 5436416071) (lf 5436416071)) (lf 16577896691)) (node (node (lf 10671497359) (lf 7527055287578597376016) (lf 10671497359) (lf 10671497359)) (node (lf 4362461225) (lf 891797947900542990) (lf 4362461225) (lf 4362461225)) (lf 16040681671) (lf 3195149)) (node (node (lf 47832447000599) (lf 1008889885857841176) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 1071947981182058534) (lf 135801968418967) (lf 135801968418967)) (lf 778315) (lf 3457357))) (node (node (node (lf 10000343173) (lf 900827139132686376) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 783720898799976492) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 135249863294996) (lf 1564847) (lf 1564847)) (lf 15638257831)) (node (node (lf 13624254603) (lf 5829855753602429288464) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160357) (lf 918844280784126024) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 9076626837863919976486) (lf 114912455614661) (lf 114912455614661)) (lf 16577880247)) (node (node (lf 44531361882121) (lf 918813494458548240) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 1044920335634071572) (lf 1466419) (lf 1466419)) (lf 12396644407632368042000) (lf 3522845)) (node (node (lf 118209782145159) (lf 7527055294175667142684) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655833) (lf 1071964473856475204) (lf 3825655833) (lf 3825655833)) (lf 6241755165) (lf 3539297))) (node (node (node (lf 2617368583) (lf 94563637493795) (lf 2617368583) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 7896125292435443646508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 9002749780780306956310) (lf 1663171) (lf 1663171)) (lf 1049465172316979368)) (node (node (lf 95117487743115) (lf 702640712344371216) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772016811) (lf 882790748243132424) (lf 15772016811) (lf 15772016811)) (lf 15772262603) (lf 17248985325)) (node (node (lf 82814444134824463330082835) (lf 711652309645639704) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 12349300792) (lf 64324987297813) (lf 64324987297813)) (lf 64327135043605) (lf 3162411)) (node (node (lf 3825410057) (lf 6346436652957855711262) (lf 3825410057) (lf 3825410057)) (node (lf 864792845495992488) (lf 140751448268880) (lf 864792845495992488) (lf 864792845495992488)) (lf 843843) (lf 878294295977984016)))) (node (node (node (node (lf 548871) (lf 107212584943640) (lf 548871) (lf 548871)) (node (lf 10478020865789331144716) (lf 7896107270340352737310) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 8560036922513145774088) (lf 4094074925) (lf 4094074925)) (lf 7047258149)) (node (node (lf 79791760605869319544422404) (lf 900827140072210486) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 963865983540953134) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 17181474884) (lf 15503794375) (lf 15503794375)) (lf 1958119)) (node (node (lf 7527046286980976582788) (lf 8264898028930557345808) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 1062934733606715404) (lf 61026049777679) (lf 61026049777679)) (lf 130306960629957) (lf 3195139)) (node (node (lf 99516339658901) (lf 7379508360984463310872) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 1044925283906158628) (lf 65424767508519) (lf 65424767508519)) (lf 5839069209) (lf 3547567))) (node (node (node (lf 1089541) (lf 864780749256523806) (lf 1089541) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 7896026211044618059816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 6125057700878335901710) (lf 4362592287) (lf 4362592287)) (lf 15369543845)) (node (node (lf 110511187435657) (lf 1008916280780783688) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 8265060179407863906358) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528713) (lf 1153012775078117412) (lf 4899528713) (lf 4899528713)) (lf 16577880243)) (node (node (lf 10671480967) (lf 810727103401459728) (lf 10671480967) (lf 10671480967)) (node (lf 532527) (lf 1071941932995690510) (lf 532527) (lf 532527)) (lf 114362766901390) (lf 3211535)) (node (node (lf 84023517546404981246148614) (lf 8264852999531353325596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 891813891691561016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810635) (lf 3539285))) (node (node (node (lf 11074117765) (lf 107213658685480) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 810742496564248620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624304824) (lf 90170020102166) (lf 106115624304824) (lf 106115624304824)) (lf 16577781959)) (node (node (lf 1155085) (lf 6641512492847125954576) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468516) (lf 8265105227498765598796) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614601) (lf 8560226100085774745656) (lf 114912455614601) (lf 114912455614601)) (lf 1112522164304265398)) (node (node (lf 114908697059469) (lf 1008885487811330064) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282405043) (lf 10067337238) (lf 12282405043) (lf 12282405043)) (lf 14027399313) (lf 3522847)) (node (node (lf 7896026202252887867526) (lf 8264952078723155656732) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543145) (lf 936857584546742342) (lf 4362543145) (lf 4362543145)) (lf 14832738461) (lf 3482023))) (node (node (node (lf 4765048839) (lf 1008900885470511148) (lf 4765048839) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 8265105209906579554348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 107763145932836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040960235)) (node (node (lf 112711552835723) (lf 6346391609265000529936) (lf 112711552835723) (lf 112711552835723)) (node (lf 3020201997) (lf 1062934733338279944) (lf 3020201997) (lf 3020201997)) (lf 1679437) (lf 140753327849660)) (node (node (lf 12013723795) (lf 7379454317788934766616) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 13288824902) (lf 134702322573461) (lf 134702322573461)) (lf 7986667591) (lf 3391797)) (node (node (lf 101715094446217) (lf 6420241643651337650206) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 1108013062084804712) (lf 516147) (lf 516147)) (lf 1892581) (lf 878297594512916496)))) (node (node (node (node (lf 1204357) (lf 756694358065217564) (lf 1204357) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 6641602578033813061672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 8560172030501967134728) (lf 12953559213) (lf 12953559213)) (lf 7852564549)) (node (node (lf 92918464454791) (lf 900827140743299136) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241189) (lf 8264961099116549947444) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 135253889826896) (lf 15503909063) (lf 15503909063)) (lf 7449944145)) (node (node (lf 9961448974183116652550) (lf 7084324422609508073488) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 855780147877691534) (lf 140747891376140) (lf 855780147877691534) (lf 855780147877691534)) (lf 8117504253868195217548) (lf 3449251)) (node (node (lf 702645114753925252) (lf 7527136356769936703512) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 1107975678689460260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510256153) (lf 3293509))) (node (node (node (lf 4630585349) (lf 1008913529518686238) (lf 4630585349) (lf 4630585349)) (node (lf 104464276209806) (lf 7896107275837910876200) (lf 104464276209806) (lf 104464276209806)) (node (lf 12953575607) (lf 8560027918612425900046) (lf 12953575607) (lf 12953575607)) (lf 7449927751)) (node (node (lf 7379454313395251101828) (lf 1008918473160097859) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 7896107289032050409536) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 9076626836764408348708) (lf 44535120437257) (lf 44535120437257)) (lf 7852433461)) (node (node (lf 1187857) (lf 7527136352371890192400) (lf 1187857) (lf 1187857)) (node (lf 4362444817) (lf 698140415546802196) (lf 4362444817) (lf 4362444817)) (lf 1712209) (lf 3277077)) (node (node (lf 100615985504407) (lf 6420241642551826022428) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 1098979474550980664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1663131) (lf 3490139))) (node (node (node (lf 13221798021) (lf 783720904101576748) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 7527136367765052981292) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441922744) (lf 129752439291926) (lf 140750441922744) (lf 140750441922744)) (lf 1908841)) (node (node (lf 42333143965709) (lf 684626313834856464) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044936279962452104) (lf 698134917183275016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595131529) (lf 8560181070686570725444) (lf 128106595131529) (lf 128106595131529)) (lf 974953)) (node (node (lf 936828446616682632) (lf 6420169582758764707864) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308953267) (lf 882790749182656534) (lf 16308953267) (lf 16308953267)) (lf 1008921229187940496) (lf 3260709)) (node (node (lf 31337759301653) (lf 7896071240443822080028) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 1098987171132375110) (lf 101717107974297) (lf 101717107974297)) (lf 1843297) (lf 3449251))) (node (node (node (lf 13355786375) (lf 864786796906020910) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 8264952088618760306734) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 134151425392676) (lf 125907571875973) (lf 125907571875973)) (lf 7315497005)) (node (node (lf 95118293082253) (lf 7379409277394614468624) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 140747891343368) (lf 130303739076749) (lf 130303739076749)) (lf 59928551661581) (lf 17248936127)) (node (node (lf 29139004465171) (lf 6715389545532692463640) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 15838961772) (lf 134702322458773) (lf 134702322458773)) (lf 135804116164807) (lf 3359031)) (node (node (lf 828746454143238280) (lf 7895981169550786134046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 1099009161364930670) (lf 1548459) (lf 1548459)) (lf 1876131) (lf 900827137522073616)))) (node (node (node (node (lf 1335431) (lf 783715955829489692) (lf 1335431) (lf 1335431)) (node (lf 990895282651873428) (lf 7895981175048344272936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 90169349013516) (lf 12685058205) (lf 12685058205)) (lf 16443580645)) (node (node (lf 110512261111943) (lf 1008911880586788928) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833174537) (lf 7896071253637961613364) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 135255768875116) (lf 44535120453701) (lf 44535120453701)) (lf 893033)) (node (node (lf 9731956875) (lf 7895981161854204739600) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 738675560569667598) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16040730827) (lf 3211529)) (node (node (lf 810733705035423876) (lf 900803493995544600) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802102669479) (lf 891803996086911014) (lf 135802102669479) (lf 135802102669479)) (lf 794649) (lf 3227975))) (node (node (node (lf 2483200005) (lf 819747494782369827) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 1008898681950863400) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 6051207677487115059220) (lf 12819292335) (lf 12819292335)) (lf 6912794663)) (node (node (lf 1138699) (lf 123151745450051) (lf 1138699) (lf 1138699)) (node (lf 101716168335497) (lf 8265060184905422045248) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047094345) (lf 9076689887159191650340) (lf 7047094345) (lf 7047094345)) (lf 2023543)) (node (node (lf 1140973577) (lf 7527172381168909221904) (lf 1140973577) (lf 1140973577)) (node (lf 532521) (lf 828747553519894548) (lf 532521) (lf 532521)) (lf 5436448785) (lf 3375389)) (node (node (lf 118209782161559) (lf 7379472334386467536924) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 936856485035114564) (lf 3825655861) (lf 3825655861)) (lf 6510321741) (lf 3408225))) (node (node (node (lf 1543577607) (lf 900814488306475052) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 7527172396562072010796) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 6125057705276382412822) (lf 614467) (lf 614467)) (lf 128108608430249)) (node (node (lf 80999653353768227677749252) (lf 6346382602065745772560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 10402988040) (lf 11745468587) (lf 11745468587)) (lf 8560226109437932765320) (lf 958521)) (node (node (lf 114358941221000) (lf 6346391613663047041048) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339638579221) (lf 1071941933532561430) (lf 31339638579221) (lf 31339638579221)) (lf 1089988771729391762) (lf 3211559)) (node (node (lf 3825410071) (lf 918820091528314908) (lf 3825410071) (lf 3825410071)) (node (lf 106115288703145) (lf 1062963871671484496) (lf 106115288703145) (lf 106115288703145)) (lf 17181712604) (lf 3383707))) (node (node (node (lf 11208417415) (lf 918841538044854318) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 7527136368864564609070) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 135251071254566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676941)) (node (node (lf 112710479093893) (lf 8264852992934283558928) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 10403020812) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 100344827939109294114897932) (lf 17181819070)) (node (node (lf 46732801155093) (lf 8264916047727113371672) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 16510050422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 118211594469526) (lf 3440955)) (node (node (lf 237595) (lf 8264925058224903012382) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 9076428662987640897544) (lf 1564827) (lf 1564827)) (lf 1892515) (lf 963877532305375248))))) (node (node (node (node (node (lf 90117) (lf 878297595049787416) (lf 90117) (lf 90117)) (node (lf 1269907) (lf 7896071241543333707806) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 6789140484234552836104) (lf 4362575925) (lf 4362575925)) (lf 1990819)) (node (node (lf 79790579942186610048679940) (lf 900827139937992756) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 8265042160611307880494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 114362363281476) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1958123)) (node (node (lf 7527046280383705464964) (lf 7527028265980833103888) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154436111) (lf 891797947766325260) (lf 3154436111) (lf 3154436111)) (lf 130306155323589) (lf 17248821441)) (node (node (lf 99516071190675) (lf 8264925054926368129048) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796951) (lf 828752501791981604) (lf 31339772796951) (lf 31339772796951)) (lf 712789) (lf 3440961))) (node (node (node (lf 1335443) (lf 1008892084880957468) (lf 1335443) (lf 1335443)) (node (lf 10551960965571011592206) (lf 8264925063722461151272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 90169483231246) (lf 1564735) (lf 1564735)) (lf 15906676901)) (node (node (lf 110511187370117) (lf 918844288233209928) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046766629) (lf 7896071254737473241142) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874311) (lf 6789149506826970382372) (lf 57729796874311) (lf 57729796874311)) (lf 16443662547)) (node (node (lf 11745239183) (lf 783705505637187600) (lf 11745239183) (lf 11745239183)) (node (lf 3154452497) (lf 936833944174329870) (lf 3154452497) (lf 3154452497)) (lf 13624729743) (lf 3244301)) (node (node (lf 30238650327059) (lf 8265105198911463276568) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 1098969578946330662) (lf 135802505322663) (lf 135802505322663)) (lf 1007711) (lf 3539277))) (node (node (node (lf 11074084997) (lf 918826693899681832) (lf 11074084997) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 8264925065921484406828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564831) (lf 17181081620) (lf 1564831) (lf 1564831)) (lf 16577847527)) (node (node (lf 11476787339) (lf 6198790635077291409424) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 1008916274136907848) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 8560172046994641551398) (lf 128106595147973) (lf 128106595147973)) (lf 16577781975)) (node (node (lf 5435957261) (lf 7896125277042280857616) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1062934734143586324) (lf 3691421747) (lf 3691421747)) (lf 14027432137) (lf 3359007)) (node (node (lf 6715326495144419672198) (lf 783712102706954268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 1098986071620747332) (lf 35737953542169) (lf 35737953542169)) (lf 1843421) (lf 3162467))) (node (node (node (lf 4764852231) (lf 94568939421740) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 8265060173910305767468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 9076536757075279380502) (lf 1728707) (lf 1728707)) (lf 128108541313192)) (node (node (lf 112709673787531) (lf 7895909104260166680592) (lf 112709673787531) (lf 112709673787531)) (node (lf 8633859947400709554314) (lf 891797947497889800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 13758980235) (lf 140753864851676)) (node (node (lf 10134659219) (lf 8264852997332330070040) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 12349038648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 102762974726246480931749908) (lf 3244337)) (node (node (lf 84122774184073) (lf 6420223629252828135454) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 1062977065811017832) (lf 864792845495992472) (lf 864792845495992472)) (lf 843811) (lf 774708755769425936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877532842246168) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 1008893184392724510) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 8560117987306438590472) (lf 4094074909) (lf 4094074909)) (lf 7852630117)) (node (node (lf 79791760605869320014209030) (lf 1008906378532118582) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2751782949) (lf 1008901980485746734) (lf 2751782949) (lf 2751782949)) (node (lf 13490512007) (lf 127556637229126) (lf 13490512007) (lf 13490512007)) (lf 16040911023)) (node (node (lf 1171471) (lf 6420241635954756255760) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 1071941932861472780) (lf 96218744414351) (lf 96218744414351)) (lf 121509793800333) (lf 3219847)) (node (node (lf 99516071190661) (lf 8264952076524132401176) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 1062939682415673380) (lf 65424767508503) (lf 65424767508503)) (lf 712729) (lf 3178821))) (node (node (node (lf 872488965) (lf 86867056287774) (lf 872488965) (lf 872488965)) (node (lf 855771350710796430) (lf 7896071247040891846696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 6789140487533087719438) (lf 4228309039) (lf 4228309039)) (lf 1892455)) (node (node (lf 110512261177481) (lf 112155823800387) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825541129) (lf 1008906378532257846) (lf 3825541129) (lf 3825541129)) (node (lf 57729259986953) (lf 7231952429390097743908) (lf 57729259986953) (lf 57729259986953)) (lf 16309182643)) (node (node (lf 11745222791) (lf 8264952072126085890064) (lf 11745222791) (lf 11745222791)) (node (lf 385041) (lf 1098963530759962638) (lf 385041) (lf 385041)) (lf 130855844003982) (lf 3244303)) (node (node (lf 87421443301523) (lf 6346436651858344083484) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 936849887965347896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810587) (lf 3277145))) (node (node (node (lf 13221601413) (lf 1008898686447255592) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 7527091331768779194412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 91269531746326) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577781927)) (node (node (lf 24740957888523) (lf 7084234350616960499728) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044928033423917192) (lf 1008923970718318676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 8707908139066776682552) (lf 128106595147913) (lf 128106595147913)) (lf 7986913385)) (node (node (lf 114908697059465) (lf 8265105194513416765456) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148170899) (lf 738675561106538518) (lf 12148170899) (lf 12148170899)) (lf 15101206673) (lf 3178789)) (node (node (lf 7896026205551489900678) (lf 8264961085922410414108) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543129) (lf 1044943975603830854) (lf 4362543129) (lf 4362543129)) (lf 1810589) (lf 3252619))) (node (node (node (lf 9597689991) (lf 1008900880973979692) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952419553314) (lf 7084360467899201519662) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 108862657576996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943787)) (node (node (lf 86321394720901) (lf 6420178585559972954128) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234853) (lf 1071941932593037320) (lf 7315234853) (lf 7315234853)) (lf 59928820162629) (lf 134156258083004)) (node (node (lf 7748434236364146507923) (lf 7895963151853741735960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 13288562758) (lf 101716973625493) (lf 101716973625493)) (lf 5839052823) (lf 3424565)) (node (node (lf 828746454143238280) (lf 7084324430306089467934) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 140753058881640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925349) (lf 864780748316999696)))) (node (node (node (node (lf 1335429) (lf 878294296783290396) (lf 1335429) (lf 1335429)) (node (lf 103914386137229) (lf 7379472340983537303592) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 8560181037701221892104) (lf 12953559197) (lf 12953559197)) (lf 7852564517)) (node (node (lf 110510650499207) (lf 918839888039215168) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825541159) (lf 7379562419573154644020) (lf 3825541159) (lf 3825541159)) (node (lf 14430036103) (lf 17181573200) (lf 14430036103) (lf 14430036103)) (lf 909417)) (node (node (lf 9961448981879765196806) (lf 7379472327789397770256) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1071961176664260774) (lf 698139315632504846) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8707854109071898132620) (lf 3482023)) (node (node (lf 810733705035423890) (lf 864774696976515096) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101717107957927) (lf 140748495478820) (lf 101717107957927) (lf 101717107957927)) (lf 696393) (lf 3342661))) (node (node (node (lf 1409392645) (lf 774711505823563816) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 8265042157312772997160) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 9002749776382260445198) (lf 12953575599) (lf 12953575599)) (lf 7449927719)) (node (node (lf 7379454317793297612932) (lf 1008918479804039244) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 8265042170506912530496) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028805) (lf 7305793448880598712356) (lf 7047028805) (lf 7047028805)) (lf 16443662517)) (node (node (lf 9346855575561) (lf 864770298930003984) (lf 9346855575561) (lf 9346855575561)) (node (lf 532525) (lf 10403086356) (lf 532525) (lf 532525)) (lf 5436448841) (lf 3162391)) (node (node (lf 118208171548823) (lf 6641602571436743295004) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 891820483057057819) (lf 1515577) (lf 1515577)) (lf 120960373571738) (lf 3539291))) (node (node (node (lf 7231862348606289805445) (lf 878297596391964716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 864785692092792876) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441906360) (lf 134150485868566) (lf 140750441906360) (lf 140750441906360)) (lf 860263)) (node (node (lf 42334217707533) (lf 8264825971336519286800) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400875) (lf 698136016694919176) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 9002902928456405270596) (lf 128107132035209) (lf 128107132035209)) (lf 974905)) (node (node (lf 936828446616682632) (lf 7084252369413516525592) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308920467) (lf 891797948437413910) (lf 16308920467) (lf 16308920467)) (lf 16309215443) (lf 3309861)) (node (node (lf 1677910037) (lf 8265006121918684200988) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719529) (lf 1107994370387132486) (lf 106115288719529) (lf 106115288719529)) (lf 1585320401457348688) (lf 3187075))) (node (node (node (lf 10134610055) (lf 900815593925050414) (lf 10134610055) (lf 10134610055)) (node (lf 100617059377319) (lf 819750795330633774) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840311429) (lf 135250937036836) (lf 125907840311429) (lf 125907840311429)) (lf 15906726093)) (node (node (lf 112710479126669) (lf 7526983229984559317008) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304812884109) (lf 698136016963354636) (lf 130304812884109) (lf 130304812884109)) (lf 100344827885064449117683724) (lf 16577847487)) (node (node (lf 46731190509587) (lf 7084324427007554584600) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 15973179502) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 118211661586583) (lf 3408183)) (node (node (lf 101165338640520) (lf 8264916051025648255006) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548443) (lf 1108016360619688046) (lf 1548443) (lf 1548443)) (lf 1925351) (lf 918813493921341456)))) (node (node (node (node (lf 1597575) (lf 878297595318222876) (lf 1597575) (lf 1597575)) (node (lf 990895282651873420) (lf 8264916056523206393896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548469) (lf 114358605185036) (lf 1548469) (lf 1548469)) (lf 15638241477)) (node (node (lf 84122371432581) (lf 1008911876090257472) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 8265006135112823734324) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528773) (lf 135255903092846) (lf 4899528773) (lf 4899528773)) (lf 893009)) (node (node (lf 96216999387271) (lf 8264916043329066860560) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 747682759824424974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16040730823) (lf 3227913)) (node (node (lf 1237015) (lf 7896107267041817853976) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 936839992360697894) (lf 135802102669463) (lf 135802102669463)) (lf 598041) (lf 3260743))) (node (node (node (lf 4630683653) (lf 864783498371137576) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 7084333445201925619756) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 90169885884436) (lf 12819292319) (lf 12819292319)) (lf 16040927463)) (node (node (lf 1006739467) (lf 123158389325908) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 963875879145603136) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436416009) (lf 1153030367264423972) (lf 5436416009) (lf 5436416009)) (lf 7986667575)) (node (node (lf 44531361898505) (lf 900799095949033488) (lf 44531361898505) (lf 44531361898505)) (node (lf 335889) (lf 882790749048438804) (lf 335889) (lf 335889)) (lf 6510223433) (lf 3391773)) (node (node (lf 118208171532435) (lf 7527046286976412385308) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 936856482887630916) (lf 35737953558553) (lf 35737953558553)) (lf 6510321693) (lf 3473761))) (node (node (node (lf 2617319431) (lf 900827139401121836) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 900814489111822380) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 7231862349700968775702) (lf 680003) (lf 680003)) (lf 128108541542600)) (node (node (lf 81000833945388945089052676) (lf 6641530507245635469328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 738675560167014408) (lf 11611234443) (lf 11611234443)) (lf 1044945627757707400) (lf 860217)) (node (node (lf 1204243) (lf 6420178589958019465240) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1098963531296833558) (lf 31339638464533) (lf 31339638464533)) (lf 7852433477) (lf 3227943)) (node (node (lf 31337759285257) (lf 8265060165114212745244) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 1071971070926241872) (lf 106115288703129) (lf 106115288703129)) (lf 140752589652176) (lf 878285499884830736))) (node (node (node (lf 13355901063) (lf 95663149309998) (lf 13355901063) (lf 13355901063)) (node (lf 127004935774343) (lf 864786791604420654) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026930679425286276) (lf 17181229094) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906676909)) (node (node (lf 112711552835717) (lf 6346436645261274316816) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 738675560435449868) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 114912724082829) (lf 16510730430)) (node (node (lf 29139004465157) (lf 6641611576436974796824) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 16509788278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 135254360342678) (lf 3506491)) (node (node (lf 253979) (lf 7379517371482252951582) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 82472499068936) (lf 1466539) (lf 1466539)) (lf 1990891) (lf 1008885487811190800))))) (node (node (node (node (node (lf 90119) (lf 900827138058944536) (lf 90119) (lf 90119)) (node (lf 1269899) (lf 8265006123018195828766) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 8560027915313891016712) (lf 4362575917) (lf 4362575917)) (lf 8929278100447367282850)) (node (node (lf 79791760533807327459983364) (lf 1008905279020490804) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322021408760414342) (lf 918829987132964910) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 127556503011396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943791)) (node (node (lf 7527046286980976582794) (lf 756683907872915472) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 936833944040112140) (lf 7449468967) (lf 7449468967)) (lf 114912724033677) (lf 3162371)) (node (node (lf 99516339626131) (lf 6715425574329711493144) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930791) (lf 882795697320525860) (lf 34638441930791) (lf 34638441930791)) (lf 5839167513) (lf 3506497))) (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399830) (lf 7527082322370501181480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 114358739402766) (lf 4362592311) (lf 4362592311)) (lf 16443547845)) (node (node (lf 110512261111941) (lf 963880284506996808) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833158153) (lf 8265006136212335362102) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 8560036937906308562980) (lf 44535120453641) (lf 44535120453641)) (lf 16443662515)) (node (node (lf 10671480971) (lf 7895990169053459496976) (lf 10671480971) (lf 10671480971)) (node (lf 385065) (lf 1044920335231418382) (lf 385065) (lf 385065)) (lf 16040648847) (lf 3293453)) (node (node (lf 47830836371475) (lf 6346391615862070296604) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 140748629696550) (lf 135801968320663) (lf 135801968320663)) (lf 104576584825608356753915930) (lf 3178833))) (node (node (node (lf 13221568645) (lf 918841537642201128) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044227608610) (lf 7084360466799689891884) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 8707601874500905631764) (lf 1581121) (lf 1581121)) (lf 16040911047)) (node (node (lf 13624270987) (lf 6346364587667236257808) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160329) (lf 8265105225299742343240) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 8560172056890246201400) (lf 110514274869385) (lf 110514274869385)) (lf 16577781943)) (node (node (lf 5435957257) (lf 8265060158517142978576) (lf 5435957257) (lf 5435957257)) (node (lf 7717969971) (lf 1071941933398343700) (lf 7717969971) (lf 7717969971)) (lf 14027432081) (lf 3408159)) (node (node (lf 7895918115861830975622) (lf 8264925057125391384604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 1107993270875504708) (lf 4362543157) (lf 4362543157)) (lf 15101304989) (lf 3285391))) (node (node (node (lf 2617434119) (lf 94563637682220) (lf 2617434119) (lf 2617434119)) (node (lf 1368103) (lf 963864884029325356) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 91270471270436) (lf 1613893) (lf 1613893)) (lf 128108407095464)) (node (node (lf 95118293049483) (lf 8264843985735028801552) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 936833943771676680) (lf 1417261) (lf 1417261)) (lf 1925323) (lf 140753864851644)) (node (node (lf 12013707411) (lf 6346436649659320827928) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 13154607172) (lf 101716973740197) (lf 101716973740197)) (lf 1761367) (lf 3195187)) (node (node (lf 101715094462613) (lf 7084306415907579953182) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495894168) (lf 1071984265065775208) (lf 864792845495894168) (lf 864792845495894168)) (lf 942147) (lf 878296495001272336)))) (node (node (node (node (lf 1106053) (lf 1008889885857701912) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606868) (lf 8265105202209998159902) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 7305793433487435923464) (lf 4094009373) (lf 4094009373)) (lf 7315693637)) (node (node (lf 79791760605869320014209028) (lf 1008913531129298998) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 8265105211006091182126) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 135253218738246) (lf 127008023060679) (lf 127008023060679)) (lf 1958063)) (node (node (lf 25840603766799) (lf 6641602564839673528336) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 1098963530625744908) (lf 131403384971407) (lf 131403384971407)) (lf 130305886822541) (lf 3227907)) (node (node (lf 99516339626117) (lf 7084369463003828371480) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 1071946881670430756) (lf 65424633159703) (lf 65424633159703)) (lf 6510256201) (lf 3195205))) (node (node (node (lf 1409359877) (lf 107212987596830) (lf 1409359877) (lf 1409359877)) (node (lf 87421510402190) (lf 8265006128515753967656) (lf 87421510402190) (lf 87421510402190)) (node (lf 4228309023) (lf 7231862345302922264590) (lf 4228309023) (lf 4228309023)) (lf 7047274567)) (node (node (lf 110512261243017) (lf 112163272949836) (lf 110512261243017) (lf 110512261243017)) (node (lf 7046897705) (lf 8265105215404137693238) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 7305739405685070168100) (lf 5436416069) (lf 5436416069)) (lf 1108019665060905138)) (node (node (lf 11745353871) (lf 7527091316375616405520) (lf 11745353871) (lf 11745353871)) (node (lf 4362444841) (lf 1107970730014720014) (lf 4362444841) (lf 4362444841)) (lf 130855843971214) (lf 3293455)) (node (node (lf 100615582834835) (lf 7527028272577902870556) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1044936279022436408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728715) (lf 3359067))) (node (node (node (lf 11074183301) (lf 1008898681950724136) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 819749695819005996) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 101165136543766) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15503777959)) (node (node (lf 42333143932939) (lf 7379382255796850196496) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560118005452542083208) (lf 85221278965768) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 9076843020541638803512) (lf 128107132035269) (lf 128107132035269)) (lf 974965)) (node (node (lf 114908697043081) (lf 6198808653873847435288) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 747682760361295894) (lf 16308936883) (lf 16308936883)) (lf 114912724066449) (lf 3195173)) (node (node (lf 1253401) (lf 7379562406379015110684) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 1062958374113345606) (lf 106115288719541) (lf 106115288719541)) (lf 6510338079) (lf 3342711))) (node (node (node (lf 10134560903) (lf 1008913530458210348) (lf 10134560903) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 810743596075876398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 114360215797796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1071986469458493610)) (node (node (lf 95117487743109) (lf 6641539514444890226704) (lf 95117487743109) (lf 95117487743109)) (node (lf 7315234829) (lf 1098963530357309448) (lf 7315234829) (lf 7315234829)) (lf 44535388872717) (lf 17249001711)) (node (node (lf 1220629) (lf 6420241640352802766872) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 13959913552) (lf 134702591025317) (lf 134702591025317)) (lf 7986667543) (lf 3473717)) (node (node (lf 84122707067016) (lf 7379472335485979164702) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564861) (lf 1071986464089030764) (lf 1564861) (lf 1564861)) (lf 1990885) (lf 878307490117713936)))) (node (node (node (node (lf 1597573) (lf 774708756574732316) (lf 1597573) (lf 1597573)) (node (lf 121506572181645) (lf 7527046293573482151976) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581245) (lf 8560226073697495678984) (lf 1581245) (lf 1581245)) (lf 6778560549)) (node (node (lf 92919001325703) (lf 105558753960000) (lf 92919001325703) (lf 92919001325703)) (node (lf 2751782921) (lf 7527136372163099492404) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 135255500439656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909393)) (node (node (lf 87420906365067) (lf 7527046280379342618640) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 698140415144149006) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8707854107422429315212) (lf 3547567)) (node (node (lf 810731505810817156) (lf 7896071238244798824472) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 828753601303609382) (lf 105015777091751) (lf 105015777091751)) (lf 696345) (lf 3162439))) (node (node (node (lf 2483134469) (lf 878296496611885096) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 918826688598081576) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 9076536752677232869390) (lf 12953575583) (lf 12953575583)) (lf 7986798663)) (node (node (lf 7379454317793767399558) (lf 117653516222531) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 918839882737614912) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899512329) (lf 8560172045895129923620) (lf 4899512329) (lf 4899512329)) (lf 16443547829)) (node (node (lf 1140973581) (lf 7896071233846752313360) (lf 1140973581) (lf 1140973581)) (node (lf 368657) (lf 738675560972320788) (lf 368657) (lf 368657)) (lf 6510223437) (lf 3211543)) (node (node (lf 100615582834823) (lf 6715389547731715719196) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 891820488761327684) (lf 35737953558581) (lf 35737953558581)) (lf 1810525) (lf 3318163))) (node (node (node (lf 1105927) (lf 864785697394393132) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 7896071249239915102252) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 135249997512726) (lf 565315) (lf 565315)) (lf 860233)) (node (node (lf 42333143932933) (lf 5829873768000938803216) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154485291) (lf 698139315229851656) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 8560226106682844512324) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 958569)) (node (node (lf 114358941237388) (lf 7379400274593406222360) (lf 114358941237388) (lf 114358941237388)) (node (lf 8929043885775664726162) (lf 936833944711200790) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14430134419) (lf 3326245)) (node (node (lf 31337759301641) (lf 7527172387765978988572) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 140750777180230) (lf 106115288719513) (lf 106115288719513)) (lf 141302345474257) (lf 3219847))) (node (node (node (lf 11208351879) (lf 900827139535339566) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 8264961095818015064110) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026932878649893058) (lf 17181212708) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 15906726061)) (node (node (lf 112711552868493) (lf 711647911599128592) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 698139315498287116) (lf 846771849111306380) (lf 846771849111306380)) (lf 100344827939109294114947084) (lf 17181884654)) (node (node (lf 29139004497941) (lf 7527046284777389129752) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 16375832692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804116066455) (lf 3424567)) (node (node (lf 101165338624136) (lf 7084333437505344225310) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 140753461534830) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 918841536031588368)))) (node (node (node (node (lf 1204363) (lf 900827138327379996) (lf 1204363) (lf 1204363)) (node (lf 8117414155484147122316) (lf 7379481348182792060968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 135249326424076) (lf 12684992669) (lf 12684992669)) (lf 15638241445)) (node (node (lf 92918464454789) (lf 1008913531800387648) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 7527172400960118521908) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 17181818990) (lf 57729259987013) (lf 57729259987013)) (lf 860241)) (node (node (lf 9731956871) (lf 7084333429808762830864) (lf 9731956871) (lf 9731956871)) (node (lf 4362461229) (lf 828747553117241358) (lf 4362461229) (lf 4362461229)) (lf 14027382927) (lf 3293449)) (node (node (lf 30238650343447) (lf 8265042148516679974936) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 1044926383417786406) (lf 100617327796375) (lf 100617327796375)) (lf 12691792315561036808216) (lf 3293511))) (node (node (node (lf 4630814725) (lf 878307491728326696) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 7379481350381815316524) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 101165002326036) (lf 1564855) (lf 1564855)) (lf 16577798375)) (node (node (lf 9597722763) (lf 1008923970718318659) (lf 9597722763) (lf 9597722763)) (node (lf 128104447402121) (lf 1008911876090396736) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 8781695104366632828964) (lf 57729796874249) (lf 57729796874249)) (lf 13798700558169410289718)) (node (node (lf 5435957263) (lf 7896107262643771342864) (lf 5435957263) (lf 5435957263)) (node (lf 532497) (lf 891797948303196180) (lf 532497) (lf 532497)) (lf 53331750363153) (lf 3440925)) (node (node (lf 118209782145171) (lf 774704903452196892) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 1044942876092203076) (lf 4362543159) (lf 4362543159)) (lf 6241820749) (lf 3490145))) (node (node (node (lf 4764803079) (lf 918828892922937388) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113757855906) (lf 8265042159511796252716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 7305649325995941199894) (lf 1614019) (lf 1614019)) (lf 128108541542568)) (node (node (lf 81000834017446539126980612) (lf 7084252365015470014480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 747682759421771784) (lf 15772000427) (lf 15772000427)) (lf 1044949476249747592) (lf 1693418338862825528)) (node (node (lf 1543675923) (lf 7084261376612771282968) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 11007123492) (lf 64325255864357) (lf 64325255864357)) (lf 5704818709) (lf 3309863)) (node (node (lf 1677893641) (lf 1008892084881096732) (lf 1677893641) (lf 1677893641)) (node (lf 101716973658265) (lf 1098992668690514000) (lf 101716973658265) (lf 101716973658265)) (lf 843877) (lf 878287698908119056))) (node (node (node (lf 13356032135) (lf 963877534318641198) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 7896071250339426730030) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878448541828) (lf 114361557975096) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15906480301)) (node (node (lf 112711552966797) (lf 6420223621556246741008) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 747682759690207244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130305886871749) (lf 2105569)) (node (node (lf 46732801187861) (lf 7084333434206809341976) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 2097307) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135254360244374) (lf 3350935)) (node (node (lf 221203) (lf 8264961087021922041886) (lf 221203) (lf 221203)) (node (lf 1466523) (lf 135249057988616) (lf 1466523) (lf 1466523)) (lf 1925315) (lf 1008913528579162128))))) (node (node (node (node (node (lf 155655) (lf 83568521404440) (lf 155655) (lf 155655)) (node (lf 1286173) (lf 900806792530427934) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 6789149491433807593480) (lf 4362575901) (lf 4362575901)) (lf 7047258181)) (node (node (lf 79791760605864921497911300) (lf 1008913530995081268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 8265060175009817395246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 135253084520516) (lf 14430052551) (lf 14430052551)) (lf 16040943791)) (node (node (lf 7527046286980775231620) (lf 7895963147455695224848) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468943) (lf 1044920335097200652) (lf 7449468943) (lf 7449468943)) (lf 130306155323533) (lf 3187075)) (node (node (lf 86321931657349) (lf 7084360455804573614104) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 891802896575283236) (lf 31339772698647) (lf 31339772698647)) (lf 794711) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 878297595452440606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 7379517376979811090472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 135249460641806) (lf 4362592303) (lf 4362592303)) (lf 16443547813)) (node (node (lf 92919001391241) (lf 1008916274136809539) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999397) (lf 7896107283534492270646) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047028807) (lf 9076545771971115532324) (lf 7047028807) (lf 7047028807)) (lf 16577880275)) (node (node (lf 11745222795) (lf 8264925050528321617936) (lf 11745222795) (lf 11745222795)) (node (lf 4362461201) (lf 1062934733740933134) (lf 4362461201) (lf 4362461201)) (lf 130855844004038) (lf 3162383)) (node (node (lf 47832447049751) (lf 6420178592157042720796) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 882806692436803640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810643) (lf 3391829))) (node (node (node (lf 10000375941) (lf 92369916166184) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 7527082324569524437036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 9002893894868871446548) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911015)) (node (node (lf 7453250302387237781643) (lf 6420151563962208682000) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 1008918473160163404) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035271) (lf 9002893914660080746552) (lf 128107132035271) (lf 128107132035271)) (lf 16577650871)) (node (node (lf 79724190736521) (lf 963849490866536464) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 10403102742) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15101206729) (lf 3440927)) (node (node (lf 7896026205551489900690) (lf 7379508363183486566428) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825639449) (lf 140750642962500) (lf 3825639449) (lf 3825639449)) (lf 1810637) (lf 3457393))) (node (node (node (lf 4764917767) (lf 963877534184423468) (lf 4764917767) (lf 4764917767)) (node (lf 30239724216359) (lf 1008900880974118956) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 101166076067876) (lf 46734412161093) (lf 46734412161093)) (lf 1925227)) (node (node (lf 112710479093899) (lf 6198817656675055681552) (lf 112710479093899) (lf 112710479093899)) (node (lf 3020251149) (lf 1044920334828765192) (lf 3020251149) (lf 3020251149)) (lf 1663115) (lf 140753864720572)) (node (node (lf 14161191059) (lf 7084306412609045069848) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 13154345028) (lf 134702322573477) (lf 134702322573477)) (lf 5839151175) (lf 3375413)) (node (node (lf 101715094462601) (lf 7379454321087469649950) (lf 101715094462601) (lf 101715094462601)) (node (lf 499763) (lf 1099005862830047336) (lf 499763) (lf 499763)) (lf 106994141370981130044981282) (lf 783715955024183312)))) (node (node (node (node (lf 1138821) (lf 1008913529116033048) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606860) (lf 6420241649148895789096) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 7674728314962298044424) (lf 12953559221) (lf 12953559221)) (lf 7315693605)) (node (node (lf 84122371432583) (lf 900825483422752832) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 7084369478396991160372) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 17181491270) (lf 118210990497927) (lf 118210990497927)) (lf 909421)) (node (node (lf 81604190059559036492267526) (lf 6715389541134645952528) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 1107970729880502284) (lf 131403384938639) (lf 131403384938639)) (lf 8707854109071898132676) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 8264961083723387158552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 1098968479434702884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 794709) (lf 3227973))) (node (node (node (lf 2483101701) (lf 1008893184392585246) (lf 2483101701) (lf 2483101701)) (node (lf 104464276209814) (lf 7527172394363048755240) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228243487) (lf 7305649321597894688782) (lf 4228243487) (lf 4228243487)) (lf 7047274535)) (node (node (lf 6198790635083801870468) (lf 1008918477656555596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046766601) (lf 900825484228100160) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874309) (lf 8560118002699601379364) (lf 57729796874309) (lf 57729796874309)) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 8264961079325340647440) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 368681) (lf 140747891392526) (lf 368681) (lf 368681)) (lf 130855441318030) (lf 3490067)) (node (node (lf 118207768879251) (lf 8264898035527627112476) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1071957876786708536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728667) (lf 3391835))) (node (node (node (lf 13221666949) (lf 1008913530189774888) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 8264961094718503436332) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922748) (lf 108861718052886) (lf 140750441922748) (lf 140750441922748)) (lf 9076870068535266164902)) (node (node (lf 24740957921293) (lf 7526956208386795044880) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044936279962468488) (lf 1269883) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455598217) (lf 7674737355146901635140) (lf 114912455598217) (lf 114912455598217)) (lf 7986913337)) (node (node (lf 79724123619464) (lf 6346382606463792283672) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 828747553654112278) (lf 12282388627) (lf 12282388627)) (lf 123709085524113) (lf 3227941)) (node (node (lf 13745439023113) (lf 864776895999770652) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974313) (lf 1071965573368102982) (lf 101717107974313) (lf 101717107974313)) (lf 6376054815) (lf 3424633))) (node (node (node (lf 11208302727) (lf 878301994572759086) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 7896017207143898185774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 127554355527716) (lf 112713432342661) (lf 112713432342661)) (lf 1941613)) (node (node (lf 112709673787525) (lf 7084261372214724771856) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 1107970729612066824) (lf 59926403915789) (lf 59926403915789)) (lf 59928820162573) (lf 17249001663)) (node (node (lf 15944596496403) (lf 6641602569237720039448) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 15570526312) (lf 134702591025301) (lf 134702591025301)) (lf 65426780905495) (lf 3522869)) (node (node (lf 101165338640532) (lf 774706002963824670) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548467) (lf 1099008061853302892) (lf 1548467) (lf 1548467)) (lf 1876163) (lf 900809545336029200)))) (node (node (node (node (lf 1204359) (lf 878296495806578716) (lf 1204359) (lf 1204359)) (node (lf 990878240020267148) (lf 774711500521963560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 78074720927756) (lf 12685058221) (lf 12685058221)) (lf 15906709733)) (node (node (lf 110511187370119) (lf 107215269298240) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046766631) (lf 864790090139303988) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 17181769832) (lf 1646665) (lf 1646665)) (lf 7315726417)) (node (node (lf 96216999387275) (lf 774698306382430224) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 10403037198) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14027415751) (lf 3178761)) (node (node (lf 810733704834072708) (lf 8265006119719660945432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 882796796832153638) (lf 101717107859607) (lf 101717107859607)) (lf 794697) (lf 3211591))) (node (node (node (lf 4630618117) (lf 783718705078321192) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 8265060171711282511912) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 7674728318260832927758) (lf 1581247) (lf 1581247)) (lf 7986798631)) (node (node (lf 7379454317793767399556) (lf 117660831105108) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 7896125303430559924288) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 8560181053094384680996) (lf 57729259970569) (lf 57729259970569)) (lf 134706416615604)) (node (node (lf 44531361898509) (lf 8265006115321614434320) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362412049) (lf 747682760227078164) (lf 4362412049) (lf 4362412049)) (lf 53331750395921) (lf 3326231)) (node (node (lf 118207768879239) (lf 7084324429206577840156) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 891820486613844036) (lf 31339772813337) (lf 31339772813337)) (lf 6510321749) (lf 3375457))) (node (node (node (lf 1006706695) (lf 900814494413422636) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 8265006130714777223212) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 17181098006) (lf 581699) (lf 581699)) (lf 860201)) (node (node (lf 42334217805837) (lf 6198808649475800924176) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 698140414741495816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 9003056050843736145988) (lf 936859236700815496) (lf 936859236700815496)) (lf 7852597305)) (node (node (lf 114358941237384) (lf 702645110390882328) (lf 114358941237384) (lf 114358941237384)) (node (lf 1482805) (lf 1044920335768289302) (lf 1482805) (lf 1482805)) (lf 16309182611) (lf 3162407)) (node (node (lf 1677910025) (lf 900805693018800156) (lf 1677910025) (lf 1677910025)) (node (lf 101717107875993) (lf 1044949473161969744) (lf 101717107875993) (lf 101717107875993)) (lf 15101296848) (lf 3416479))) (node (node (node (lf 13355835527) (lf 918829992434565166) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 7379562416274619760686) (lf 127005338443943) (lf 127005338443943)) (node (lf 918844288368394372) (lf 127554489745446) (lf 918844288368394372) (lf 918844288368394372)) (lf 130307900154029)) (node (node (lf 95118293049477) (lf 7895918111459421437968) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 698140415009931276) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 100344827939107644646129676) (lf 17181884606)) (node (node (lf 46731190542357) (lf 774702704428941336) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 16509747227) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 135254360342726) (lf 3391803)) (node (node (lf 1269787) (lf 783713202218582046) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 140753998405750) (lf 1564843) (lf 1564843)) (lf 1892547) (lf 79170474893328)))) (node (node (node (node (lf 1335435) (lf 85767544659996) (lf 1335435) (lf 1335435)) (node (lf 1302559) (lf 783718699776720936) (lf 1302559) (lf 1302559)) (node (lf 1548461) (lf 6051198666989325418510) (lf 1548461) (lf 1548461)) (lf 16443613413)) (node (node (lf 110510650499205) (lf 918844280247222307) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825541157) (lf 900818887158333492) (lf 3825541157) (lf 3825541157)) (node (lf 40136939708425) (lf 135256305746036) (lf 40136939708425) (lf 40136939708425)) (lf 1657385143260479568)) (node (node (lf 96217938927759) (lf 7379481334988652527632) (lf 96217938927759) (lf 96217938927759)) (node (lf 385069) (lf 882790748645785614) (lf 385069) (lf 385069)) (lf 16040730767) (lf 3326217)) (node (node (lf 47830836387863) (lf 963853888913047576) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418983) (lf 1062940781927301158) (lf 135801968418983) (lf 135801968418983)) (lf 761931) (lf 3342663))) (node (node (node (lf 9463472261) (lf 900812295390167080) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 7527055302971760164908) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 114359142055956) (lf 12819226783) (lf 12819226783)) (lf 15638257863)) (node (node (lf 11476770955) (lf 5756068777307456864272) (lf 11476770955) (lf 11476770955)) (node (lf 101716168319113) (lf 8265105220901695832128) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028745) (lf 8560118003799113007142) (lf 7047028745) (lf 7047028745)) (lf 16577880279)) (node (node (lf 1140957193) (lf 8265042144118633463824) (lf 1140957193) (lf 1140957193)) (node (lf 11215908652483279650832) (lf 936833944576983060) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 6510223377) (lf 3473693)) (node (node (lf 118209782210711) (lf 8264916049926136627228) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 1062957274601717828) (lf 3825655849) (lf 3825655849)) (lf 6241820701) (lf 3514795))) (node (node (node (lf 1543626759) (lf 918841537910636588) (lf 1543626759) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 918828887621337132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 8560027923010472411158) (lf 1630403) (lf 1630403)) (lf 1049465172316979368)) (node (node (lf 86321394720907) (lf 7379400270195359711248) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452171) (lf 828747552714588168) (lf 11745452171) (lf 11745452171)) (lf 1679563) (lf 1007731)) (node (node (lf 3422740499) (lf 7379409281792660979736) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864341) (lf 11141341222) (lf 64325255864341) (lf 64325255864341)) (lf 7852433429) (lf 3326247)) (node (node (lf 3825410069) (lf 8265105201110486532124) (lf 3825410069) (lf 3825410069)) (node (lf 106115288604825) (lf 1107999867945271376) (lf 106115288604825) (lf 106115288604825)) (lf 827427) (lf 756694357259911184))) (node (node (node (lf 7305658333200028598407) (lf 1008901980485607470) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 8265006131814288850990) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 135252279214136) (lf 1630279) (lf 1630279)) (lf 1067481769849749676)) (node (node (lf 6346382602072256233604) (lf 6641584550441164013584) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 828747552983023628) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 112713566560397) (lf 2105537)) (node (node (lf 83418980840614172431630340) (lf 7527055291976643887128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 2097275) (lf 1499191) (lf 1499191)) (lf 1108003719927611542) (lf 3375425)) (node (node (lf 1286299) (lf 7527136360068471586846) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 17180983304) (lf 1400987) (lf 1400987)) (lf 1925283) (lf 878294296514854936))))))
set_option maxRecDepth 524288 in
private def p24329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9be11a826e874b04cc043428780f208ec1d282869c3318b42414d0f8476343a70bc02d03ba0222093c127004d38562b584849b6f08d46db4d0f872e343a709c62f1b85384609f80869b9f192c6e74e0f8d1a3502706c78d011138160f48e049c1735ec0414e0988be01ec2ba84949c0f137c2d947278fa61c9a702c0410165380e05c81109ba318fc6e8417f82ba074c2ae803b02fd370e11a82951b8536e62b58db89c03185c0454dff8bba120a6fec71f0efa1e7c240c457090136e622b82990c7236e46fdc3871b8937e6364837f1b7f01a46df8dc49bef08ec6874df583c602ca6dec0691b7936fe6df875e9be718646b447558c7a1d5223dc45d08f537c631c806908ae0f042c58dc51b7336e42424def890637b6088872b0f3137ae30c8de98c7a19721c4c641057a13441c44de7807615740ae846d03521e2c399c7d30e6537962d685768a171174025850a9b7b36f46dc808c9b8337040444de389be14aa046c235011937861b781929bbf1aa42004ddd8bee17e40134ddb88ae0e346d88dc51b7336e43ce4dd988be185c02584c30a17143423c44ff8a1613fc2d94dd18c3637426ebc5710b653756318848287470174241439f873e0e8c2004dd38bba35c23e6c77d0f990a1611d82848713186c330408d8c6e0e22045c6690cfd0006045800101193746261865a9b9f0e641424dcd8c7235c26e5c73b0e8935ce29281568f1b35cc3c64dc98426065a6e3c0310ab5371611a863904dd34f63208d3c9b870c0c1364dc18e3e36fe3be879f1b0936f622b86350ad212126ddc443045d36e63da875c9b6f0c14136455b88aa18442ad846c9ad7117c2628d6a9b6b1a8431286049b6715742364cef88ba33ba032c38d00c936c631a856f090936be044871d8f6a1c721d7c64900e212521d6c3ad07ea0eba6d6c6190cc1019611a80649b5710dc68247cb8eb61cae3e5872a9b53004400681c286fb08d414c826d1af60222032c62f00ca09ba1bcc37d07de0de26d3c4870aed343e03e8d0e9a3f110468f41cb899a186c32d41c78396005c0e34da589be14a20c7c163031d03162968527018a04ba6d1c0bd01fd368609280269b3f1a042934d9d88720e9a6cdc603004d36660b181c4848f08cc01a82ef048d365e0b181949b2b02f40974d93817a040a6c8c6a10d6d363e22e86210a1a11f23e8c23b050f192c14347758fa21dd26c6c2f705fe0b6c0804231887e08c210dc1ff0435362e05e81009b1308140ff81009b0f08f416d80269ae301746b84389871209ba3cac7170e0f1c1c3ca84829b0b18e4241c457090511d622e84749b07115c03484849b030d242004d7f87e60ffc17a4d7d8476191c3024d7b8eae1c5a6bcc4d10cb535de0358c1a97f3050c0a28bf89aeb021c3a6c74d1ae71f5438c47638f961d8a3d2cd610f4935c622b8483010e35be3ca87d30e2d35b616c83109ad7011423d4d698c7619726b3cb790da62d826b2c2331a16092a3e7c407088d1c4638887ce88d711542354d638e9635863e9879498ef358463b828b18dd3586151829718c9357e2d585b10a21357611982469ab701ac03885289ab318ec32d4d5796f21b445b74d5588aa181c257846a9aa71c8c3a74d5189be1442612c6a30b65306e16c80c3025d305e60b8143026a309260bcc17027a306a6a7c1630321042622186f8820b04140078108836310ec0d84d4d8d8e1bda6a5c1fb085a0674112459f8f7a1efc3c2422f840208ba27cc4370e021bdc32184150b861ba4334819889e713cc2cf84f89a931c046a3c4370df135162e386e888a7139434186f907ee19b20ccc6e70dd21a8430f86048327064c008819888a308e4021862706da0afc13040b788a60fb422840b5816e003405a4d43809e11da385c7190e13002c385870889f7030427d81029a83110437d4d3f8c3611d269ec23b072e0aec1424d3b8c12091a69cc6190cb934de1a884009a6b013c0ca4d3388ba08e402880268a131884284847c9a63145c2b985b29a5f2ca42d94d238c52014423c47918f6a1e423e2c7d50e991d5635086c88e1f1c3c3aa40c7840a031a3d5c7c50f551c563a485d30e2a1f023a1cd230e8534b63db85d29a570a1c323864b0df534a611d82869a4f05a40e14d2582c6070a691c7d90f6d348616c83168463080409682309a3f1a3437c4d1d847619341434d1b8826113a68cc78f0e471f2c3914d17882a113a68ac1ff0b960872398c7c50e61344e37f867d14ad1dbe38a876e9a231f543c64d0f8c9a0a12686c73b0f71341e0ff8d069a171e443da875299bf171c28a476b8b92337a39ec76b0fa21cf2683c5cb1a0d342616c8cfa9a0f108410d47c785b20c4a332c63d0cb5198e33185e90cc91c4e38987c69a0b0f6c6714d0387f60c6a680c23d047e100267fc2d905f533f620f867d0dd51d863c0873b8fae1cea16bc7070ec20b5a67dc24d082e0bd23b4c7d70ed11fc623084630b651fbe3f887ef004d33e61a48cf785b2105c2004cf586660cf44894cf38832062410c4cf186860e420d8c201036208ba677c62508f51f0e3a587578fa61d5a3c3c7150f0d179e38387c30bcd33b60b1802699d708041184ce98efe339e3ec874299cb0f64671c40f0891338620b82f699bf07fc07e841d043508660ff821899bb07e42dd84070419336e0fd85cd0852089266cc0ad03e9) (q (ReplayFast.packedGroup 6 0x37e24fdce33195a1b4c4fd8cbb154f1bb42964a278d3a31b24fdc0611be232e24f3cd611b090f5633487b2875f0ebc03783d51c620af405a80b3007e05524cdc0371c6d0ebe6118c65075e0f546558c21189236143cf875f0c72018c4cd822d13ce0dfc4fd4a098c2211b24cdc99b144e069c4fdc30304e10ebe1d78e4318d5279e4f38a09033a2a9a4f3c1a1033e27ea1d7cc23195630841d78ac507aa316c63b89e698b70ebc61082891c69289e116895e93cf289c704896992d228c40cf89e6944f25a451881a1144d3166181826c8017002c0884c31808a186c23c4c2d86061f2a614c63d0cc130866368e1300e2344c71c4c1f882608622ebc61b0c32316c63084958076156a1eac3d5196a125465585d7014e198a558c29318cd16062b48c6287ab16046558495196a01bc2eb80a7183e14b4323828507aa31245588c6a983f319c6248c6b0ad628c41568c6e8b0332d424a8581007e32ac71381e918b2308460f8c31185230bc31780690ad612143cb8d110f12379c6164c59996a12546558c6d0bae029c62e8cb6958b2b1462c4c5d98ca2b142b58c7714612b160308c5d18be0a5c6f845d798da175c7258e450a7e2b12713ccb5092a32ac7244dbf870e36fa6e1c34b02d532d60388d13075f0ebc71d449598da125465a8e3e99670af403780b0996308ec0134495892a160401f8da508ed12562c0803f092930ee6e18caf052e328a49fc5dd08d5002e395800a8b03308c63685811c4e32cc72645819c4e30ec636893f196605542c04c3b9c4e32ac03883af1a5630ec0f48cb09877312402f8c6f187631a460c8c650f1205740198455017608d47154cb3996632d60388d131969379e36a8de69c9b31b449f8e43195605547254ab18ad628c419c8ab09c9724f4722cc6b0ad63122713ce451c4d39266328c671c920e1c6244e499c920a6c6374e499b7e31aa713c0451c4e11ec23b8e478c423882722c045092b01c424a4e4380e2344a720c0450c3611ea704c43b0455138e27180c69bff2e1c2d94d4989da11aa69dcdff08d532ae6a48e4100da34ec6898cab007e38246364e4180da34ec6898cab008a38fe6598c6c9c571c143c54d3b9a7635260368cab0022352269dcd3b18da32ac022803f196a382604d8581127f308c09b8c188b0324f42eb893f0b0224ea69dccab002201b46a4864903ce32c67158cb0996b12e42568cb4995738240368e3f00da34ec6898e0918da0a2415e82c5194630ac65680611be21264655861b1b4a11e271ec061060618bc1364495892a17a423d4d3b9c1201b471e8e3f18da34ec1448c67057238d271fc0b303ce319a71ec6491c7731bc3688c729c7312e46374cbd8d3a1a5465e4cb199621b446574e3789da3552704c06d18da382405981e31c56344c2968e130c76197c61d83b30c361864634837918e215741af8a9e9c1301b41448e091c620af46898e35984631ac6328e3380c637c26edcddb1b0938c67168c6c9c5f188423c4e2d8d3a31ba715c6db18dd38a62d685289c130ecc0368c6d1c12344c709c4a118d538261648d2b1a7537ee06f80269be3361431c83031bb5379e23d862518651f2e08887cb04d9376e3cf875f04d9370e1568293194936e63238282996712b42508cb2996f1a7465b4db586fe071a6d8c44319d535260e281c9087633aa69dc4b9094232da695c64d0929344e31f84948baf389c2eb47d983a6379a1bec05b06f91f5e37e8d128fab166c6f847d380d236e23e4c23b1a551efe22e8e2a8f7b015c70947b580b6370a3d9c45d1b691ec60348dda8f5f115c6d847ad80d237ea3d0c2331a7513e627c8d48841b07e4106422183f60882113c1fb044d09161198244849708cc12542438466090a124c2330491083e0fc820e842307e4108420983f20822105c1f9041511a622a8468845307ec114422583f60892111c1fb044509c611a827084d308d4134448588ae1212136c23504d909ae11a826a8f1312cc71447498f121d223a0c7890e811dde3df877682c31efc0b0477d8f7e1ef238fc77d0e3d1e763da879c8e5b1ed439647258f6a1c923bdc7c90f411d963eb87648e1b1f5c38647798fb21de23b8c7d90ee10d1e3ea83468e431f5439047058fa61c122d2c7b30b491de63d685a48eef1ec42d247658f5e16921f5c77b07d51cbe3bc83ea8e1b1ddc1f543478eca0d1a0b0c72f02c1002e386800a8e0b1c140054dd580c637526e2c0691b890ebe22f83ae848f183c1234d8580d236126a1c45d1a85142622e85089a7f117469f416b840605aa171c23d05c50a0e11d8282850308ec140421783fe085a10ec1ff0439098e11c826284c308e4130425d8472097212fc23904bd09fe11d827e88ef117423b447d88ba11f224ac45f09290d5611f83548ab3118c2ac422d840208b2115c201045511e622e84788c9319247044d3d80f234f26a6c43d1a99347603e8d1c9a4711746914cfd8b8e33f2715c50508f10bfe1fd83f70751045608a802685f30be41f882fe9b6712cc6d94e29807636ca713c5a90a51142e310850a99f310e467c4e2586ae0652711c06f0572373a3afc77d0ebd0e4e1c984009c43137c28947cd8c8619a430247378f9a1cda70fc5ad0afd387611d83990c960a026e7c23b1b9d1e9e3eb87a69b6711543038db29c2b115c70a4e1b82ce16ca236c45508d9) (ReplayFast.packedGroup 6 0x13c45c2825f056e3c4634c8bbc9e1f2bec12f82b71e1b1a645834f0b8d262c2a429c203040a214c42880269e130bac57d4f0781123a3c02e8af30a3a2c0a730c64d00fa398212ec36d04b93c1606b820e9e070f740f84f018eea1e0a77fc23d04760c4277ecd07008e3b7a773c3711dcd3bee16f83169df31acc35a8604887710ec0df822e8beb17d42f486b69def06cc1174ef58b763bba686c5bb1dde34342e94ef38c4a38e423d80f904393bc62d6857a9c3f387c2974eef881a033c1074eed89be1452775c11d092614b2774c4210dcd3b162e58ec49dbf172c76f4ee78c4e098a772c5cb19e50c66346831586320fdc18a4ed388323b4a771c27307593b563638ed49dc306dc0f945c58b8a33ca2edc5c30dfa176a76fc42104313b762108d070a0e351276dc0f3042d1c0e2e187029db3192c1404ed78aaa05aa2a5c5c30a953b560dc83aa889b10dc37f844c818f139c0634ed383123452768c4331a0939c630f8e710cfd1c0e38186e89d9f059c353c6a70ab13b362c789989a4b0e5c03c8d249d971aa473f4ec98a8a0552763c6270c461baa762c4210dd13ae62738eb89d8709f46ce4ec1883a03c468a8181030e023c0538d871d653aee0768eba9d7f0b64091868d08820c5a75ec6410cb53aee07080269d73046406347a98c4211ea3b7c3630ede1ea22ecc6fd0bb13ade132838e845310b42e781a70d7608a41c88eb58eea1d1a759c0f11a2a0bec17a81870c460982758c4371d5f104437f844e9d5b1b8417b4eab849a0dd2754c0f11a0d152e2a585da9d4f01d40134e9b887e3a6a752c17504193a8e1bd8ea187f60bda380c701089d3a7e2d084f499c7035c2338e9f19c613ca74fc4090b7a035c74ec17d04213a6e08f8cea9d330f7c05b4ce38ef61cfa1e6c431079a338a74bc27306213a5630e825c9adf016c2548639011235bc2424e938c2a32d26ccc1e31b313a4672184cb037202ca721c4cb1c853a3e02b813901053a360ed8cad0e9a0002745c03d1bf2342c2ad4215808e065c0ff82150b6533b60398cec9d1305140004e878c7209b2742ccb5027e35d2741c5dd04d93a0638e80009cff05941aa4e7d84c603f40c94e7b805e04fc6ba8e589cf304fc00045418a821c6273bc63b1ceb187432f4e0d80620784706855a9ce705644814a098ac228223d2c0750f4937260238dc9032e34046fd4e718bf61ada737c1a30e1139b628d851298bf00b425a8c5e9cd70d6c1214e698542184c1b080831ccf1d341244e27809a389a611c6151845399630c82bb1ad1398e24b865a8d4b1a941aa4dc9808e3722730c62900a224f272fc079072e0a1272ec04d0c4e0dc41304e5b827235c272cc6091969395e314805108f91c363868781088d19ae0158d7085c719ac17145eb8bf617ac35b43a58056015c1d24e5582c60dac0ca4e538566343a728c62900a211ea727c4e908d539360f080009c9713043df4e498c2a317a722c61508d6357427482e51b2538fe30d84cd0f7d38ee0288c449c73013c67747bf80961efa71bc0311ae134fe2748d3e9c6b184c65a4e31898611ea622c2b7188938b630d8d128a47148c2d94db78c6636da715c2e901b9389e160861d06d60982712c6330f6937e61ae8df89c47186432d4e1589d2384e30a846a9bf3184c1244d498c2a35226f3c631005605046b844e189c219b262dc55d18b536e6319826c9b6b19043304d1980f23112689c4c308f133e63268282997700ac0998cb980ae37546b78084945f13b45174cb780c232a265ac03505d23572656c03b19570d6c1244ca9817604d46164ca7869210e41d54c71882e33fa637c61d099618fc3304c6b835e05aa634c2c3008601bc6224c678c3a097a632c61b1ad5318e01e861518be0d6c630c7930e1e092262fc55d08d931764f3874a98b718546ae8d0b08d93116320861d127b0a14141826119f2097a478c93d119a067c4784c3b8c52097a61cc7c507720922619c071099602c2617c04509a202c2514c3b3075a0e1c5144c23807a38941244c218c5e0a741364ab18c7201a41828dda954f00ec61749fb8c9a048c14147ab861e191c694411582c604546cc47a5861e36e23afc0671c291d560318dd5060e37b22c0c34906e51506688846a875f0b843024113822631b41d782b91c4631cc71686410d9a34e463843af8b0211fc63386d30f490e362d8852884e311fc296421f886e113a089cc2318ca31b409e85810a820ebc24b821f09a231a40318d850f3e1d7c31c830304e20dfc3cc872b0226044400187971a22156c624838d0ea9087e1d784970b0238cc14b8c6e8227087c089479b8c1a02ec01b82ed01ba34642354581875e30cc718421f843e36d4138454198ca31b409e83af0152073455384970b02079c0f48e31099613446358d850f361eac3cb8d110a8231a22ebc63b0b3b185c32e4581875e2a9c24b858109962ac44fd4581987631b409e80a9184115066368c350a8213ac2c0859d0a5a15746b48617188916062b58581187218f42eb865c986b161c4a3c58f128d1e963d28c748eab31cc3aa8c709867132c6354c21920e160c48247a5984214b22a0cd850f4a1502617c55d08d130ae21e840098431bb46394ac58c4211f2553c3af092e0a2471884cb0cb20b145628ca30da6329c5538ca8958b27ec6158c2f0db21b4c6198c350d42))) (q (ReplayFast.packedGroup 6 0x125c6f98b3716762ce402d860d078e15040414df383fe26ec0be8a5e996300a41f985ab1702016c3758289027e18646f98cb10c76072c32d8b85092e1834736c46b1ccb1e340434df38c7613c42778b85039631b25f7c81b1be62c9e1f985ab0dd51b3640d870707e60ffc17d86cd17de2c9c30e8d68964f18ec1418301050a0aac1d9813f05da0fcc1fe8b270e3637cc3b18375067e0f145084bef8d9a206c31d813f05da02043838029056e2fbc28f8cb18d3631b25f7cb1917de02ec65887190e42037427881cb170932c6155802903c23a3a366c6cd056e0aec5c146cd903618ec366861d0cb91e6e278879a8d9b2e0c6e78b911cca1b345c74bef87e60ffc17d85b10b56144c0a98c6d09de24525f6cb0d06f615841b08a4897c7010c5ae4bd997b201440228ada97b32b840218b84977f0e5c6d44b9f8a3a2f6a5c5c203040207340ed81cf17062d2c1cb81c2964f2c9c0f08e78964f04fc6f880290b6216ac2d7849703c23a3c0418b1900ba01646ff8b4b0a3a34ac0dc851318da13bc4ba4b09809e2cd2574c20504022fba43cc17712e9206e3478b72902f1904141470787e60ffc17d8203040a1c1c40b82391a663c7c0138ae910360bb4784481b8b5616c428a83ff03fe0fe45848bed164e0c4c5cf830510f2035c40d4b27856e1a4c5f14ae996e20fcc1ff82fb0b5616c41028203102e34cc28a8239004e090438383f91e1e0c4c6588f0c902f1c1c1f983ff05f6080c1fc82051cda37c442e8b27062e0c4c11d8027102e3c2422e84f116c9205e6f881ff102e11745848b8b177e034406a84ed0fca3c545ec8be302963c4c1508ae8964f37c410182050402214c7868cb117da2e2c1828307006a2e7c593823b025e009c09885f71e2a0a0c5f182891e2532c6429885d0b62080c10284ef09e23c9c7918bdb0a4e0c1422f8cb117353c9e2d88203040a2d0c11d802708be14ba791c203040a080409785491e4e009c2f884791e453c9e22e8f238d1e2f02786cb091e131a3c5854df19be23c245844e6d8e0e0fcc1ff82fb0b62080c1fc85ab040a144c28a845d004e08ec18988151686214c6f88e6d161137c617482ed17152d0e5a1830706062e825a1c5b10b5616bc58d83051a5d205610282010a8a04ba383c3f307fe0bec2d8820307f216ac1028f0d16861c1c1888f23102a08e46998f1f004e145422f8f2715fa2bcc5808b0300c237c424e849f160e0b0c5684f2785da3c9c429481587f20fcc1ff82fb1e1a1c1c1888b430b62080c2d582051cda0bb440a8853004e117428a8f2790ba13c4792cb9706062c7a736cafd15e62bec18182eb10a520561fc83f307fe0bec786870706222d0c17688531cda3c9440a854506561f8a40ac1ff05da20542f8885d09e203443f1854908f23c42792c2ed10a617e42f8832b0fc6152432d4e6d87e60ffc17d8b430e0e0fe478683111e4620cc2f885b10b56144c294885d1cda3c72791cf0d1e460bb419288529e3f080c1028f1e9e470a24792470796860fcc1ff82fb1e1a16c42d5851f0a261c1c1448f231e4b2bf4145829715f6319c5834f2384060814176885d1e3a13bc6998b9b051631b2383c5250a3e080c1028f2305da217478e84ef08ba34cc5cd8bc9004e31b431c80690be2091c23c874b092e1c1a791c51f0d362c12790cd7b010d3c7e12f82390bde009a42fc429088d2176101820510ba217c0134f1d9e3a13bc2758b009e3b2c142788bb89e372f342688f179e2e0a2c1508adc9e2f2e0414a8ada979b2f34151829717012f365c4828b17392d0e1f983ff05f63c34101820516122e7c5a18027047217c45c582e9051620cc78b8bbf1cda2f3431c8b0904722e2c174883303fe205401a85f11e36217423c80d1092e1f8c6b880ab15d13c6e584823917160ba42d885ab0a26151428f87e3026a2c9a736c5b10b563c6c73684789e37131426182ca9e2f0fcc1ff82fb173e08e45c5828b16120ba42d885ab08ca3a4c28a874b10ba1d5c2768bd91e2e146c5e64f178c7201a478b4b4387e60ffc17d8f0d173e2c242d885ab08ba117c28a8bbf179a00dc31c806916862e2c17486150516217c6ae84ed0e962f643ab8f1798b2147c5934b43973e117c5e6863908ba2efc01b85ef04be098c1448b4317c60b0c574813f093e35c25a1c289173e117c5e680690c7211745df849d16863c5c3ce84829e2f01a431c820504021d7471e826d0d3a2c9c1808bd917df052c0974b4388ba2efc22f8bcd093a19441448b9f00d200dc57482cf027e0dac1b6808716862fbc38c8d1114113c362d882030b56081411d802708ba117c2f785151e1a2c245df8bcd006e3c5c5c5825f05120ad415b8ae917c604fc25b8f198c5a35c278bc45d177e00dc2f7864703fe0ba442f881709da03445ec8f1517c63c4c14482a10cbe134c5744f1388ba2efc30a82e9006e117c5e68835057a2ba424f8f129e2b1f9422f8bcd08ba2efc24e82a30f42216c41a875301561c74574805d010d3c362d585b108ba145478782eb10be3c5478685ab0b62117428a82eb10be3c54580803d08be2c0c30785ef0c8e0fcc3758e651ad2388c57f8289057a125c6ae8ad10ea601740f08dae9e2b183c2f7845f08ba191c1f985ab006a13c45da8699177a1bac6b48e2305120af424b8ae11e2701747424f0f8bde117478782ed10be) (q (ReplayFast.packedGroup 6 0x2b741898f17060a18cc74989e9141e26c43a5874f058e034406687570bce1d8c1d9833f05ae09ac1a28429080e1c3278acadb0c56190431f8add1e2e2b8c18280691d261f0c1364ee79dce2fdc7494ee78c2a00dc3a987911cc611aa3f6c0050fda3c547734f23895212d45da4f1d805e00ac57d4f158c2e022c31d85430cb53c4e1508e929dcf0dbc5b74dbd8a4a2c926b3c04d1dcd1fb61b787ed16dd2fde144865c8fdb00141f983ff05ea1fb431d86230cba0b046b347ed8c762fdc00283f307fe0bd43118205040608e41fc865d0cb60b0415b824f004e147c2a48bb106221fa4376832908961fb25fbc36f000a0fcc1ff82f50c462fdc573851b0c76188c6de8add1cb30adc32e4dbd95c618ec311865d05120b0456f8dbd15de1bb45784bf7840a080c69984970a361b446ac8ae68da3125c368849f1ab22f2a368c4971ab22ef21b7c00507fe080c1f9820506de2fdc72c8f0d1a660bd43684f0d8a363c3425b84ab16593c36571849d15c139660028bf706de125c10182051bde18846998f0d15a22b6c57282e9006a0a8c72c84a30e9e2b8c391852515a634fc27484749e1b12fc1b74def9bde12dc25e8bb89bdf2b942578ae097ef3c341b78bf71bdd3c460ac812e97ef12f45fb4f0d86de125c0028def096e1a4c6b28bc09e132ed46b2c6211ac937be3498aea9bc31a4c5e04d258d262f3a687cb010da318843684bf78d262f6a5f9c145027e2c125eac13f15f12f4e043805d16d12ec609c813f15e52e962d885268eab02ec09a8754974714940a94b2f80c637ba1ccc2a31cb10dbe002836f07321b542324b2d8a362ed23d5c1cd03ba3c3c59d46d18a06022a1ccc2af000a080c10286db0daa1b443298d33165a2cbc5868bb1171e39ec349805b00ae2fc45d18b2b07321eaa596c2af161e2e4473d869300ba015c5f98bd30a4a2cb2597c205040634cc22e82af0dc22c445c98e7b0d26016c5d2465397861b845e3436f800a1b5423282af06dd119657686e115e10dbe00286d10db600c4597836f0f16358434986530d3a11945ea805d1662162c0444bd5979e2d6e5e986ed17a92cbe01886d10daa181c38c8d1108da1a4c2c18b2f0c5a18bc6f8845f1e122fdc4cd8b0c965f1a4c5ad87171ac22cc434e8b2f1be12d6e5fa86e117e12cbe22f86930e2e1d5c38c8d111e121ef42928b2f0dda2cb2598c05d090911962328b0517b60e942928b2288cb146c28e8b0b074a2ca21b7c2af006211943c4855b16c20dbc09f8e79010e0734598805b03fe2e8c6f08b3696630dbc09f808700ba39e40eb81cd0406081411d8b3105662d6c59e80531e192d6e0ff820116b50dbe0ff8af5161a0dbc0c981cd03ca022402c8af6966307fc100813f1cf2021c0e681d700ba2cc45adcd2503260dbc5ad4b31967a343c5984f0f840607fc02681909e1b117c0134f07806207840008e79028a3c1c5824f099b8e37c45fb8bf10a362f725fbcba50dc22fda5d2c61f0d421b845fa8ba51be719a46be4df197aa1b845e84ddd840607fc0c84d9b8c4232c26b2c50308e932d610182050c02366a658c50308f12fb624b847a964f01741528b2697b30a64593c1e10111245610182051bb921e62d8863b0c7e149a40dc55d14691c1e30b865a8d9b2c9c1234541892e37cc6b2846a89df050c2768914800b00145b8408d87e607fc1fe89bb14be28540be8879148e0f741b940058e0e0fcc1ff82fb0b6216ac40d8005011a0bb427780450a2a150404f80a50d9a2f645dc8f1d028624525ecc4d31e2121e643c89ba8d9b0bb42788915067628522a0c5ab008a01042d88515011a0bb42a084f114b2297c2ae8cb5095a2cf428d8b3e8a8301145b244ef87e60ffc17d87071036001404684ef0a8213c457086cd19611506002881b0e0e0fcc1ff82fb011a13bc2a0851b15c60bb40148cb517b22b840278ad517da1d3c3918d3f0a3e2b4a69fc0bb026a037265ac5b10b56119424d851514b11506383881b000a0fcc1ff82fb011a13bc2d885ab196a119427885150a8132d657084cd19631a6457345418e0e206c00283f307fe0bec04684ef05da147c5698135029e2452277c2ed07e60ffc17d85b10b56144c57284ef028615025f6c60f04820bb4123824b05123c5c15183610c8e2b9c6d68aec8f372da424e8b6e82df027448a814316d902362d885ab15a2011402180410a2a37c434c8b07011a05bc78e8af51602157452f416f8c76134c711408d95ea2bec58083f307fa2fb2002caf910361c1c002808d196205bc34c851f164905be02e8457027e0bb401480bb0d321e6c5de8051009e2e245a082330542091c3a5874f0ea61c14391871d01b205bc041479b827e127c3cd4cb18a361a645e54bef897a14945e54b278ea61c7473c408d8b6216ac2898005027e0bb404083f307fe0bec046854182b22452046c4ef0d322f5a002c08d10361c1c59382a10c1e32d43a78723027e0bb4014854101ba001474284970c3235622a0c2a10c1e00a427785411a7e125c26684c31d0a01745e446cd8c76072a2a0c4f10c32183c31d8f1d0cb60a8424b84c71d0a01745da408d903604fc176870700520fcc1ff82fb0b62080c2d582050d9a2fbc1448cb11a66013430e825305821454593854109e22e9c5cb8b3b03b6016c04187170eae02346c88bc48a830a2431d8a471c46) (ReplayFast.packedGroup 6 0x2e741358bac82e73444384817308d11fb65838ae717ae2f2c5f9881b00ba129401585b1040607fc2d582050fda2e2411c8d330a2213645de89d514b2228c013804d04ae2d0454e817502fa02143c684688fdb0174252802b0fd9206e02e84a50056080c10284ed177a34cc5c487ed854219366e98e8483ef0dbc0fb8b6e8ac312c43f68f1283ef1584029800507fe0fcc30b81f70cd2175c15b82f50cfe37446af45e78576175a0fbc56103ee0aec6e7881a83ef001430b85610c9a398c0fb455b896a12ec5dc41f780a607dc5f0869517e907de0fb85e7040a080c22f85610476009c0148005147a2bfc58082ab1e0e1c64688855b0dc22c3251ec1f70bce001430b85610c9a014c51e8bb917560aac78387190f8a3c4c72c8c6c947b07dc2f382050406117c2b0823b004e28f434a8bc0947b13b40148695175e0aac78387191a2235245538b8d009a2d120fbc1f70009206e1fc86fa8f57048c480470d985215ea2f3c0050ac2130c30b864d0cb5158638680530bce2b945688561000a185c22f85b1040616ac10287ab0cd228f411c8d33004e1444570804d0cfe13b456a824f103528f600285610f5619a402986170b620ffc1f985ab05ea374440ac5110cfd1eae2f3805315ca1a54575470d8bce2b740298ae515a2158400285b107fe080c1fc85ab040a0a241498f1715be34cc713851115c22b54276855d0bae0c4c57583051509179e2b080530b62080c2d5820517e6179c14a82ab1e2e2bf45cd8b951a66389c2888b97166e13b42ae81591281179e0298bf30ac2001430b845f0b620ffc10183f30b5608142f38afd00b620543868511067e021c38b87571b6e1eac5854a1f810e35ec6db48158bce014c58284b10e1a2c022f3c5e708be158431f870d092e014c2d883ff07f216ac10282010a2220541898f110a55286634a8bb893d3016c7058db6902b001430b83ff04060fcc10286690cfe197c17a824f0472009a2f3c05317e61584002861708be16c41ff820307e616ac102870d0a22179c3d5c6690cfe0bd411c8027049e175a2f3c02b08be080c10287ab0472009c02685e700b6021c38c87171a221d5c6db8bdb17822d142768aa68f5700ac3d58b9b172e2e0474987ed9a1635223d5c02b00b6021c38c87170f8a1d5c6db8b8d1d262f02386c5610c7e001426187068bcf2e6c34a8ba08ac3014c1b783ff04060fcc1028b0715ce2f5c5ce813f052a1a545f28561177a34cc17a8b8905960ba45d188fa8ac31a545f2805b052a04fc01584ed0962021c38c87171a221d5c23585dd0f6a36f21afc14f11f90d161558bac84d72efc5ab405386de2dbc3f6800507fe080c1f983f9040a185c02982f5047209ac5688aeb068a0d7c571865d049e0adc0138add06260c14731875510ea1584569434595d608141018d3307fe0fe4320863f0c7a245456e8313009a0c1456a8aef15c62b842d785770aba15a4544426b84d61fb42d883450c7e14ba1a2c26b07fe1fb41f9805305ea001430b835f06890e8e57e8ba117321d5458d435f8472080c102845f098e009c127865e84d70fcc1ff805305ea001430b826b092e198c12789150cb50cfe0158031160109ae28e820504060fcc1ff805305ea34cc00286170fda2d945b48af90062017409f826b0f3e1c7c043829505562d7c5b082d78c82179a135cb730a3a2da431883a280a71fb400280530a86185c1ff83f904d63af4189426b8fda001402985430c2e20541a2863f0cb503360668329063e2442066c0cd1215014e00286170fda16c41ff83f90cfe17cc029865d0cb60aec26383130397158429740cd86662472029c35f000a072c066805305120b5c3334053800a0d7c10282030c2e19fc2fe85ff004e00a42f981cb019a1fb41ff83f900a609ac189833f0cb51b3e51e833314ed0cfe24b84c70ac22ec419f86cf0e321c5c6888d610e1a371c3d5470d97a22fc46ea8b2a8d9f021c726805d17510cfe00087191a220cfc5808dc716190cfe19f8dc717822ed465d8b1e867f2f445f88cbb1655014e00283f306be081410186170cfe17f42ff80270052072c06681ff07fa014c1ba833f0326073424b86cf15f62e145c78e790f1a371a367cbd5098e1b3c72687190f8a37e45e18e9316190d7e1028203000a185c33f85fd0bfe009c01485f3039603343f683ff07f21b8419f8497098e0d7c2b0831304d6179c33386cf13d22f543868e4c93d32bec5c68b87027e1d8e3188d708e1b2c4438c87c51e262f1a367c66715fe2ea45d38b8300ba1854742466785420aac5c145e7857619722b0c20504021524097435f867e131c3f683458b6214ba19fc0050c2e19fc2f9865a8397185c281867f0be6072a066c7ed15a20334002425d9aa60372066cae115d6185c1ff83f9019a09ac56e8313060a0cfc160825d1c4e2bb456a856114820cbc50f433f8c2e09ac56e830515be2bc43708aed067e18f43678aee867f2b7c11c8ae115da0b5c19f804d04a62b542b0835f14d90cfe30b8203040a009c42985fd066a19fc3f4854d0cb50b5e1f983fd1d2a3c7c026837684d7190472c40cd95d6185c56d8f151dce13a433f8667019a2fdc56d8f1505d209ac0fbc1f715e109ae2d782bb1b9e397c5778ad70af615b450c41f795be1b8436c8aec819b2b6c30a82e9046611545758acd07fe07dc0ff83f90402)))) (q (q (ReplayFast.packedGroup 6 0x15bc17a8b6d00a600142d885ab102a2e9441a883d0a22218c25184991779218e5e6814303fe218c04f8867013a28bc5b248679272237c06b8912813f029404f88d71206035c47d4863979a050c101820510c6009a41ecbcd0286080c1028045004e20f4431c86316ba0ba413580ab0fc5218e42b885d85d22d7241ec4970f5120d600283f307fe15bc17a80530c2e21e47008d791abd205623f85b115fa2bec14588151abe1a7458384d102e6149a40ac203040a20545808621008a009c2ff867e902b12645588b0b0fdb3804368c69d160d19361f983ff0ade0bd400285b10b5611742f785fd1029177e1748b848adf2db410282031a6616c42d585110472014c02180270abe2be410282030472010c0138d3316ca050c27684990fea228c055884516be0a5c1498b6f16c2389c599855d1159157e22f8b6888cb0ffc1fc8205040204bc292831286df341441e426b840608144198835004d07de17a867e811b11fc5d2405380a6023457281f7179201742ef8bf3160a0dbc13585b10a4e14a4232866717361e942af82890c9a31b2232c05303ee0dbc1358005092e05ca046c00506de014c0fb826b0c2e16c41ff820307e6081404684e908ca2fcc2ef85270a52380417a8d330da2157c2b784ed176a2e5c333c2951b9915be5818afd0c7215ba2efc203040a3c74699833e8adf01746b88483052a0a84155879f15fa2bec57f871f1c4e34f40428af5039e2bda232c08d09d20dbc02981f704d600142d883ff04060fcc1028ad109da2b8469982f50bbd0236002836f00a607dc13585b1040608140468ad115c6119456d8d3315c200dc24c8ba50a522bc43708aed0c2211ac3c58d611b0a2b742afc2b70f4911960468ad1028607dc571836f00a609ac1ff83f30b5e090417482f508ca0a2414f8f1715be19041418d3d1b9e2b5c2bf8aef0ade2464091815288cb0fcc1ff824105ea023456882e9000a0dbc02981f704d6185c10181ff040a119456a8ba51c02357c44f845d009e009c4198191032e11a61ee82c688cb07dc02985b10a4e0fcc1ff824105ea2b44174800506de014c0fb826b0c2e080c102863b1c02357c22e865b08de009c431855f08c905ce30b8d58811b00141b7805303ee09ac30b808d092e12940b98d59179d05ce2d88d9e811b014c5f9800506de07dc1358617011a2c0c0b98289052a206c57e417380ba080c102817315f634cc19f8b01010e1c646888dd308d505ce02e80050c2e0ffc1f98241005e0bd404387190e2e34446b08e1316021a545858e01113e361457e408d86de014c0fb826b000a16c41ff83f30b5600ac23482410542158417a808d0a222ed47008de717810236029817308d20a841f983ff04820bd45f981f70fda2174027808d0cce2cf23f6c45d07e60ffc12082f500a62fcc10182050fda009c0ac87e28fdb0fcc1ff824105ea0a84015805317e607dc0ff804f08de26e452d8667167a05dc0be80010e9a090a333c2a100560174326446982e600ac0298bf306de07dc13580050b620ffc10183f30b5616bc102846905ea37fc02e893f05120aac78b86670fda08ec69e8dcf0f3e2d2c2bf8b910e3e15bc042886714c22e2c0138b091abd24fe02e802b17e6185c6f38087171a1c5c7008d61147911a60b9802b00a62fcc002836f03ee09ac30b85b1040616ac1028d330a2211a45da893f05120adc5cc805b010e1c64688846b0c2237c249fc205040608e40ff893f142a26b44228027009a095c59e8a2502fa28d249fc29510362e62234c05300562fcc1b781f704d6001402e84690f3e1c7c043828909b316c42eb852688d301742d880530b5608141018d330a2205cc0158bf306de07dc135800508d20aac04387191a22136415b893e89b316c402985ab0a2207dc48181530b62361424185dd0a4e11ac3d28b9688d3017410282031a6600ac26c846914ee275449fcd85090624fc5cb4a779c4e01743c9871f010e021414a8a7703ba2cda53bc4d913ab185c40dc6410cb911a602e8205040634cc0158ba708d20a545ca881b0e3202144ea878f0e4634fc58e87a50d2a2eba4eac1cd040a080c6998ba7040211ac2ee8b311e1e159459c81c5039e2d3a40dcd111a7511a610282031a662e9c11c81ff010e28544d688450e32009c688804d04ae11a459c817d1449136615b82c11b0a2e520b9c053000a0dbc0fb826b05d2136438b8d6102e6206c3f6c5b10b5616bc6ff8b8300ba275415d8d3d1b9e2d2c3d78b9082e7136438b8d610eae1c6417482e50056014c002836f03ee09ac30b82ab0fda05cc6f3881b171a380451ecd5f113e27566c28b80913f117431d8203040a08ec013846f0cb5206e17285b1040616ac1028d330a22177e700852682e7344417482e50b62080c0ff85ab040a2e1c6998511176a380422a846b179e177c3088db717a22e646b382b7167a26b406581728fdb0aac0298bf306de07dc13585b1040616ac102805d00b62e645c38d33056e144473944d985d20b940298bf306de07dc13584d900ba016c02c8b99170e2d4c15b8f1f1a7a01345d48b3d0556076c00044d98056014c5f9832f010d09ae2d8820303fe16ac1028201160e2b9c5eb8bcb00562fcc252845700ba206c3f682e9171208e4699851109b22ef44ea889f1146032c013804d168205cc38c8087010a0a5415581cd039e) (q (ReplayFast.packedGroup 6 0x188c02182b50586098c013845f013a33942a088910662216a04ec45f04d6080c102809d0a821fba04ec3ff07f2052c58b831119ca15045af83030d9d00de0028053013e09ac5b28053013e0014135816f0512022c57c835b09d20ffc1fc803716ba0ba4749874f0e4634fc04e435b89d207de5ae8b65019700f430a86d11d25027658b8ae90a3e147418982bd0f35022e04f800507e60ffc02980cb00860bd404e808b04d605bc14483f915f22dcc1ad8313057a07da1adc04316ba0ba45748b17026a0c1c44f41f7855a2dba04ec0050c3e0fcc02980cb013e09ac0b7809d0b56154437e86e68197080c10280cb0bde17c401340cb800a014c04f826b02de0ffc10183f3040a0d6c01385fd01960b0c0fb40cb840a080c1ad80270bfa001433f8af9040a080c1ad802708be0014029809f04d605bc14485b107fe0fcc1fc82f5056a0afc24e836f176a2e5c3168069019609ac5cb851f19522c7a24ec45f173a2f2c31c8069093a147c6548b24893b117c2d883ff07f2032a1b7c45f07fe0fe41b7831315d22d0c43a849d1a490dbe22f83ff07f2147c188836f093a2e64590862f196d11460308c2c86df0fcc1fc887506521124448435b800a0ffc1f982390bfe07da135c621008a133c658416f82de027c02983ff07e60fe4135823904760bd45e6883306b60ba41b78ae90a3e0c4a1b7c23b15fa0fe477f8af3060620da1adc1ff102208e457d80d7019e210c2a287de84d7014c135804100520d6c5f18af916ca2ccc1cc87530f2236ca156c69316e509ae1ad805304060814013826b055a0a8c14b8451015e17bc1b7445186b60814101802704d60ab42f7809f00a600141ff83f3095e13bc17a8b6108a21b545ba44af852e0a8c15680b306df24545ae8b5f16c209841e8828484d717bc22f816f013e014c135826106de1f8425788410a831e6c5b244af8a9e02a442787ff0b2221221b7c05307f204c4057833d06dd09ae0ff881308be0d6c04f83ff07e60bd4135855f0fae127442084af15f113be2fe85ef0a9a19fa257c0d7019e21142a687e086b72dbc0b7c09f00a600142d883ff07f2185c269865f0c76190431f80cb86262ba4297409f80a6001406585df095e027c5eb82bd0bad027e02980cb047620f42578bb9160a177c101820502de1e945918135013e010c013845f179212741ad82ad1756373c2288bdf0d962f721adc1ff10261f8442080a90ffe21240bb8f0f167d027e2578b050196177c0b787a5164604d4029823b107a2ee42d885ab0a220ffc1f981ff05ea15bc63682a304d6285404f8a1308ce285a0b7c053019608ec41e84af160a00142ef86690b6216ac28883ff04060fcc10282b9056a0bd42b7816f004e17bc33f416f98da2eac1f981ff07fa010404e8b3f06e605bc1ad89b301a22432257c5b10b56014c065823b107a14441ff820307e607fc1fe820515f2050c2a08289057a0ae415a82f510a6117c0138041013a0294050837310ce13bc257855f167623644628175121913be5de8b8905d213ba429c69d177a2e245e584ed006e0ba430a8d5d09321b46685846a8a831a7400280cb0b6216ac029823b107a14442ef85d70f4a2be41ff820307e608145de84ed006e0e3422f80270086010417a8b8916820ba430a8541095a2962326c02708be14a22efc5df0c9a3c2c583464d80a6032c11d883d0bbe193415a86d107e60ffc17a85b10b5614442938143056a08ec41e820303fe081422f8027013a0294433887909de12bc429464d8bbe1934368cbdb0d262f5a326c053019608ec2d88203040a193402188628c9b014c06585df0c9a16c42d5823b107a14441ff83f307f20bd45d28cf9062e1b4443c812309dd21e650c8bc090c7009c22f85268c9b0b9442e864d0add21760218f1e90af2c1c429c2e91711193636882e91979177e2d880530196001430b82bd0c82214c293456f960a0ba4636455f8bbe2c020aacb5d053e2d82065c053000a0ffc1f983f9040a08042b782f50196157c0aa8313174a04bc3268289179a185c43c885389961982326c1310c9a20d642e8af88c9b227c429415581962db4326883502a91f5e2d885ab0b5e2c0c1748dfe8abf032c3268b6d0fae20d42af47d782aa157e5af830516e50556292869d1795032e32683f307fe15bc17a8b6d00a600140aa80cb1686157c5e6872d006a0ba43f683990e9e1d4c39187910fae266c79247d782861884022883d0fc609ac055847909d234fc590883d098a1f5c42b47ed964a0c0c5ce47d78d3a0ca429d87d717d51cb65c083031631157e2d88e011abe374429440cb96da05540a183f907fe0c4432683f30ade0bd40ff855f10a2206417480d701962e1c5c08b1910ee01846af81110e5a1d746e88b81179a38f45c4455f96da05540a183f907fe0c4432683f30ade0bd402980050b62080c2d58205107a14443f6855f004e218c5e6889f05d22e142578b88913f242c04e8a0e90c716c440a483d8406081422e8045004d1fb65b6815502860fe41ff83110c9a0fcc2b782f500a600142d8820303fe16ac10285110abe009c3f68bcd102b380429547ed813e219c04e8a1c82ab0ffc32683f30ade0bd45b68053000a16c410185ab040a2c0c22f852b02aa009c02285110fd905565b683f907fe0c4457e8af3027a0c0c0aa87e68c9b193423f83f307fe) (ReplayFast.packedGroup 6 0x2c8458180bb04c20e9438b87570e4e38f45cc8111060e2f3c33486471afa1b2e3348019003619ae1f985ab0bc7069425ec3f907fa16bc35686e10ded098625e8bc9092e12dc0b78bb48467001402a8037013a08cc255862d0cd618b4255809d15e61e5413043d58c0e11aa119c00500aa00dc04e8b07164a00ac25480870e2e1d5c1198b5700f22e741afc6390f6908ce5b88b25160e0014254875517ca19a401b8055013a00ac04387171ac20d1400c801b01020fcc2d5819b0f5e01fc5f48647034b1bb40cc410f868a001402a8037013a2dc41ff83f9040235fc78e855f010e1c6438b87c51ac20f5422b835f06020c4413e831700f209d40878b89160e2c945ab82331d0a0ba405d87090bba27840d28484821f115c01b800500aa027478e80870e2e1c9c6b08d7f0c5a12142f18b1915f62d2c05d810f034a069c41c87048bc700dc0028055013a18b45b88e7b0d3a38dc6878b0487ab2f2c3eb87a1170d0d7e1af8037013a3c745b883450abe3c640028081059609ec03c803700aa027478e8b71068a157c04387171ac21c643e2801917122c1c5928b571d263a143aa87af177a184c5f28be907aa2f9a2afc4a9092e2f2c25e84b71e122f22264cb191baa2e321afc081006e02741af8d7f006e02040a784c886db1b1c2bf4345806e0014040809d07fe0fe403e807706220d146bf82cb06da054c47e84c9863e23ea1b6c081000a01f41a282cb07f201dc1ff831100aa003404e8b710a36157c1b68b9d17022bf42648b968abf13046cd436d800a01541b68be5171a2c2c5e084c9896e39ea1b6cf1d1afe001402a80371b6e1d7438e808706da0c24507855f096e215a1a2c00500ee01f41a2851b013a13242f18b290d262c922f1c2610e2e1d5c26c87bd1c4a2f9226ccb9d0d262e82264cb71092e05bc25f84b517790db659284b7163d0d16002800d006e0d1424b808116e20db43d48dee86db12ec5eb434580ee01ec03e8055013a0d145838b57164a2e743f686d0868b027402a807d00f601dc34e81a396462d545828b9b04c200ac05d8303034509861d28af882df140c691409f97360c0c591409d96e20a2404e84d902de13240aa800500fa0a2404e84d909920554002816f00ea13642d8852f0cd2027414483fd0b5e05bc323809f1cbe0abc1508bcb164a2d5c5c4845700ba04e43118155000a2c1c00d800d005602ec6be826104be0dac1b682e516821ab40e7815d1c3a0c0408887290e561c8438487990e3634fc2f186cb010a13a45de84971a45027e1578344813b027414486171bd1027604e82890e1a05542eb800500f616c4039852e813b027c144870d02aa2b64002809d15ee0a545a685d700fa01d45ac8b53162a12a43aa409d8f960ff41fc864107621c34144861702aa00140068261013e2b6404e836d1c4e18fc63387d307b633f472b82950f211f4e0f683e4813b0a5404e47cb851216720aac04902a91c3604f8f170512275226cc09f15b113265ae82a916dd0e6e310847483ef078c05741558c460bc412f409f83ee2d7c037809f051200143ea815483ef027c1498b60813f0a241cd809f1b9e27546ab41c58a0e362204fc09f03ce0a242d781c503ee185c265870d1c8507160fb839b038a1e6c14484d909911e6e0a380048993132405844d98512134c26c41c5851207121cdc28900d601bc03881c583ee16c43e5409f851216c404f81c500d601bc038806d169a0a5c3e941c5813e0a241018201000a00fc05989150faa1f6c5a381c503860e6c3cd47db85122f3472f8b4b05462d5a3eac2f110b91f4e5ab87cb8bae14ba3cdc5af099615da04fc09f0abb0034264c03f0009027e264879b0f961574264819b051216bc05980af013e051c3e98bcd099615e46ee87910516044a3e9c5b10406081411d864c8f97157426482890f3602cc41e823b1e351e6e2d88d5a8abb132414485b10c46097c1788d5b00091326264814d000a024c03782890cc607da264c26b03360a242d780b5015e134c264806f0af237743c88297177a2d042ae8bca8f2316bc0cd857917322e5c59b855d8ad615740e9899e8e9f1e3470b46d180560e9405d81a383461c5a367c295060607541c38e8f1af609a2365c49f0905177e0a6803f016115be1018205047601f4013454f8c2a00f46ba8d5c89df0a3c04344af861218cc3e541a3846a1c9c3ab826d04d2043c2f081a30e091276181892086df12945f7435b97b636dc5cd42bf99d2111a127c07d19f107de5b7829716bd05be14a82af173902962d8852a813b0aac5ca408b89521f4a029c1d70ad635ba01bc00515f204d409f8b1700d62b62002c053013e00dc269800515f22dbc09a8693162e147c5b94005800a014c04f826b02de00dc05580a507fe080c1f982050116009c11c82f5106a1f8a045c09f00a600dc264800504d605bc05680ab092e0a241ff83f303fe1f6c3ee8af916d2022c17a81f701ae1f92045c289056a0afc5af87d516c100de0028053013e09ac0b783ff07e60fe4045803705ea0944127824d0cee08e416182bf122a32d4302845f013a11242a08203040a1fbc441889116c2029c1e18804813b0014029809f04d605bc1f983ff006e0bd4127891504a208e465a808b0cee181422f82bf05860fe42248541067a224201bc00500a6027c135816f04060fe410280370472))) (q (q (ReplayFast.packedGroup 6 0xe94046803103fe08141788305020d023602e83a500ca02745b881ff040a0e8c31a808d07aa141c0e28149020e04c417282f1010e1c5c6b084c90a9e2c7c6ea8bc0811b18d404646a1856e0552335c20504020c3c03a812e8abf05142af4635874a0e8c5b8865300ba027409880870e321f1468881ff040a35c42ee86350cd6041c274850d08d62f143768bc68cd72dc404e82e505e235745ae465383fe0814080867d01fd0e8e5b880650c2e001400d80190746179e334863b0c0a19a433545e3800a006430b863b003619a436586048747017404e8037010e1c5c6b0875716e2019430b85e3074619046b885dd0c622c2c7428e5909910e8e23f83a316863a1a2f1c05d006e021c38b8757000a01d45b98db716bd13662358d0b1ab90f562668d9a834b13a40d243a5801a00140248047009600a4032809d07fe0fe41d284d90c82178c2f38653062e0a0c15d86a100ba1e441ea81db0f2a022438787171ac213223cacbc1163e04e465c43d5801a00140238029168a0f543b14791975e2c743c4c6311cb51c3e38481db1b5e1d4a350cbb5167a2e1c5908ba90c2a04e4746465383fe0034002804b008e0e942f18b710bce194c2d885270a0e04141728049005202745998b5d18b62d92329c5b10292149a2f3c00d000a012c79145e396e2019426c86410bc5136632983a516e2019404e85e7001a00140258b971732127c0148ba109b218c472d8b1a8ca70e9400680050096019404e8b7104ca016c79185e709b22d0c32987170eae36dc1368639179d194e0068005008e00a4043808903ba0f522f3c63b0bc5156e31c8dda89b30ffc1fc8313000a08141008ba5029204ba1d2c00d000a01945b883a506de016c31f8049008e012c0148013002a2dc430b809d0ab613642f38b35167e0514043854f0e321c5c1728d110eae384c6db84e91c022d122f3c04b0ab6016c04e8e170e321c5c68887571b6e317c0248b710c2a2e342f1c013002a185c1f985ab0cd2178c30244d98ab6016c04e8b7116762e145dc81dd028a385c4f48e690e2e2f045e187570cd218143508bc50c6e1ed42928b1e874b019431f8b710c2e0d145af810f00ca18fc00680050092011c025809d16e213640a283a50576167226cc065001a0014024810f16be012c014809d09b2179c0ee80010e3234443e28653174e39245c14653801a0014025804900522dc43298b8514122e3c3708b928ca702745b887091bf2194a386c6151d191c2630a8cac8e0b1c14464817711b51c160be8179117d179e006809d16e20ffc0ff83f90576179c6fb824f062e27ec48288d702ee05f446183d111fd13660068005008e2cca1d2cbb9167e31b46318baa86df18fc30b8345898e196a087c065092e18fc3838b7080cb02045b88065021e125c2858b6f096e37bc7868de0821f043c5b742619a22393c08342338c42012c183410f80ca02045b881ff040a08cc22f869d068a00a4018802f005a15bc0878261020e0e941788c6c868b1a74119806506de0d1426c845f08fe15bc0258b2d17710d16032823306de117c1a2856f009637821d2c6211c950dbe1b7869d04660e9426cc51b1736016c04e851b0a4a2c8c09c8f210f790e961b783458d3a08cc04e83a516860d1402b84d90da304e404344d98e2e1d5c61084d886df1a74119836f0da204e41a246d18a4a146c2afc13916450f5609c8b1286df0194119845f0ade011c34e836f167e1a4c28d8b4486df02741b787191a221e221d2c10b06890dbe0ee8000868b1a4c2d885ab0b5e2e7c69742ad80b62d7a130cb851676188c0aa82f104c60dac167423380ca2dc41568233005200c40178261060b14345b2426183fe081408382f1158a2e12119c09d16e207fc1028305068a08cc0988101038a03fc1d282e505e21e4c1308c6c84670d14182823306dd0e9627483d5021d0dbe04e8b7103fe08145e48507038a05240838b2105ca0bc402b8b87010e1d343d04345860a02740a283450e322f4a1a2c145013a2dc42d881ff0b5616bc1028d110f8a0d145b28d5509d2041c17282f10f4208cc6ff43459b1e2dc2183c50d08f90c165b88669001a0d1418284e901de0c1c68883d50d3a043a1a2c049001a027417280ed060e1f143d08b5c860f0c1c3cb8e1916d10c1e102820100ba016c02b8b9916420c3c09743058092011c025809d03fe08040828131060a1c64043800100ba016c02c81cd176a2cf45c38b9916a6181c7468bbf17510c1604e8b710f8a0c1459d8b850c12092433f83610c3e2f0a182cd1116e208cc59e8a0917a2187c33f42618e1e1e82119c09d1e3106961728106821f141c2868bb880cb0014087807500ca136404e8005021e01d40328b71068a157c0d2823300563c2a119c00500aa00dc04e80870e2e1d5c6108305013a18bc01b8d71179d06960028055006e2c1c5ce8be50056287a032c10f0a3e00140878075068a00dc130806517962c1c5ce802b0ccd01961a2810f04c2001402a800d006e0274032875d0e3a021c000802b005a07346ee8af480cb02741a2810f04c22dc4334800500e601d400c801b006e0fcc2d580650c5a35c401582330c860692032c09d068a043c002807300ea2e645a9806516b509861b78bd709562f22119cb0715ee2bf458784ab0f61043e1a2800500aa006c01b809d16e2043c31182331796) (ReplayFast.packedGroup 6 0x2c9a3c8c2a31cf51cb615b8d1887fb18941fe43d589be0f522b0c02f0ac11c0e21e8ed48d97102c75246a5882e3aaa335c0391cd5194e03e89fa868f00d46a441fd80c231620b0c1fd02c108de11b8346893b103424e464d807a384a31bc0691d0d113620a844c8c6b12d46e345d980da36621b4c5c30bb10a5e14b8e3c821f0da408740998c4a02622b7c45f0add181e0288c3a8bcf105438145e38b963ba22c4c4d11861157e03e8d2a8abb07fc21086eb0cf219cc2d985530c09156e21b8d470f9a1bda286c109068a06c432186c889b310d477b44c988821a2c13b87c6895f16e429a85d2893b1704782446d8b82111c3b08f0488cb086c77e8102887f09cc6ce43fd88ea172477941a38b82068a1f7c43f025a08aa1eace470a210e9e0788ed2874b06fc70443a387ee0fb417b43878b9e067c1124371824233aa1adc4391d2d0d1622186f6867f0fec1f78307849a0bda182c313062e02f475342f1882e3a841ba42ad80ea1f42089c1130a5507262e4821a838b19f46a241a58e2a089a0d1c0d1041d05ce2c78aae8227365403b8526821f0594352409f80b6308204ec7c518450266027847c812300f430a846c811b186c718406580da058c0f181c880ab150c6d2403780ca2b6401b805500d61e6a02acb71006e0234089806f012201b4038813100aa09ac04c40558b5e15e41fc83ff0622125c04e8b71021e142c02a8bc9013e2d542b58a2080ab015424b809d16e2128425c8b2116062e645e580bb02e612bc5e74113892e157400281a30a162db42568b64821f043c5e484ad1769043e24d84a1177102665b2849b16d1023601b855d013a2dc42d88203040a023400281a30132193458b83f904763bfc439830316bd02662ae85b104060814055864d07f208ec77f883716be0c0c58b408d87fe0fe42d7820100e2024c037806d0122023c1888579143a25a41d340378aba02745b8820303fe08140468497006e00140d18d8901fe0bc4274850d05ca043c11d802708be0d141b882bd01321f82087c55d040a07fc01b800501fe0b945b88d890a1a13a4178808d092e0274100810f1b2a11941808307055a0c12087c037000a15745b882f1011a125c6c4850d040a07fc07f82e509d2068c04e83ff04060fe41888099021e1cb43f387e9004d043e04e808d092e2dc42ae8037000a068c6c484e90a1a08140ff80ff05ca0d6c15684cb067e2ef204cc1c5055a069201bc08d092e157404e8b710b5e01c40378099012e01ac0368579070e00dc0878d8905e214341ad8112870f0fe41ff8311040223f446188e7120e067c1d3408d813a0e1c002803707f201bc1ff806b06220e8c04680710b5e01b42bc8b7104021fb41d283a71202025447843a7969a0c0c58a43a58a8209ac25c809e874701c42d7806d0af2247c47e8925012a1624463408d870e00145b8817300e202321adc20503fe03fc1728d8909d20274156835a870f2dc42ae8652868b36245b8820503fe03fc17284e905e202742a0834517122ef4156c615055909a630a803d04d10dc62d8879b0cd6149a178c1ff040a0bc407f435b976a2e5c7198b1e868b07fc102810109d203fc172833f0c0e0ab4513433f8d3a2ee2182cbb5060a2e5a183c5b10b5616bc6ff8b81060b01a42ad42ad807a1362134ca0906c231820e2cbb9027a2c7a0d2cc6d027a2c620d1c14d0389029601e86151ab902362d8806b0a5d01965b88065011a125c0b980a5174a2dc41d2808d014a01941ea8f22821f04c40e28036814b043c046cb7100ca185c052808d0c7e0d12052c0a5011b02345b440a5814a0e94032809d16e2117c2b78dd9067e06942328131055a2d9422f856f040a080c0138239034600c404387170eae36dc29283048347068c5cb41a588be0e942b781a500b6015c58d41a588be0e942b7855f040a080c19f8027047232d4052806516e2376404e8307034a2c7c5cb8b85005e021c38b8bc70eae1bb462c86371789069611c806516e2376422f83a50ade027401880870e321c5c6888757034606942748e1308d61cb474141a5813a0e9422f856f00ca2dc46ec8239034600c404387170eae18fc30b81ff040a041c172865b0a9e121c396826d04d218dc1bf86c91721068e0ff82051702068c0d2854e867f01945b8863f0c2e122c32d43078abe0c1434a8bb906b600c4790430583fe08145c68bc1005e153c04382e50e32041c6888e1483472e045cb802f1cca384a052c08d074a2dc4032809d0b62001401b81a3060a0c1c03b80a51afe2052183c09d011a001401b80550032006c5b880650c2e2c0c01580870e2e1d5c1c68075173236dc2f38bce814b02741d2808d000a00dc0d1830500aa006c5b880650c2e02041ff83f90ade01ec03b8d130622054c19f80870e3202941838afd15ee2bcc3678afe860f0ff41fc83a704020c1c5cb8b4d1636115427680bb0fe623cc737892c860f0e1c1838b5106e22c52052cb710582175c0524387974e2c741b8c4ed09390c1e1fc83fd07660e1c36783a7163e13b449641a380aa006c5e4856f00f601dc0d143059abe01941838dd1011a01945b8817306090c1e6af808d00ca2dc426185e3060b1a545e7408d874a019410181ff011a00ac01683051e3a2bd47138aff032e0dc436c8b0c860b2dc403283a5011a00bc0188617060a0c1c5c2430596e2)) (q (ReplayFast.packedGroup 6 0x279665f828f1815278e6578ca50532301249dc4170096013c3ea48eb8b0e163c55d48e78306062c0934469836615e219bc58f0b2e24ea191c24d08d10c861908323064e0cdc4f1432191d623bc19088e6864727d419189e4839303cc0e44b078b9a10a40d24b058e86089a581c58f11e92c062cc899295ff0afc11341738b2e05ca57ec58f122d05ae10e80270b4e05aa57dc0f705f1264e2c7899295f316b42974af78b1e267a0d5c1b3035618042fb86c895eb029c0a7851f02b12b460538156824304846d84a61886e345a510c6b115a1224621a8370834307fc448419f8342067a448c5cb11211d1e21687468e1f00c4387484381121d346ae401d803a28820d0c1a110850e8607b81871a2905a61d081688897112c530401d803a005c0974af39b221bda578c5250a3e13520b4c16915df1aa41aa4879885a21e2095c12b06292bb620585bf1d392b862e4818715c10c360d6830c95d701e46934ae983023b7a556c17515592b9e1a18ad095cb100c1b14ae382161922570c0f9042d2456249807e8e8f1d1c3ba8343076e2452324c6490a552b7e76f8efd0329071620f81c495bb1a343e34adb8686109449f8f01071d2b4e68f8ad295b3107c2004ad78a3e388256ac6250d6d2b4e19e843f0fd12b46205873d13392b3633a867b0fbd104621b8410887f10dc757843e87230edc1c84ac58c0a1f7c34486fa8d571aac2aa835495870ed449f418f831e30f252ccac314b22a6a561c3c507722a920c7cda9031d0ea61a883a88f8f09cc21c87c68aaf155c35648f38aa214a217ec8f305f92ab60bc89dc953b0f0c10586ca859308e411d82c88457147c115473d82fa1cf2542c19302ee30f253bc03f02011046208844e941b05dc550443f887e283247fc6c71c1d0df6254863906f9112e1e283c7132d10fe37f8d1f066a10fa218c43d11fd0f4e21883d30895298654d83cb131529661de8a90887f0cac521435b86b60fec21f4a3d878a111a186c34f087d0b8e18682e2944b1ae475b49a1869e10024cec40b0b7e05f4106493f884a111a43cc1a70b9e0e4475a82248e7b1cf41b140d190f203445064879944a1f6e37f8d1e8c9314bc243855084bf106c12f86ea88f7171c26f87db08f6337a129c25310f10fbe32483ee909321242cd8595158521264d0859313391926424893e87df2124552412d825a0fbc26f868d1c1e14ac4ea85430c9124162438904941b0cf419a8a56834306840ce8a0c8c97192c3644a35847a08ec18947e18d0e1f82517c4e708c90b8e06182e2944f165456548af8aaa16ca1bac8af1166009a089c4df0a0e044a12fc3750c46097a512c32b01a20cd45214a2180e6070a48fc349123d283e275864c935b0d24381470b8e1602221a6c4351a090a9e6038c01054e302210fc3cb101d034619e821f01a20d3232cc63b1359034677280d1043e0cf41a6c99704ef165455e420b8ec2111a068ca0f049a087c19e83dd113a22644e9827719fa1a941bc8ab9069a05b429c85c101a2082c55e873f0ef62884337867b0cea13cc3028467156602b432c82d0944309dc507824d07ba0bc213bc21f067a226444e8a0f07ba09340988a250cea19f43708ef9157214e45108277059219642a88c92944b283c12684170fa2288619e821f0fd127f634189fc943f160c55f4a138b7e284a50ecd95001a362a50cc4870af1285e2df8407142705dc1064a0f867a087c19d8a2c836b06d4761436787f60d9c17b421f8dfe105c10f4a098df21bdc34187de93fb1a2477c49fb882e1ad433d86e48417034410549e98a4a15f24f0c5a90a5d275626f852e937301b40e149ad8c7a1bea4cdcc1b1b2a0bea4c7c4870a4d25a6269866292c71dc439c483985ba20e20d5c22f035633aa49fc3c1132d24b60398c1a924301bc1424833888220ca48fc1bf075524560ce83909217172471049059c5215e2481ced91a3a09fc03c857c91ff1b1c37d42218216088247ec24d05f120ce3458685106506ae0d5886291e7137c28a87db1ca123c61708838902b20542bc48df87ee1bea46cc4e50d0619b246bcceb0a3e324a44fc48709ad22463f881989027383c409864b0625220e35c8e0e90f3062c1b9487580d601cc0f6452d890e14b2439c1b7091e15f2436c46709e520d611f8834907b1a3441e486985ba1002433c06b0161218e0948da090bb0fd437d485b885e089a093c12b024d215e101834b19ed0a0e03c828290a706140c6802690930f2c1de898e908b10a41e582bf070d0ebe1fd83f107fe0eba421c9a3034e258a0cfc98f155a067c4fe4377869a1ab212fc37506ee013412f484190d221b4302483d888204b4690483989ca19b241ac34b004d20ce20b8cf71a020d3430247df8d8a1f7a40ac5ad0a4d204e189821b062d0ebe68083af08012046214842513f9086e03a82848433086c10c80471b25201619b833114351ffe2208d208fe70d3420047ef8bda17a436447d58faa0dea3f6c4011a020b743024365882e0d923f4c32b14fd0d9617b836508011f9622186fa8fc31a2c30247df8d8218123eec2dd09c11f6e2a18e2081fb107407e82fa8faf1a14270448b891614b23eac3fb05f91f4e20c82188fa30b6417b47cd85423a123e5c0471cf91ef61d38ec08f6300e4734450d89b214323d7c29513d11b3e02d86ce8f37016c5ec47958952) (ReplayFast.packedGroup 6 0x9241e3808889df052c43344d5827635c2250c04d1889118e3a78c5e88c300bc02c808888bf058c0f1804101390df609e811086e707841be436d868e1e3459542a780b613ba10fc13905d6153a104c429080e16ec587820e81df0fec1f8837281c7005407180ee81d700540758dfa821b08cc56a86ea803700543118df280072cbc0018d70802b0da400d8015021a163c416410d86d2006c59c836900361734104810d08be118c10f85790336336c673877f0f6e225c23082a70a620db42e9446189420da400d810d1112207422ec4071649005600a8208821b04341b485410035082610483690035113e152870e861331e464d8309184d06ae0b6820c821b1bfc2274015821a00540d5444f821a351a209c6ff1d310f7e37f8d46823f0f7c08f43758152055a153c45f08ba0a9a08fc413089104362fb85ef021a047c32d83750b8e1fc208fc10d0a86047a1bacb7d0dda355a08fc10d023e14c4230845d0b8e08bc4f187f0821b0da400d84a1021a210c2988369003617dc2f7845f08ba135c26a865d01560dd2086c10d0a3e047e1b4801b0942117c22e858719261bb45a0811f114a0a9e2da84d6821b0da400d810d0b0e163c227410d8d1a0da400d88ad1b6217f4230845f0a5212842e6842f054e174c3db8ce7044e04342c385d4854f1a346d885fd085e0da400d85cd08be118c2bc819b054d17f61b4801b08be118c41385870b3221f4401821f0af221bc0cd8b3c8bab22942a487f88b6b17dc2f7845f08ba1354056865c86eb14d43fa436d8b7616dc41043238a6a24e2158c2b10f71087e22f846303720db2104c5990b1e202208fc5990b0e202a012c1c91d522d42010c2c30cc1006e00d88971049006e2ea85fd0bee17bc230860108ba1f4c44e8407043e006c59d87fd078a047c3c0873b041a08240d185b50192033c45985150cfa210200dc7d3113a101c2ea85fd0bee17bc012801b002a1804010832906720ccc440884f1082029c45483750b82083439d8781164a047c44683c504e60c8c443421f8fa62274203880f043e047c3c0873b1145047e2fe85f70bde18041948b25088e217c440888d084620c419e833906661ff44278841023e09cc6b648a38fa622742038a1311751f4e37f8a608bab228c2ea85cb02da228c40788bb02f21f4a5a9c5c901e608725a8c67f1d8917562ea88248fa71f4c4434b4f88863bda5a6c5c91db522a6230845d0cfa03d466f40b787b602da451c16d1176228c443817d1dbe2092451c4a1115217dc2f7845f08ba3b945a68b4f07ba228a5a7cb4f10492d3641284a1115205b45a68b4f967605f445d4b4d815207d2451c0a90cba136a44bc1ff0b961fc2352c33f0d49210e29a88a28feb14fc3fa45d5917605dc40745418b1e225a250cb4f0a82210c2504541969a117c22e88430a8217542cb859311752d3e24d84b308be210c6454b4d88be1174647849b19112c9e3078b268943117c22e84a119a212e466744a1894e128466a4b4b85d602925a2c4a9097e12d46684b438936129c6084b4188be118c2bb4b3f8966304a59ec5cd085a0a9a45bcdbf18fd175623084630baa16ca421c4970bee17bc32d444f88be118c41688b708d2210a207c40f089d2cee3fe80d1110d2ce62c78587116d210e2cc8808872b183c4214393872a0e4a2f9c5e90be619fa2b6c06f1c0904ce09980828ad7016401781d5054a0222065c4ed019515a62b48c4f0ada32322b4c56b0ad231522b7c60f0add181e69180f50c0d28ce32b8655146515be175829f1ab907de028856f1cc101b603681f6966f018c70c406586fe15940324b3580ba00b40ed8088966718ec32f4b319bfa0222596c04d1ca92cae0158141010d2ca63148d6a8f8718e414581fd0f860292593c2eb1ab9010e0378043056a02c2592c3bd127d092e01c86130495210e17582a110852c8e03680411be92c863a68df88eb707f469f87230eb52c7e01582951c2113be01784ee963b016c14a8086963718e46c14b1985860552108c73b042124e629d853f12711c0620a8700962f1a2429344e18ce6138251ec403147923c637f8d4c8faf01d440b4795805e1e52186c3d70619155e17087d685af186416b435386a6155a343c68711e10fce1ff80370cde0fcc17d455d8b96157251ac03d1c890c1651a8304962b10747594a29833628a208ac07302291f6622a87d89623101c5884b13881a083a588c20b041d04be0c1812e8f9f10a43e7485b821a216a153c2a70ba52c3e2e687390e76339c3dc8227027a174a49dc93b08ed2c3620d86ea9617379429749e584722792584c5cb0dd5193e244864e88db10342364af7880e083a4f2c23d05ed20d60cd857c82d71064429883502d5278e3378036825f1554097481d8b2e207229ec53d0a6e163c56042198b9608624ecc5bb0b7216dc4ec493b80a224ea1b3c41706cd22b62dc85b711591c5620d8ef90dd508be2e3850e8357110c0d5822e8d930fd41bd42238472278a0d8c5cd0e2a088a0d5c4430fca3bdc0d886c9035503be0778026825f0d2c635400d801e003409746c98c0617e436447ed882e1fb24f1c23b058d0ac639d849c8553105c751429b8b320a6a153c74304490a6e2c38af685230d24615428d851a0a6c4f1829105520a9a14dc28d05620a6c15349e398060a74651428d93c6279414682a5054d))))) (q (q (q (ReplayFast.packedGroup 6 0x326417c8c1d07b6091c489874b0eae0cac1364065812209bc5fe814b1922134c01a847f051614ac0328c7f058a079c05a426f805e117c648826f183a04fc333445f805e0514333426f805e02441458e3f190e18544f387170e961e2c3688d5d0c9a309c17284e90209024664a826f0d3a0244648426f894e3252048c069051602445fe89e7049300bc30487170e96021c19a8d5c8123182414589e70e961e2c34c8c99194209ac643803d0122092435881fd8dc2327a0a5c14b0d3a32520a5c28b1c66309c035814b183a00fc4f381470e961e2c51a8c8709a2142c6178c99058a183c59382eb18fe00e41228c4106ba38e464f414b85162ac464d80cb190e134462e863b1c6a388c64f40358c720a2c0a6814b183a309c174803503fa1d6c3e1875909d2321c3e285890f423252032c06518c63102032c63900d2117c3ac879704de019458d452b991a0a2c29582c50afa15a4518452b98aa0a2c45b4311828a0a9e15381499af60eba082c80302923bf4082415b8db631fa04ec4211611001e018815b000e027438c808884fb12d470641d182ba0e2c0e881a8803710e416c831104fa107c00d85f70406268200dc41f08720b641f98d370035074e203877f0f02339c39d8cdb03a6083212ec40304b913861d38b1489471724405442389522d0a1dac05b163d0ebe02d882480db010403642b9857215b21b0c1e516590c4e2518b3684970d8412542f387ee0eba164c6770fb909761da8ada84a70994514423f873624ea11ec43d0fbd088e01a87cc83870a94386417f87ba094a080c43d0e9d03fe6a084e1108502ce26f85450a55009642186f68047105421b801f8dfe213c1ef40138dfa20c2002c005112e001400f82f30cde00dc11e823f0025007e002823d04720bd420f80048027004c2004005800a08ec11e80b308820c4a00cc03504ba3572009c4430032088c21183ed0fce007c2fc85f1047608f411c84410dfa02cc44e8ea905ea032401181010766004c05382cb0cb615240ab810b01fe0ca401240ff9052226444985cd044e1d0c257402390760ca441b4013804610f400c83ed0fce110405989e50dc208e400f8ea9002608fc3f183e2804b20642ff88768033088c1f687e7003e17c40098019004608e401280ff18ea0b240808443088202cc17281c5087a0f8c0e1835718ae064423e8c43191202943a8873102fd17fe2e08b1081ff088c00f80ff039a17e42f8823b047231ec63a82c9014e0b2c5ff865b00b600bc04184970f5e1c5c64e89e7191e146c6b942c98bf217c432e8c970d3a19546498549107d088e11c823b0512229463b41018bf217c416482230156196a012c01f0bfe17c4012401f8202007a3f3c415086e1bfc5be8d008203221c21b80ff0fd6221c22083290fcd03fe07f87d3067a0402423c3b506862b9200fc7d3003d1f9622084008c0716b42908576871b1cec3dc84ae8347102c0d14101910e0cac2208870803f004c00f860302020e323f1c19106f503fe09880ff0c0708f411c8603071a107c17a4603847a08e420a82f5000903fe0988013003e03fc080c89d0201179e0f3857a8a9b101c2e0820c889327a43f243db85da0bac60c4153880e054a105c4070415054e2e685bb088e2c443bf87850192339c3be82270ba6042c2988152842f172c10b438d871a0cf419987e2871b1fac19a8854816702cc428833310e102ce18f832910a9001621b8013047a006411f801f082a221c20085ab006e0014451866f020e179c37586031152211c224838d07b20f6c059438d803200140a380370cde16c42a6822f098a0e32423c23b04723c5c16588470b1e212a454c5f90be2197471183d90156088a301c23d047e105420085ab006e19bc37585f10c061ada452c5f90be21972451c0130032007c0ff80ff0009227633e8897883e2792446cd31161522262058a9c910f07fc11e823f08421002189c68d06250e461a1839091031b0c37a487d876a2b9a437c42d1609219e068890890c72d0c6064055890e0152380c4350e01216e0d383b90d7610b467842bf857e089207ec67d01f9138617084e090a71514710484f8cd21bda421c6c30d7e16d2420c5cd10b5006e16c8d21062233fc00d82f48fff1a343ff483399ce336a418c5c30dee19a437c420b8416284a416c6890d0616d21b6c4b106d9209e0518097004d209614a8db6904300c4258805b1cd9207617680dc901f02f402380148e6b12d472646698c861ba433481988da3015c3684645852e35ec74743838cd219142da413380ae00ac09942379922309c09d8bfc82bf057c1c182370e6a06a2405c46f01f21442404c4e50d0614aa32fc6170cbd200e0a48d928ffb012c119847d0c4a1baa3fcc4a51d11005600a8cec8fdb00543f64715802a1c520b5c01502d51fd600a88e68fe3005442947e1802a2b323efc01515891ef600a87e08f1b00544fe474f802a2822093c015024d1c3e00a88628cc3005441943af802a0eba311c0150fbd0c1600a83048c0b00546f9455d802a15722adc0150ab5180600a8ef88bfb00546e445f7802a3aea2f7c0150f79045600a81148bab00546c344f9802a13e20ccc015033116d600a8604804f005401345418962283a294c62f00b60a94017852904de15041e080888a83182461c87188a53016c30482a5005e1d643ae87c50e3a) (q (ReplayFast.packedGroup 6 0x32440388c27046e014c08885dd063e3572038c23b101e30745fc8e2a80d300e40008021192a013c7168c8d0132327c0308c7f0c3611e424b8d3d18aa15a415081d700ba37f423040618c2600bc3ca835d054a399a010c061004231e2030c065092e0004317829d00c201c438c87170f8a35840418069098214142818c8d183a32643af824718aa0d8463940839cae01da038c07100ef00d4639407180c20a740328497000218a41b583b5183a395c28287cb19220734744406180ca125c00080210ca2020463f8c79059e14a46398e5d00c100b662a880f184d0086157802d191a18b4032849700423074015813f1ae10086119802080d7203c60e402d80ca1304648802d0d22326a016c02d00ca13046488001009e2de431280990d2e3264302850909fa3092032c001009e1ea40104039806a31e2019cd8518f100b636a8c9e800707f465040018006309c0008c950d3a324434980648033008413580688007000464a801900062ff426780688007006424b800318e6000464a80570f2200b40388c1c805b000434c8c948033000c6398001192a00645fe80570d3232642858c1d0f221a7434984ab1922326c28d8c8c8033011400c802d183900661518609026a02ec17480190d3213a47178c98805b142c010c6991931000e0008c95188218a40018033005a30745fe802118f20a5c3ae879d165232341898c91099e1efa010c62900a22de415a806f02aa24f464c864700d5000e314805102162de40018bfd00420ad403781f7127a32343238c9b0072125c3aa8c1d02aa010e3478c9880730ad469180430c0e3b22010c00317fa18a40008c9518f20a5c3ac875d0e421e745948c8d06263244267826b1a461efc64c84e9183a04d405d881c800718a40288001192a310409c82af0042076c0e78c7f18aa000c63c82970eba1c745f68b1c80070e5c1598e5300f209fc1428c8d060218ac255800280430abc5bc864518f200846468e610566056a010ce51092e0abc74787171ac2015c70c4001988200046138021191a00e463c8035012231ca01ccc6517fa04e40168057011a02440258c73183a0a8417480bb00720444180824f057631fc0f0866b0e9a3a3a01cc0bb005a1ca439587210f8a1c6c06c824302ea04ca010c001184e31040108c911c7e133460e803300ee31e404185891a462ff401c8c72810701dc63c8e3f183a02ec09a84cd0c3613a42818c99103a1c943a9868f19362ccc14482b7048e31ca03bce3f183a133430d8639006a31cc0b78d23193213a4176875b05122ccc035c68f193500860008c2700c6186c620813d00ee18ec041809f00d631e401a802118e501ae30d806a813f31040008c2700c604f40418bfd005a12943338c79000214c40ab8bfd184e04f46208b7903ba027c4668c7303da0144396408388fe2de424b84d117fa00b433381dd18f2021438c87170f8a358424184810bba15a403c8d3d1c7631fc639829f195501de000853104e101ae15e8db480a7129426a400198820004039806b00ee01d462a8bfd191a31e4016829500a500060008c730122020c646409189863942041c00118e6020c5fe8b791c7631e414a8c4103ba00b402d84a91b81020e2688e508003310401a8c790002324471f851d099a3074646803917fa0af402284ee80730ba401c82a1027e077402e87b10106327c38c87c50cd60b5c63f4001988200d463c80010122027c5fe82bd008a02c204fc0810542051425d81dd1202233415d81f4812331040008039092e13442618bfd191a0a840a281dd0ff21d8c38c8c9b0f8a1e9418782bb19b231fc463831f0cd5000629880390002125c26884c317fa056464681dd00ba0e54038c233193100060008bfd057a048c3eb4001826214c401c8081054212ec0ee81590002142c38c8c990f8a2c9a030c6d7193d00d601a8c8d01222ff40308c8718ca02d464a40698d3a3242030c06100d23242030c061184e00d464686950a4a326a034c061184e00d428e8c8c80c300d4646828b00c201a409e8c910a36326c6db87590f8a0cd4052406981222ff40348c1d007e0184181803d006a3234038828b013e324434e8c950c7e132c0a5814d014a1d2c393837d01721a6c64c80050c2e388c1c18353004d053601a8c8d01222ff4265863f05d61c1c64c414b99221a5464d409f81222ff40348c1d007e018401a8c8d0516146c0a68c9b0c6636dc3ac87c5164e029464c82e50a0e040c05c845080d3018430a8035191a0a2c1748e93026a02ec3a580190eae13b46db80688123027c64384b5016a325404f8c870c2a00bc02d8035191a0a2c1118c1d0122309c28e8c91028a0c44410854f193613a427582e51c023262048c139012102d601a8c8d0d261a74034c0691935027e02d8035191a0a2c04f8c95016a36dc14b8c9b0a4a309a05ac02f0eb21d5c3e2824907322c9c24b8c1d0a16326204fc0351ba23232048c303006a3234145861501222c9c0528c9905ca02d404f8c951c02052c64d8c9109620a9a04fc05b051612dc04f87570491052e01a836f191902d6274850710423242048c05b0e961d4c3ab871d1b6e1b4464d84b100d3146c6484035806a01a42548bfc80d300d4034849b190d01a601a84971c820242032c51f193500d6048863900d20a2c120826f17fa052c648803509a60194643826b1c7e) (ReplayFast.packedGroup 6 0xa943844019804200545fe8001190e001c620803b0086309c02b80190f261c7c25a80848033010c010801517fa001c62086410002321c0238c990cbe006424b8c7f03ea070c15588c318e61a840a74047802a2ff40038c410002321c3068c5e808700f4010801517fa00046438007188200ec28e8c8d093e017404287191a22125464f8619103500f66488015008200f463f8bfd000e31040008c870962070c639861d10350106648814517f900f600a8bfd1a7a315402c8001190e12c40108007188200ec04287191a22125401ac2d7193d008600a8bfd000e31040ed81cf18fe34f462a40158002321c0038c41007619045bc8c6918e6005460e8021184e00d46138c1d1922000464384ed05d234fc391878f095a0d1a01ac4d30cbe32641778001190e13c401d8d3f0e4a1d4c6d6824b193d008632087a519361a5464884d30cbe010a00ac001190e2de46348c730c2a01bc40b8641124210e41bf8007188200fc01a80150f4a0c2c0a38305186632cc0578c8d092e06b462a8067004100d626985de802b309c6488015006a32342658662806b315402f8001190e2de46348c730c2a1904490837f000e310423f8499004315a43ec4015807e00046438b7918d231cc320892100de001c6208d3d18fe3a4464684990002321c14f8c62800f190411d80070aca00545fe806f124201047218817087215a40f1806d0bb204546754015802a32440008c8716f2020401884b1007a315402c802118e6389c2508e5d18fe01d464f81d5046e184404287191a2211ac27584ed19321a8460e402185420054648803d18aa00d463f80590002321c25880310c822de41b68c1d008e008461387a50fae086c1858c9b072605143b182130a9e323417286531b4500860008c87096200c4320813b010e1c646888541004100d60008c87096200c4029856b006a327a01ec0151922190411d8001190e2de40b18d3d00f20a0c63f84a106020aac63981e1007a309c4078561183900f60008c87096200c402b813b06da022460e8717008e1c9c7018026802b001c3208001190e00545fe803d098e32342b4805d1a7a31fc155827d1a72327a029c56b054a2c8201ec01517fa000464380070aca157c646849f0c82197c64c823b16f215a469e807918fe128402982ab03c231cc61386cd00d50056003856509a6390c5918568800f001c7138c73002a00f45fe84d3057100f60008c87007a34f462a805900321e4c38f84b503ae0a8404440198002321c16b8635193d00560008c87000e389c63980150fae205c127806f191a2ff424f82a1003100566488001190e001c7138c731a7a3154320801517fa0ae424b84cb191a019c24087971a22283c010c59d193100566488001190e001c7138c730c2a00f469e8c550c822de402c84b1002a309c10d830b07260a841118145010e153c60e871905ca02f4023821304c100560008c87192212c4040810b027600540ab82a1120e00642438c8c802b0a84648813b0216000464384b10102055c48040078042309c003801517fa014e3208c7f0002321c5bc82ab00a6323403e84a118e612d432f8c9900ae000410f8c8680a7190432f8c990002321c24f80310da21c6438b87c51ac22d2c6ea8c731cee326a010c007002a2ff463f86410002321c5bc80750f4a1f5c2508c9b055631cc0108c910a3a197c6468c99093e01743188b4b1ac61212010c001190e12c40a287aa800f00545fe8c7f047600046438b79092e008464684c700fa37dc64884a106fe0aac0f08c7300a6032c0a28c1d0e6a203c023871718aa07cc3998059000e06a2029c001190e3a2c64f8bfd192208dc39a80358e3234442a08c990dc23282010c01517fa017424b8c7f0002321c24087970f3e344438f86350f2a327c72e8c7280332ff402e8001190e00c411b8dfd010d005611d806f0082205c18080151646058c03684970996009c0988117191a02e461380631bda120200ac06f102e0c04320892108722de46348c73008231fc11d8001190e315465383ab069e009c05c8015092e134c2658c91191a019c00c8c27017a307414f80ca803312043cc872b06f90056020823b00de1904490834f004e0fec40b843916f232cc2fe8eb8800300545fe8019192a00041c48c78800300840008019192a00545fe84d100a62c8c2b4857d18aa00d46398e2718fe0a4c12940538032325400a8bfd00570b0c03b4019802a00645fe4021802a2ff463284c500ca325200ac021192a014c63980150122323200ac001004232540298c731c4e31fc5bc804f00d231543968c790532016c11a81e1047205b45bb8b7b08ae12a40388c27101e005460e80b9005639e438583731ade1c6438b85670e421d5c6e28385070205847288e57099a13a4648814101b6037420682d507d501c60298c73004232545bc8001009e01a462a872d18f212a47138c7f053207841af81391d021d72034c001004232540298c731c4e31fc0f08081033607cc0348c8d0afa15a40458c79056e0aac4b540698002008464a805318e6389c63f84c31c72018636c8c9e80a700040108c950c36013c0298e311919014e15084a900ba11fc017805318aa15a40eb8b3080a700d463c823b0002008464a805d00d213a40178081009e058c69e807918fe009c3ca806101721c6438b8c9f0e421f143938e39099a))) (q (ReplayFast.packedGroup 6 0x9a080c091006a208c0a48100814302841868095004d04fe224822c806b00d42c7881e827b18f401f865c8223141404c40f9884204fc1fe813d042d01ce0db80751a0d00d621085cb03fe05040a6803509be16cc2a98555017a03e42a18073131e01dc2be40f98282053401a80bd03fe172c26f85b30aaa008c2108155169e056c21485cd1a0e03cc07c8075066e06dc2be86c300ee011c57c83fd00b2051c19385b710f502f60ff85cb09be16cc2aa85530842121c2488493008e0ff403a821719be062430f86b680eb039c07c8026806b05040a68b4f02b607ec2e5802302aa10a42e684210122044404c80bd006a16b40a38487092601d419b81450a7a2b8c583414588aa116c22c851b06462eec0a2407580ea341a0a3c45508b6115c22c8bb3176e1d943a2822702162be403b883501b101de3768076806b02f404c814d0282172c0ff85b309ce139401a84871b4e020409cc07909b600fe30c8617013900d60a0814d017a07fc2e585b309ce341c04c8455006a15ec2bb81b70a2e148c0138075007e0cdc1918c0f027230da01ac14d017a07fc2e585b31a0e139421086c3006a1bb40a34161892615e20a3c1ff0b9616cc0a681410122058428b8551028e15e20b0c14d02c23bac03a4161813211541918c82817b2ba40a040738b92137c2a180550946263c039802700f602f41ea41418b3205020adc58f105505562c78894829b161c2c788b4829702f40f68875007e009a0a4c189025e3b4c03a81b7011e07b20a3c1b700e905163bc8d2c8283163c403413f809e38e43d4809c827b08cc04e41338d8e04cc218413b81220ecc1de83c50796222c44289ad101904ce290857e8257172c011412788861b1c48f41178aaa06ec0c28dc2822b024408888b90b7a22c2088c5b70b7222aa082c895003e22aa04cc4210b961ff410b804f013211f4310809c820303443fd40ff9b76341c76f80831b6102e637e8d1e812302e422a85db0dfa024464440eb8bb61bf476e40e38dfa152a009c441002503761a483d10e05036e44f861b09b903660fd845b08b216943a482248197154c03d40bb8d8e15f205cc5470bb502d670d8d34815f1b2c4b18390814b0ef41e083b9130d027e0c080748123170c6b286e90dc60fb420d862515e502362108218803f10dc20a85c7003d022e1fa8d02810f14fc686401b8036021c4aa817d1331021e0ba817913ad006e4e3898902ee2a7a002c0050035007e002801e804700140114025800a0092042c00501fd020e002880e81030014413407b800a20b203cc005108501de0028668802700140094075800a03aa038c00501c501be002871480db00140b5406b800a1fd2034c0050fe1019e00281a080cb00143f04063800a08f2030c0050f79017e002878c80b700140804059800a049a02bc0050e1d014e0028622808f00142ae4043800a156a020c0050c0100f600285f6807700143d94039800a13e201ac005033100ce00285b4804f00140134031821608a2016c419039100ae2a280f31215008620b8290803b09443e8401984ea04aa00ac5c70dd5002e36f86bc800f017c05d800a8003000464a86991932328436a81fc800717ec33f4001800631e403b80011882389c00e4001802a2ff400c800112d23242000c01517fa00646378c8d000e000c63c8001190e36143cb8d11154e13ac2768c991632307200ecc7f0032397403040078032000464384970936323431f80071cea31ca00cc01517fa000c0158c78802b000464384b5000631e414a801518fe0004643800318f20084620802d18e60b0400c805b08c6183400e402d80b6185414784628043005463f800318f2389c03b401d8bae326200cc00318f20a5464d801518fe000c63c805b000e31cc7138c410292385a00ac00318f200046438031003200543ae871d0f35006600084b5190d00560018c790002321c018801d184e00543678c54802b000c63c805b053200046438031003a020400a8c8d0032146c11b80870e2e1c9c6488c27000e31cc03d80211882118c2ee87b4804308e40018c79009a058c01380b906060df200ec015191a000c63c8525075e326a00ac00718e608e40018c790532016c0008c8700621eb431b8dc518aa0c041bf80210f3e1c7c00a8089010e31040e68131009a058c016870f003900b609c8c268043000c019401998f2326c1848db8800f00e4001c001190e001c15e8bfd096a00646208001190e001c15b8c730c2a0af45fe8031057631fc144823b0006323402e8223183a00b438c8d110f8a19342b780a5004213a464c82e5008238043b18c9a805b000464380310da215ac01640218002321c00382b718e6185415e8bfd0006323402e8223183a00c415d8c7f051215bc0528c9905ca141c700810519361e2461340038002321c00382bd17fa00c415d8c7f056e31cc14480210e321f142b78df900063262010c019188200046438007057a2ff401882bb18fe0adc639828904761b442b58c2718aa14744078c910196307200cc001190e001c15e8bfd00620aec63f82b718e60a240ed80210ea61c747478c27002a323428e8c91008212c40e14015893e2cd2003c03b18e6006401e801517fa00046438007188204e41508c270a3a323424f805d089e09a401a8c7e8077006400a8bfd16f204fc09c8c1d184e012403a8c448043) (q (ReplayFast.packedGroup 6 0x163c2cc88d083a30d241d841cf8076136a0e1c1c3004d015e02b85550a4615e20e1c5d509c506ee6f284db11e506b60a1809c8357154c35641a98aa6369a0d3c403158506863e08787147905be0db816e833308740a3c0e5028d05e61a78ad882ef163c500416f835e009a0b5c08109b5058e01380811dc1057e2c78a88821f03bc75683788007119405f8401021e39fc04e85ed0005056e3e980fc82ab1bfc07e41499d6203f209bc29b144e268a080c489162d03f607e8015026e040420f8012828f03dc0134137826e051c00a4137802a0cf400a853f01fa05244e885bb026e29540678ef51a1a1cfc2d085cd0ef6280c0968ab70ce213d209bc14913a216ec00a853f01fa04dc41e868d0ffe280c3e3810b0b9a2a8c43785d2829b163c532414982920cf400a40fd81fa00520a4c0ff1406173421081ff002a03f409b810105b2010c55b84af0f6e339c0a4842d15ba2a8a0a4c4410802089c0858e0f0d1a041418d4147867a2afa0a2c4c9028719ec33a80328283067c6264101866a040209bc33d067628aa09ac34307722882082c39f0d52192a080c33d14a903f6195833d14f90366205820e818f10741d040098b92307c0c084df1c1e1a9c2d940078012001a04dc209026a050c58340918886080420a83df0dfe14341718ddf0689020e76f80831a0d007e3a38d4a802b024447b801f126a0ccc00a401f812223dc21a870112961bfc1ef801f128614d446b4015923220f400a409181221bf44a3894a8123031c0488329082224d2048c0910135031e68f8924812304ac048809b926a0ccc48c409191c6246401c894b0b9a00d400f894280fb1754063404385b203f201ac2b1095d005619489248013024400a80090886010a004c00902b60052005c61b00f5002601a810100fa0024203800a80fb0404214800a801304040058091002a173401a85bb08ae002415f80d916922dac2ba80018da60002004c1010016024400a85cd006a16ec0fc845508b6115c22c819b001201f41d9810503de07cc0b6820d0e721cec3bc87b9159e2d9c5b585d30ae235ac26285310c42350c2e384ff1c4101f600a85cd006a16ec0fc845508b6116458884470efe1e043c28ce70ef21cec3be822716ce08342e9810b02da14c409b814100fa07b4376809b0152378c23b40098202002c00a85cd006a16ec0fc845b08b2000436984470efe1e043bc873b041a11545b380010336040400580910aca00542e680350b7605b40048b63088e1dfc3c28ce70efa174c1138b110a62032409b8ef1002a050403e81ed0136179c05487a908ee169c289400b802a1bfc0aa4009801217841c581d10e6e002a09dc0a703e1040622b8c8f08aa32240488487020104160a08014820300d400a85bb0b9a116422d81f916fe16943a087870e921ddc04885650bca002409d8101081a12741068105162610a42238cdb03be0b9c1f5835902bd041600a81450b1a04120a2c88f003e228209dc41f038a11d41cd86250dc9040600a88650b1a2162048c14d002901f600a858f0fed010e77b8140802b024445c80150b0622f2011c407034e173c15f40158122005401186ff1136010c6a0832910fd010e0488101105e008c37886ff113604ec00a807d084e010a080c0350122008c37f889b080e04ec214885f0f021cec45c85bf133a2c4444280c9020104562a98376820302441998329067221ac43f8d09109901f6707887e808700d404888b904163bdc4064023802a024437b86f507ea0fb421b8441113621fc01186e70b4e1ab43728091063a21ac33d807a8047024445c8035002a1bdc21b889b1a9a222c37a86af10fa017c442401581221b1c4458015110a01f445c40158122008c00a88b88047024420d86bf0d8600d4203840d113621ac01184370dfe16ac4fd80430fda0d9c3724015806a16fc048841b020215d4363888b0d86051403c8041022a1b9400a86ff1162226c09d8425162224fc23680c90f0221ac39d81ab02190516080857503360244363888b006a1a0c1ef889b027610940a2882f0366082c4064145884a24fc3bf8ce709ca0884297411588aa115c310861719a61b54668410181221b1c44586c3006a115422c88b90b7e0404376868300f201f4442841b13f6010403b886b0dca171c206866f1162035c27b87a30e82083a03ec0350b7e102c1a186b1077205f43b7807c820300d404888b90b7e1b1c44583df1136101c09d8425020216a42e388b108ba2c442368781019221ac39d899d041a22140b6810d05ba19d4336410d883e1b0c03c80410cf609643ea410181220f7c44d813b11721b1c44586c30d72040403c8425006a024422e87810e762674442806f0cf219ec0864101884a024401a845d0f021cec4ce88850836040435786eb0cea19cc086c86b08da22c2080c0350b7e024422a845b0f021e0c39d87a70e22285c2b186dd101a05b42c98657114e21340568f0280fb00d422a845b02fa158a03ac48709be150c2934035812200d445c8583117a208c2e58023113616544068101110a100c3588b4f105e10a409d845508b6341c76f816d0302043422387810ed21e9c4238ae50ac6222c1a08115087a06e41d8807500fa15f2086c091006a22e42ca880d10463b7c0c08efd1a0e160c45e85cb020210842c988a703fe115422b86bf021a32042478dd70182) (ReplayFast.packedGroup 6 0x3b32005c7d3001505262c78980804710b401141338b76074a06ac5ad026501ce0d7807280db0e74575406782960522026c42100cd002e2cc800b009a0ca44bf400b8a6a002a026c00b0b3214d44c8400b801606342cc897e801716640c68b01009a10a42e685b90ba61edc6738225160e0ccc4b6800b026220040cd85b90ba61f043c387b90e76042c51e897b00da254466e8af701aa0574003406d81e20824036404d809a06342cc895a831b0ca45804185863e25ca03ec5490a5901b610b85cb03fa06340c2849300fa01b2026c1210099071619989b08387106c35a86e4838309541bd41bd80821b920ddc33d06560cd451d41b780d2085a026c14b04260332024c263009a012410b419987520bfc0cc41b3807e196a0d8c1970cb9009621b80248297052c208800a8333050c17d4197891a18f42be416b89ba135c30d8d6882d3365c76f40ef81de33ea087c24d021d01fe247807e82971bfc00541098b5e042209fc7a91aa104263558400817712fc2598c0e81371a24440400b813602ec005800c81b704241a286bf00f5002e00581c501b5002e04d80bb001600362c78932801704fc5a7800b001a036e09f8b4f0176036c4ec81f4827f02ec58040fb8cea19ec33080791a8102ee074809b8176002a006ccfd0d6a026c67e86b50cfa137c02f82c9014612442be852f036e00346ca847a81ef36a46a740e9867a163c1948922819711d4312823e818b19ec586409b8dda026a061c63f0af902ee16c8e0f0d861afc0a1868703ee01e2051c5c700dd026e16480788113167c257405780c20212025c5bb013501162dd85b7139d006e55789cd133a2a4a007ca070b22257a005c01b001e012c02b800b038a0112005c1b30015015e00d804b00ae022403a80550cfa171c376868d10e606f2044c01b0096015c007804583ae2c0c2e684af0f821e1c2c7804480af107c24382010366110c2348db1027e169c2a98555024a1b0c3638aef0286020443486eb00f218640e7404b801e0cda022c9331252061c47a403b8aa6050a007c00f038a003c26f801b01b6012c33e8cfd0b8e17d42f5805d008a015c2be81970dda00ec4ea814b1dd9011626f84870926011467781990a3a143a02ec203115d011607d8515008a013c0f6404b801e137c00d81af036e107c33e85c70096015c0b785d501d20bf202bccfd0bd617d433e80fb19be11cc01d86b70d4615da025c4df0ae615d42d9820507f205bc37d80fb0a363882014c4df0a4e0f5403d400f801e3534007804b090e006c06d856500ba28642aa8c8f00520f8405d400b9432154c2d785ad0b4e04246d884430456015c051800a80bb27640d98d1f067a07d2014c497039a0a240568bff00ba12043cf871f0112385c0148197188502ee0f981ef0146065a007c04b090e006c00781b90175003e29f804b090e006c2e8841f001e28642be85a70b5a16bc2a985550d861bbc57786ed0a5e21a40a18ad900f21bac0618619007605aa007c41f090e006c0d7800f0882383c34686c30d7e05a407b8143040a16ac343808102de1bac03c84710195003e00d81b3036e121c00786ef02d21bb406280f70b62072a07bc6bf0d86050c0d981b7035e107c2438ad910d2306c16d85d500f2278404084710dd6032e30c84da801f174406d801b036606dc0d7819b090e27646d385a70b5e154c1aa80cb001e1bec44683f70216003450e81b1032e0c8420f8cd913360bd40a182c10566193a007cda70aa616bc2d3841f0a3e1a24378807b02862b6437585d50c32003a065c5af1c52031449686f115b1012e19e81728037174407b80db0036107c21886890d8e369c2d3855300f6050c37586190c4e189457880551b1a003e243800f08e2096c0dd8a7705f1006e07b86c701b610c4301801b0cfa171c19b80cb0afa15ec249851b0a4a1554117851300960662065c5c70cfa10ec21888ff0382032c0decd9515ad032e0de81c10cfa1b1c21886030332070c07d851b19be15dc23980ca803717440c983230aa2006c61f41c3833203ec60b4199838603a401340f781b6064c1f180a5187a084c072401b8b2e006a072c70511c223440ba892881b7075406d81b90d8e341c2e580e5043e03dc249857c83130b643f24187885228f207bc41d004e051c0c340db83aa03dc24380db03121dac10d8a190afa169c2a986c30332025c0f883dd0132050c26d8deb0139002e243898f113e002c26e40db81ee121c0ea8b4f083a07fc2e8821b143215f42d3855515de036c2a18099043201dc683807901ca00fc0b54187830e087206dca190aa6121c2be8905102a1bcc03d84011aee036a07bc0f7066d087e0ff8555030222bc2bf8ed70a42217210dc1db03ab03dc0ea41a58b9a069207bc21303b6341c10f85d10426086c10c8d0701ee03943b5809903b6172c20e807700f200fc0b5849315d2009a10fc57b0afa1554249814682d720542bc85510aaa05aa0edc1b7035e076a10dcee50425086633a85eb0139084e19e8b008413172c20e805f0d1202740a18077022907f670f852f0d7e1b0c272814300dd07e63308304814b02940ee41f784b233820fac1770a7e17342e987b719ce21040f0c58f14f5029605281e083cf07040de802683c30f2c1e2898483bb02944c683c7151d076e0a38d0683af163c4a04199883a0624097819883ab)))) (q (q (ReplayFast.packedGroup 6 0x3ec75f8a7f000a2a9475489d30b82041c0078a2d04ce195c01883e1157a00f42c18abf1206077c10b8ab2807b2af475f8e1d0b062afc09780a701da038401e816f011e0772053c16b0d8601bc2d381ed021a07940b0818280632a9451683bf0cae29fc13381cb0bd20a040dd8cbf0fde198c30d81b8801f2a9475489d3083e029c00783b307ba2a6c1a1818b06863aa44e983b302d60484502819905f2053c128810b00f208a455f400f814e3afc0188a9b049a1a9435a800e806305ac5528ea913a6107c1a183b90062062e0cc82fb15ea237a018caa507720d0c20580a71d7e29fc0908a05085e1ae40188265055a0a1c1c7814f03d61dcc064816d042100c61dc83430242281416782c70c7a094432d80790a922afc0188156820f00e400980fb1d7e29fc0c5810683972a9451683bf0cae29fc13381cb0376240c40d8abf0d7633320ddca2d077e195c6608cbf0d7606ec33141cb9db237a465f418b8cf63afc00280a703160f74126800e83172a9475489d3153629641a1818b033303240cc8abc801f0b4400782c68333102c57686b10e79062e1a180a70cf619d40908a051d52274c20f814f02b22bd4085854904522acc55f865500f21bd437d8abd1aca1b841fb84670d6205f466b8c4705ea389c6634005800a05fc55e8a1f08621a240cc417f945a0c9453f416b85ba2362083c325145903ee0b58a57039603ec33882130d1a048c4e9844114ae2b441048efb062e14c42a4810707f60fc4559817f1536338c55e40fb954a3a6c50286711a0e3b7c77280c902da2af454d8a590d6210241a183630ece1db43b8877b10b6062c55f80fb1565086e0498213865e28b20e5c0930197032c51641bb83be2afa0b5ca5701df0c7c53f40cb865e295a01cc0391d7e032a007c641001e34a2065c1210026084c0e5821b1022101c1948a75037629c41de8b25151a17fc3c080c90e762a2c2a6816d01de05ac0658a830cc628cc10e41dd823a24520b5c5490152121c0ef816b0d8607720efc5490152121c6f281de843b119c642405b93f6016a10dc32914e2037454585831519072e1ab81210652072a10bc0cb0cc6119c661400f8cb6152400742139d5207d2104c0a7029d00e610082310402004c01c85c1066627cc214812304122c441de83c9149e024c50d420981920ce40a780a7143500e619989bf1a0e3b7c04f8a670072164c52e418b8a6621b20c1c1830316009a100c3290666290a0fec5cb19e63b1473885e283f30f5c1ad41f7826a2af20fac329138906164e98a57030a127418f86710e7e29fc3bd868d03a62acc29984f308ce2af20f8c68300be01ec03c811481df09341ee80ee83df0ce41948a2283db0b6c75c41dd8d7e04340a1883883731524054889e83331b1c0dc83d70e060eb41a78279007a06620e5c9f9151629c41e2899d0ec21f3a0ccc6c7087a107c1eb81990e0609e41a881ca837729d401189f8830b295c06b89d280470ef4011417b8cb2077432e411b84ae009a05cc6410365004e00980b902363ac44bc411b8dfe06ea05cc0130172234c19e89968173004c4cb80b90652260a05cc013132e0ccc75f89788073046c34685490915004e01c8013017205ec0c2897c82f702e40bd41df82d6263a072c0e51879077620f867b0c321baa0ecccd5096a305200ec41f0cf600720bcc2d9087205e20eacb4510c5004e20f801301c6073e0e7897d067a231a0e7c3290656232a0ddc31f1a3e260a0bdc333065225b20b8c1ff083a0622052c0a507c63132066c1bb0199040e29a8103006905a6005829a8127048c04941038ce23a7a049c273063101a616f8068804b3bf40b4400f823a024a005c00b02e216644c8800f029625d419888ce801f166400581711322073c19989748017002c1188599004a05c44ae800f029623041988958801f0094007800a8127024c0ab40258b32009429a814b001617342dc85d10ba605c40ec8efd1a0e023408180c10d1a19220b8c7db001500962cc80250a6a002c0e7817b11fe05c42dc81d5160e042c34680198b9611046a0831700321b0c1fd82e107ca010412f41d582e216e44c68973085a0cbc0d2896702161a3400cc421088200646a0417b801614d401285b90b9a174c3e087870f6e1dc40bd898703aa26341a181dd085a0694085868d03873504512831482f710a41998a3d12dd05c62dc85cd0ba61f043c387b719ce05c401a897319b60ce43e7896508ba2c1c0cd83b312e2042c1ad4171929e0ccc4a94025801614d42e685b9039e174c3dd86ff11e20f7c095844d0e261a04342802502e20f640e1866f0d3e195c4a6803512c905c60b880350b1e255a0b8c94f12e225bc09a8976800f05ec0b8800683b31ee439d81d9093a22fc198895283b323144a7804b12e5070613982cc80d310e46c04019862e3bec35f86c300320fec17082f300d201040e041d7866626d2099c40703ae04cc42f873903b220ca0ebccdd080e04cc0ef885e801f048c346807d001d03ee34681d280c30ccc4d94037883e110416c885701f616ac01b83f30cde03b467086eb060a0964359806081f7110416c80fb18e23384076825903f1075647f800a83a7048c03e41cf9d7e002a002c123000905262cc8148801f165c00741cb807a050c17d82f905ba175412d8032835f28bc324418d8b9a00d20aec5990b2e) (q (ReplayFast.packedGroup 6 0x1a6102806880fb163c529406f82d20d5c02b829b02ba1a3403a406d83aa2d142118b3e80bf10342dd820c80af00cc2b2829a80ab165c52d403380660082015c5c9005603cc09f404f8b1e27ba020c5450081011620d84530379008601e8021065223aa020c4870152015426b811d0232015a010c021005b0ca401e4021807a0084020802d009e002c0228173090e152405484dd09ae186c2c7842f156a14d40d2810b03e201f2010c03d065200840bb402d80be00b41d385990652265202fc05f06520c7c52a402d874e00b202fcee5005b00b40054041808203f201ec03d0b1e29b202bc46f004d00f60a48dab007a161c0af403d8042015c01e405b806a28ea02bc14901ba010477285970b1e29ec5398a81138610a41de80a902a501060a580cc807b163c4fb4033886e1bfc2074021824200f40198021008229ac26c858714dd01061a680411476052c4754041866a247201ec121007a052c1958c34807b00f4195831f121900f622183710042110c6828021169e00ee2c380fc804304843e98020806f163c4e74033824203a2017c443074a10c409386c7037e07441e787a48047161c03340218b32073a00fc5451d7200f40a8400f801e02ec0ec400f895a12e425d8c10800b003c0148121000a3ac4007400580ae007c0108005039a003c16c841f088200dc1f781c7033e008c5a383e506ca1fcc0a24023838e0502010c021001e015c00f802f1d5200140e683ef0066008c02f403393f6093420f86e90dca0cfc1d185ab0d6621a437c86f70c8600ca011c005001e015c00f802f1d5219d401d80410136029c02d8023157900be00f8005039a0fbc049802f00bf28144d488110416282a017c01f001e015c126841f005e1b841b386b30d6a0e8c17b83ff0fda01b432c805e80db09ec3e4402f800a0734049801f07de003c02b824d05120d5c172813100760bc447e83a30552032407680f70322005c3e4805f058a01b40ce8c5118a631246258bfb0c16091401787530e3a166c58e406d954a2044051405f801e015c1268005039a0b2c05588488077003c02b824d003e00140e6841f0cea19ec01d81c701ee01e408a837b02860fd41a5806d0cb226e4165403b800a00ec02d858b159500ee00786750075016e0e68585026d00860f7817e803f015c007805b0126003c002805700420b741a481cd00de007c21886c7010a07c402f85a704b20aa42bd82f901da353a00fc01f000901be33d80a5003d0086007841f00420244183843d001e16ac2d8817b16de28cc2a4809102d6040403740918cea19ec03284bd00c5021621881f100be031200fc1cd003d015e0078eb100ae3afc007405780ae02140498aa5153607dc4e9408580ae0214049800515220eec05a4085800a0f0c0498057039a0f8c042403b8cf601e42be857b092200ea02bc05704ee001202bc057012600140e6844b012210ec4fc89a90166282a048c005039a112c05a80af012102d64e48aa114e202ce213820a815f00140e6844b03ea170444483e9084e28845454057800a07342258093085202bc02b89da815f10a405789dd01f62a82057c429041607d2042c1cd0326021461e8a0d1391029637086c70356018a051c9cb0bfe2aa2002c0a3001e3ac4002402981ea19f401440a38b8e003c07a867d10a5024e754800e81232b1c2c18ac8810b064c5568c3c8053171c4294019812236c2007c1210032003c0494019803200a43ed81cd00620012014c7d3001e03ba00cc01912f2165453340198032004c37f8d1f063e1654545401f8b1604da00cc029003e003c502831f14fe00640188ab88033003c552842d132e00644e9849d0e72339c0c28387157d00660078071157e1a34091801880e3160c55e4029803e0f340078084803f007c007802901461f4c4cb8a05154a0edc0ce807113a605d41f1818f014901c62e380ae8053007c00787d3132e171c26f85450b162afc21886c700f6017408e852500e200a44298351097a30940d540af83fe10840798b5309be151405a8510803f003c00f80938fa6295a00fc013001e007c05180930fa6281455c8aa50b820c7c216819d015e220c53f4093801e024a051c7d31535024e3e98085863e086c53f401f8026003c08380a3012604ac00f83b71549007e00780b30026028c0958107010a2a942048441068610b40fd868d1c1e048c0e183170d721dd4169801f0b461cba042c00f0109041e54d812b139102ce502812b1351028e00780a30166274c20a86ff07a60cbc4d740b3801e04ac10d40a3810a024e3e989d2810b04ac077400f8666003c53180310401015e1058ac680a30144339867900ae01e4359811480a3171c586855701461ad43458084809f106c2e384df0a8a01ec02e8119023a01c40138e210a220f54027867300a207c403c86f50df61b84364407b8b8e137c2a28de31b4a0174404849300e2144c1ea807b00f2154c25e85b28063048c01840239556008c56540318d1a02ca007c0310242003a018c44509d200140e6803107de0804707868d0d720ccc527809314d2074c2cd8a5c812721141f38878806308040498030809310842e58ec7009103ee2e08888814f27742c189de800b001455c80a71d7e0ca454340a7800a2ae41998a62807b04740134039824615241ba403186720ccc50d400f866627ca002c0390026) (ReplayFast.packedGroup 6 0x8e2f18ec50c3e172c0ff85db0bea17ac35b804d184a146437a40219d62008a00fc01f0042008e37f81fc8043033400fc5831d62001c1b48abc80371fa4003c007010a01bc00f844110ae002c16c8d1f0d1a3484035800d0d1a1104409400d87ba006a005c41707a201a402583490b0206d408d4007803e00c4006801f009e0084011833d000e002c46d88c9026604b44764021803e013c021800d067a0082014c1ff0b8e383c7678e068043003400580a2801b007c018859900161f4c4c380070296003200fc01f001600b200fc00b0fa6008400f80330b32261a010c5990b0e002c3e9802b00ce001c4c340199c1e1b04362868d084207fc10c8189008201940d68053003201643138afa80171664005812100ae1f4c2c38067000e2c02005c5990016007c01d8587007a100c014810b0b1e008400f807b133d00ee3e9800b003e264a005c7d3001601541ab876b0b9607fc0038adf1dbe059c703400b801600ea02ac05500af0cf42c38067000e163c468404f809e002e005814b000d01563e9804f0296001c4b9895d119602944a9404f8fa600ea01ec58f12c1006600c808a80733b2c76f4031806200860b4801f804200e43e9804f003e00f41948086809f161c015401f804202a400f85bb00ae17342a4804f085e056402a8156809f013c3e981e0809f007c0548429009d015e3e981210b1e27dc1948a0080ab042c06482271b960362027c3c502a500860038ebf004100a62e68429009d00860038eb10b2e00a40168a930b0e0082014c5970b1e2abc02a858f000e17342cb81870f0a1df401484af158101562cb858f0242281a027c3c515fd00de74c8d1b07ee138200fc0071d6200dc00380f1083a34540c080c70bde007c013811d029d00de01b8055009e10a42e680071d7e00a419480af1381013e02781210652269a02ac02d009f3afc003404b87a20242020c20302f100d601e8a7080670d5c02b402b86ae00ca00fc0e103d9006e20b810e80330fec08240078fa6006403e80070032163c19a8932800f001c00c801b11d6007c0b94019805600d400c85cd066616e402080610ba614dc57e4041806a0ccc042833d121900ae199801b005500d60038333003602ac00f80548057163c52f4019866600640538333003200ac4f880070036006400f89ef0b1a27b2015c3330032160c4f7401f9dbe341c04f808f1dfa037c0b78181013221cc0b1848f09ae136c401813d057601fa00dc01f0036001c2e4842100e602f40b9857d00ee01d200fc8eb00370cf41998afd000e07241f88b4d03022b8407985451d72007c040802a801b161c54c4007800e0064025804f001a00d40428123016a1734085801b085e089c02f87448037016c53c400d809601f40258335001a021400c80070096013c0858087024605dc2e6805d0a76006c39c8ce7044e10bc0f0401b8b8e267400d80410b0e2aea02ec5cd0b7606942e9842f0f721cec02e40878b1e2a5a02ec03d133a29ea027c04b006d010626f805d0081012e199808701121734003810b0852089c673877f0096013c0428a3d1219022602780890032029e19e88e88113013c00c83311605013e003804f0b9a042c214822719ce1dfc0918089147a02142c78a48811310a418e8a3d0079013e00c8089009e00642c7831d13ed02260918006810f001c0858085010e029c2e68429044e339c3bf8089080a0cc442f83c511b5029e00c8087134a0cc446a4089947a26ca043c0070246022201ac085006a27ac4888a51148a17341c681a2806b029c2e68087006a24c2053c5bb014e23bc3d187411ddd001e06285bb01660064003808501ba27ac4888a450b9a14fc2e987b90e76267452940dd818a02cc00380dd0b9a021c00640dd816600640bb40c58166001c4db833511b902ee47f80fc81670cf400380850666243406683390632383c47d82650d7209cc12e890e815f06842574007800e006405780b3016a17342c789cf14a600d455a40b593d60c7c4fa40b3800e01ec47540af800e0064018858f1402273c529818d1569029e4f589ff01ae040a030c4290341001e05780b513b201840538333080e173409880b314be218425785350f6e1ee4583832919ce1cec0038cda816717344ce87390e76339c3c087b906520ce466d81a7095e28fc50a819b03f2292a053c4070b9a02141998a47016612ba030c5cd00c20ccc4dd84af0f6e1f0467387870672336c0d380a6816b0ccc2c7803106522902003c20d000e083a059c7b70f721f04673873b0f0e336c106885f033605b41d9813b06660ce450840a78336029a057c0190b1e02ba02fc73b00be294c4ce8a4480bf127402f8ab502fa2a52057c33313dd01860428060814f022405381f903ad029e19989aa803304842c780af0032029c26c833514a5029e0908587014d02be118858f024202bc48b831d124502be19883271481006600c893281271b1c04940a7803203f2051c3331219024e1eb8ee281130ca40e2408586ae02142c38032810b01bc77280850462029c02740858b9a029c03780ab014603740288085012601f42c7845d0112297a055c5870299029e1998231014e02140bb40a78666021401b83330b1e17340378ed111d600d40288ab4814b173404340a38b1e26f202ac58f00a9024e2c78a4c81230d240da8069030502162198d0500dd))) (q (q (ReplayFast.packedGroup 5 0xc202cc05900c601641de803b00ad00fe00c83c5007600fa031c03b00a501861e583c7007a00ec00283cb00a5004e0e682071509001e003801280bf001c433405d800e067a02dc00715a501660038a5880af001c4974055800e249a029c007126d013e0038944809b001c552404b800e2afa024c00711f1011e00389968087001c55c4041800e24aa01fc007131500f60038a9a8073001c48d402d800e286a015c00713a5009e00389da8047001c472401f800e242200cc00711a5005e0c980e4800b001c002400f800e038c00240038046003c00b800302b63b7c0f1803f003e00b200bc017001e00fc68380110006056c6ac8019013a06cc3328b4f0be635040894019801e005c2fa81b2802f000c0ad8edf001e00fc6838011002e027400c81e5032e009c04e8501008d009e04e84210b96023470081ae8033000c0ad8edf03023bf468381f302c601cc04180c11c02192200bc5eb0d6e01e40d4400f9dbe005c0f4803901f2004400780190006056c05e806c801f001c2a8800f15660ccc52e40179dbe005c0f181811dfa004468384210b96000c0ad81ff0056025401380c1017e16cc06684410126042200bc0390022012400b802a8073000c0ad8edf1a0e00e40f4848709ba044426d40398006056c76f81811dfa004468381630182039c10a8099005602b40f9857309b500ae01e8039000e00ac48d4039800e2012016c1b30cca030a00fc0ad03610076003892b078a24da00cc00719ea2aca00bc2c701720b42008c12b0046001c00c80430006056c0ed82d9083a07fc220818911fe383c52c81090d861afc5778a19013206b40a186b70022005c2a88e23003a189c05883e1050a28cc1468cc51992332c2758a36803300b40148edf0302341c0a382190ed60264001815b03b6007c04b8018805b006c014c007124e00860038329126d007e00383271516164c5414019890e04e42be4003800e000c2e280d10059000e01180028013001c21f4003803e000c2b281ff00120082001c02d003200e400f84410aca3b7c01480028073012419e801f0aca00e401ec007019500e670786c10b9607fc18683d70ab216cc27384e50142018c01f81c08033006400f81710072383a01ac0070666246a016c0070b06252200cc01f0aca006200fc01f0b8a008a00fc007003e00b401a803b124d00b6003801f0b0600b421b8949023e0cec51c402d800e00b201dc00701a100b601680d10067001c4a44031800e2af2016c0071536001c193892a8007341c21085cb03fe000a015c32d1211007e00f802b005a001c19e8926805b0d5c011c6fd004500ae194801f8256007c00380eb00e1) (ReplayFast.packedGroup 4 0x6200fc5950065004e009800d00a6000c00f8adf1dbe05940b88062803f00e4009833300a500560ff8026802704ac00640118dfe016c00980370021004e02d80050019004600680b700210036009800d14c1004e029800d1a3e018a006c6ff005200ac02086ff0002008402480530852008c20384470f021cec01985bf142e2c441068019001a00e400980510b060052006c05302da003419c801e80571bfc00080210092014c2148023080e111c3c0873b0079008611880550fa60082013cedf1dfa009c2e5801d0b65009e27381e701a9005e01d802a8027004c02780d70045004e06980cf004d002e00b800b067a004a00bc00900171f4c005800500822d3c00c83c701fe10ec1f18016801700ec0178891001600e418f823100a900be00580130076048401a400b824200bc6d88125025200ec01f80570016045c0a381b6801720f402a842b00262d3c00c800b009a008a01fc6ff007e026c022404d841600ca01fc6ff0cf6036a01ec99d006500ae01e802b009a04d4018401380260484029401381fe00ac01d8b4f087601341f1803d0062011c1db8012803b15540ca400b80c2001a000c061000200fc02340018002016400e803b0792017c031830d001600d200ec001067a0072031c32900a9000602c80630d8e0002031c04b0b06)) (q (ReplayFast.packedGroup 3 0x734030813100160014000803b00290006098803b00020f8c00285c916c23b7c77e801880030014006803b0006341c76f8efd0b9610840ff800107c6003c29c8c7d0aa20094626805d003a121c2d9857f09f63b2c0c48016800b0014011800c800b006c002801280370014006801b067a011c2c588ff0095006e00280168027004c0064019803a381a00bc01b0019003e00780428023004c00884130031004e00d81310026000c19e80170062160c05d4023867a005a00dc33d0035003e007833d00190026004800c800704c4001402180b6003200fc0050019006619a833b0059004e01d800d802600342e5801f19e6) (ReplayFast.packedGroup 0 0xda400f8011000e04c401080010b160552000c1310012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24329 : (runProg 6 (evenMask 217) (s24329,get4 s24329 0) p24329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h64 h80 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4065,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z5261 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6793,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2518 113)⟩,⟨⟨Z141,Z4404,Z141,Z141⟩,⟨Z984,(R Z5544 u106 106),Z984,Z984⟩,⟨(R Z1787 u39 39),(R (R Z7444 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2787⟩,⟨⟨Z295,Z4789,Z295,Z295⟩,⟨Z1148,Z6062,Z1148,Z1148⟩,Z1960,(R u127 Z3300 127)⟩,⟨⟨Z486,(R Z4972 u106 106),Z486,Z486⟩,⟨Z1362,Z6350,Z1362,Z1362⟩,(R u44 Z2243 44),Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4164 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z745 u16 16),Z5334,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7054,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2554 113)⟩,⟨⟨Z181,Z4555,Z181,Z181⟩,⟨(R u24 Z1001 24),(R Z5633 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z1823 44),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z335 103),Z4817,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1206 24),Z6134,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u103 Z2015 103),Z3373⟩,⟨⟨Z522,(R Z5037 u106 106),Z522,Z522⟩,⟨Z1402,Z6434,Z1402,Z1402⟩,(R u45 Z2303 45),Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4276,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R Z5424 u106 106),Z883,Z883⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7200 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z227 65),Z4734,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1030,(R Z5754 u106 106),Z1030,Z1030⟩,⟨Z1845,Z7586,Z1845,Z1845⟩,(R u127 Z3038 127)⟩,⟨⟨Z366,(R Z4869 u106 106),Z366,Z366⟩,⟨Z1254,Z6210,Z1254,Z1254⟩,(R Z2052 u39 39),Z3458⟩,⟨⟨Z558,Z5106,Z558,Z558⟩,⟨(R u60 Z1423 60),Z6554,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2338 45),Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4341 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z933,Z5475,Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7317,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2678 u124 124)⟩,⟨⟨Z276,(R Z4761 u106 106),Z276,Z276⟩,⟨(R u93 Z1083 93),Z5990,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z1905 109),(R u126 Z3195 126)⟩,⟨⟨Z429,(R Z4930 u106 106),Z429,Z429⟩,⟨Z1327,(R (R Z6306 u16 16) u80 80),Z1327,Z1327⟩,Z2156,Z3517⟩,⟨⟨(R u44 Z585 44),Z5193,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1461 u124 124),(R Z6626 u64 64),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u49 Z2497 49),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4096 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z692 u16 16),Z5271,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z6812,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2526 49)⟩,⟨⟨Z165,Z4476,Z165,Z165⟩,⟨Z989,(R Z5566 u106 106),Z989,Z989⟩,⟨(R u103 Z1797 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z299,Z4794,Z299,Z299⟩,⟨Z1167,Z6082,Z1167,Z1167⟩,Z1967,Z3319⟩,⟨⟨Z497,Z4981,Z497,Z497⟩,⟨Z1369,Z6378,Z1369,Z1369⟩,(R u44 Z2251 44),Z3620⟩⟩,⟨⟨⟨Z35,Z4210,Z35,Z35⟩,⟨Z750,Z5357,Z750,Z750⟩,⟨(R u29 Z1556 29),Z7082,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2558 113)⟩,⟨⟨Z185,Z4572,Z185,Z185⟩,⟨Z1005,Z5675,Z1005,Z1005⟩,⟨(R u44 Z1827 44),(R Z7500 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z344 103),(R Z4831 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6154,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R (R u103 Z2025 103) u111 111),Z3384⟩,⟨⟨Z536,Z5068,Z536,Z536⟩,⟨Z1408,Z6498,Z1408,Z1408⟩,(R u109 Z2315 109),Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4288 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R Z5436 u106 106),Z907,Z907⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7293 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2615 113)⟩,⟨⟨Z247,Z4738,Z247,Z247⟩,⟨(R Z1037 u88 88),Z5802,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1851,Z7706,Z1851,Z1851⟩,(R Z3049 u124 124)⟩,⟨⟨Z383,(R Z4884 u106 106),Z383,Z383⟩,⟨(R u93 Z1281 93),(R (R Z6235 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u103 Z2063 103),Z3467⟩,⟨⟨Z562,Z5122,Z562,Z562⟩,⟨(R u60 Z1431 60),Z6570,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2364 109),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4350,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z957,Z5494,Z957,Z957⟩,⟨Z1734,(R (R Z7401 u16 16) u80 80),Z1734,Z1734⟩,(R u113 Z2708 113)⟩,⟨⟨Z283,Z4769,Z283,Z283⟩,⟨(R u24 Z1107 24),Z6010,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z1924,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u65 Z446 65),Z4942,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z6314 u16 16) u80 80),Z1343,Z1343⟩,(R u44 Z2197 44),Z3564⟩,⟨⟨Z605,Z5208,Z605,Z605⟩,⟨(R u29 Z1473 29),Z6666,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2506 113),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z696,Z5314,Z696,Z696⟩,⟨(R u93 Z1528 93),Z6842,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2530 49)⟩,⟨⟨Z173,Z4516,Z173,Z173⟩,⟨Z993,Z5593,Z993,Z993⟩,⟨(R u103 Z1808 103),(R (R Z7466 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u56 Z2846 56)⟩,⟨⟨(R Z323 u39 39),Z4802,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1195 u88 88),(R Z6098 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z1972,Z3333⟩,⟨⟨(R Z507 u106 106),Z5003,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1383,Z6394,Z1383,Z1383⟩,(R u44 Z2255 44),Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4236,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z5376,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1580 93),Z7089,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2587 49)⟩,⟨⟨Z190,Z4603,Z190,Z190⟩,⟨Z1009,Z5711,Z1009,Z1009⟩,⟨Z1831,Z7520,Z1831,Z1831⟩,(R u60 Z2962 60)⟩,⟨⟨Z353,Z4850,Z353,Z353⟩,⟨(R u24 Z1215 24),Z6170,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2030,Z3417⟩,⟨⟨Z544,Z5088,Z544,Z544⟩,⟨Z1412,Z6522,Z1412,Z1412⟩,(R u109 Z2326 109),Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4314,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z5455,Z922,Z922⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7302 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2628⟩,⟨⟨Z262,(R Z4744 u106 106),Z262,Z262⟩,⟨(R Z1041 u88 88),Z5954,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1860,Z7735,Z1860,Z1860⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R Z401 u80 80),Z4907,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z6254,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2082 u120 120),Z3493⟩,⟨⟨Z568,Z5142,Z568,Z568⟩,⟨Z1442,Z6590,Z1442,Z1442⟩,Z2435,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4378,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,Z5516,Z962,Z962⟩,⟨Z1754,(R (R Z7408 u16 16) u80 80),Z1754,Z1754⟩,(R u56 Z2750 56)⟩,⟨⟨Z287,Z4774,Z287,Z287⟩,⟨Z1140,(R Z6026 u64 64),Z1140,Z1140⟩,Z1943,(R u127 Z3246 127)⟩,⟨⟨Z465,Z4954,Z465,Z465⟩,⟨Z1353,(R (R Z6330 u16 16) u80 80),Z1353,Z1353⟩,Z2229,Z3572⟩,⟨⟨(R Z615 u108 108),Z5216,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1486 93),Z6690,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2510 113),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z720 u80 80),Z5321,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2550 113)⟩,⟨⟨Z177,Z4534,Z177,Z177⟩,⟨Z997,Z5602,Z997,Z997⟩,⟨Z1819,(R (R Z7481 u16 16) u80 80),Z1819,Z1819⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R u103 Z330 103),Z4807,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1199 u88 88),Z6114,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u103 Z2006 103),Z3352⟩,⟨⟨(R Z511 u106 106),(R Z5014 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1395,Z6414,Z1395,Z1395⟩,(R u60 (R u44 Z2261 44) 60),Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4265,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5398 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z7174,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2591 49)⟩,⟨⟨Z194,(R Z4655 u106 106),Z194,Z194⟩,⟨Z1023,Z5720,Z1023,Z1023⟩,⟨(R u44 Z1835 44),Z7537,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2999⟩,⟨⟨(R u24 Z359 24),Z4859,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6190,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R u56 Z2046 56),Z3451⟩,⟨⟨Z548,Z5092,Z548,Z548⟩,⟨(R u60 Z1417 60),Z6538,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2331 45),Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4331,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,Z5464,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7307,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2664⟩,⟨⟨Z268,Z4753,Z268,Z268⟩,⟨(R u93 Z1070 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1867,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4922,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1310,Z6278,Z1310,Z1310⟩,(R Z2133 u106 106),Z3500⟩,⟨⟨(R u44 Z575 44),(R Z5158 u106 106),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1450,Z6610,Z1450,Z1450⟩,(R (R (R Z2484 u80 80) u108 108) u111 111),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4388,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z5533,Z970,Z970⟩,⟨Z1761,(R (R Z7421 u16 16) u80 80),Z1761,Z1761⟩,(R u126 Z2777 126)⟩,⟨⟨Z291,Z4779,Z291,Z291⟩,⟨(R Z1144 u88 88),(R (R Z6042 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z1950,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z475,Z4961,Z475,Z475⟩,⟨Z1357,(R (R Z6342 u16 16) u80 80),Z1357,Z1357⟩,(R (R Z2237 u108 108) u111 111),Z3593⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5230,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z6729,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2514 113),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4068,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5262,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z6795,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2519 113)⟩,⟨⟨Z162,Z4432,Z162,Z162⟩,⟨Z985,Z5546,Z985,Z985⟩,⟨(R Z1788 u39 39),(R (R Z7445 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z296,Z4790,Z296,Z296⟩,⟨(R u24 Z1154 24),Z6066,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z1962,(R u126 Z3306 126)⟩,⟨⟨Z488,Z4974,Z488,Z488⟩,⟨Z1363,Z6358,Z1363,Z1363⟩,(R u60 (R u44 Z2245 44) 60),Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4171,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),Z5335,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,(R (R Z7068 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2555 113)⟩,⟨⟨Z182,Z4556,Z182,Z182⟩,⟨(R u24 Z1002 24),Z5657,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1824,Z7490,Z1824,Z1824⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z336 103),(R Z4819 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1207 24),Z6138,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u103 Z2016 103),Z3375⟩,⟨⟨Z524,Z5042,Z524,Z524⟩,⟨Z1404,Z6438,Z1404,Z1404⟩,(R u45 Z2304 45),Z3679⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4278,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z904,Z5426,Z904,Z904⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z232 65),Z4735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1031,(R Z5769 u106 106),Z1031,Z1031⟩,⟨Z1847,Z7591,Z1847,Z1847⟩,(R u127 Z3042 127)⟩,⟨⟨(R u24 Z369 24),Z4870,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1255 29),Z6214,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u103 Z2057 103),Z3460⟩,⟨⟨Z559,(R Z5108 u106 106),Z559,Z559⟩,⟨Z1425,Z6558,Z1425,Z1425⟩,(R u126 (R u109 Z2358 109) 126),Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4342 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z934,Z5476,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7318,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z277,Z4762,Z277,Z277⟩,⟨Z1091,Z5994,Z1091,Z1091⟩,(R u109 Z1906 109),(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u65 Z434 65),Z4932,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R (R Z6307 u16 16) u80 80),Z1330,Z1330⟩,Z2161,Z3547⟩,⟨⟨Z593,Z5194,Z593,Z593⟩,⟨(R Z1462 u124 124),Z6654,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2498 49),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4100,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R Z5293 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),Z6833,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2527 49)⟩,⟨⟨Z166,Z4495,Z166,Z166⟩,⟨(R u24 Z990 24),(R Z5567 u106 106),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 Z1798 103),(R (R Z7455 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u127 Z2831 127)⟩,⟨⟨Z300,Z4799,Z300,Z300⟩,⟨Z1186,Z6086,Z1186,Z1186⟩,Z1968,Z3320⟩,⟨⟨Z499,Z4986,Z499,Z499⟩,⟨Z1370,Z6382,Z1370,Z1370⟩,(R u60 (R u44 Z2252 44) 60),Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4227 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z771 u80 80),Z5367,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),Z7084,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2575⟩,⟨⟨Z186,(R Z4595 u106 106),Z186,Z186⟩,⟨(R u24 Z1006 24),(R Z5688 u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1828,Z7512,Z1828,Z1828⟩,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z345 103),Z4833,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z6158,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,(R (R u103 Z2027 103) u111 111),Z3385⟩,⟨⟨Z539,Z5073,Z539,Z539⟩,⟨Z1409,Z6502,Z1409,Z1409⟩,(R u109 Z2317 109),Z3729⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4294,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z5445,Z908,Z908⟩,⟨(R Z1654 u88 88),(R (R Z7294 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2616 113)⟩,⟨⟨Z255,Z4740,Z255,Z255⟩,⟨(R Z1038 u88 88),(R Z5838 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1854,Z7718,Z1854,Z1854⟩,(R u60 Z3054 60)⟩,⟨⟨Z386,Z4889,Z386,Z386⟩,⟨(R u93 Z1286 93),Z6238,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u103 Z2065 103),Z3488⟩,⟨⟨Z563,Z5133,Z563,Z563⟩,⟨(R u60 Z1432 60),Z6578,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u126 (R u109 Z2365 109) 126),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4351,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z958,Z5510,Z958,Z958⟩,⟨Z1735,(R (R Z7402 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2720 113)⟩,⟨⟨Z284,Z4770,Z284,Z284⟩,⟨(R u24 Z1108 24),Z6014,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z1936,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z455,Z4946,Z455,Z455⟩,⟨Z1347,(R (R Z6315 u16 16) u80 80),Z1347,Z1347⟩,(R u44 Z2198 44),Z3566⟩,⟨⟨(R Z612 u80 80),Z5211,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1483 29),(R Z6670 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2507 113),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z714,Z5317,Z714,Z714⟩,⟨(R u93 Z1529 93),Z6850,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2531 49)⟩,⟨⟨Z174,Z4518,Z174,Z174⟩,⟨(R u24 Z994 24),Z5598,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1809 103),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨(R Z325 u39 39),Z4803,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1196 u88 88),Z6102,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z1974,Z3335⟩,⟨⟨(R Z508 u106 106),(R Z5005 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1388,(R Z6398 u64 64),Z1388,Z1388⟩,(R u60 (R u44 Z2256 44) 60),Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5377,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z7092,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2588 49)⟩,⟨⟨Z191,Z4604,Z191,Z191⟩,⟨Z1017,Z5712,Z1017,Z1017⟩,⟨(R u44 Z1832 44),Z7522,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u126 Z2979 126)⟩,⟨⟨Z354,(R Z4852 u106 106),Z354,Z354⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z6174 u16 16) u80 80),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R u56 Z2042 56),Z3422⟩,⟨⟨Z545,Z5089,Z545,Z545⟩,⟨Z1413,Z6533,Z1413,Z1413⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3741⟩⟩,⟨⟨⟨Z87,Z4316,Z87,Z87⟩,⟨Z923,(R Z5457 u106 106),Z923,Z923⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7304 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z263,Z4746,Z263,Z263⟩,⟨Z1042,Z5958,Z1042,Z1042⟩,⟨Z1863,Z7738,Z1863,Z1863⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R Z402 u88 88),Z4910,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1299 93),Z6258,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2121 109),Z3495⟩,⟨⟨(R u44 Z569 44),Z5143,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1444,Z6594,Z1444,Z1444⟩,(R (R Z2459 u16 16) u64 64),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z967,(R Z5525 u106 106),Z967,Z967⟩,⟨Z1757,(R (R Z7409 u16 16) u80 80),Z1757,Z1757⟩,(R u126 Z2768 126)⟩,⟨⟨Z288,Z4775,Z288,Z288⟩,⟨Z1141,Z6030,Z1141,Z1141⟩,Z1947,(R u127 Z3255 127)⟩,⟨⟨Z466,Z4955,Z466,Z466⟩,⟨Z1354,(R (R Z6334 u16 16) u80 80),Z1354,Z1354⟩,Z2230,Z3574⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5217,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z6694,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2511 113),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z721 u80 80),Z5322,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6938 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2551 113)⟩,⟨⟨Z178,Z4535,Z178,Z178⟩,⟨Z998,Z5603,Z998,Z998⟩,⟨(R u44 Z1820 44),(R (R Z7484 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨Z332,Z4808,Z332,Z332⟩,⟨Z1200,Z6118,Z1200,Z1200⟩,(R u103 Z2009 103),Z3353⟩,⟨⟨Z512,Z5015,Z512,Z512⟩,⟨Z1396,Z6418,Z1396,Z1396⟩,(R u60 (R u44 Z2262 44) 60),Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4270,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5420,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u1 Z195 1),(R Z4656 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,(R Z5732 u106 106),Z1024,Z1024⟩,⟨(R u44 Z1836 44),(R Z7538 u64 64),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u60 Z3009 60)⟩,⟨⟨Z360,(R Z4861 u106 106),Z360,Z360⟩,⟨(R u56 (R u24 Z1220 24) 56),Z6194,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,(R u56 Z2047 56),Z3452⟩,⟨⟨Z551,Z5093,Z551,Z551⟩,⟨Z1419,Z6539,Z1419,Z1419⟩,(R u45 Z2333 45),Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4332,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R Z5466 u106 106),Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7310,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z269,Z4755,Z269,Z269⟩,⟨(R u93 Z1076 93),Z5974,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z1868 u108 108),(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z406,Z4923,Z406,Z406⟩,⟨Z1321,Z6282,Z1321,Z1321⟩,(R u44 Z2150 44),Z3501⟩,⟨⟨Z579,Z5160,Z579,Z579⟩,⟨Z1451,Z6614,Z1451,Z1451⟩,(R (R Z2485 u80 80) u111 111),Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4395 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z972,(R Z5535 u106 106),Z972,Z972⟩,⟨(R Z1762 u106 106),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u126 Z2778 126)⟩,⟨⟨Z292,Z4784,Z292,Z292⟩,⟨(R Z1145 u88 88),Z6046,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z1954,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z476,Z4966,Z476,Z476⟩,⟨Z1358,(R (R Z6343 u16 16) u80 80),Z1358,Z1358⟩,(R (R Z2238 u108 108) u111 111),Z3595⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5248,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2515 113),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4084,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5263,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z6800,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2521 113)⟩,⟨⟨Z163,Z4451,Z163,Z163⟩,⟨Z986,(R Z5552 u106 106),Z986,Z986⟩,⟨Z1789,(R (R Z7447 u16 16) u80 80),Z1789,Z1789⟩,(R u127 Z2828 127)⟩,⟨⟨Z297,(R Z4792 u106 106),Z297,Z297⟩,⟨(R u24 Z1155 24),Z6070,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z1963,Z3317⟩,⟨⟨Z491,Z4979,Z491,Z491⟩,⟨Z1365,Z6362,Z1365,Z1365⟩,(R u44 Z2246 44),Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z747 u16 16),Z5343,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z7074 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2556 113)⟩,⟨⟨Z183,Z4568,Z183,Z183⟩,⟨Z1003,Z5658,Z1003,Z1003⟩,⟨Z1825,Z7495,Z1825,Z1825⟩,(R u113 Z2928 113)⟩,⟨⟨(R u103 Z341 103),Z4820,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z6146,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,(R u103 Z2022 103),Z3378⟩,⟨⟨Z525,Z5058,Z525,Z525⟩,⟨Z1406,(R Z6446 u64 64),Z1406,Z1406⟩,(R u45 Z2312 45),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4280,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z905,Z5432,Z905,Z905⟩,⟨Z1606,Z7210,Z1606,Z1606⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z233 65),Z4736,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1035,Z5774,Z1035,Z1035⟩,⟨Z1848,Z7691,Z1848,Z1848⟩,(R u127 Z3043 127)⟩,⟨⟨(R u24 Z372 24),Z4871,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1267 29),Z6218,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u103 Z2060 103),Z3462⟩,⟨⟨Z560,Z5110,Z560,Z560⟩,⟨(R u60 Z1426 60),Z6562,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2359 109),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4343 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z936,(R Z5488 u106 106),Z936,Z936⟩,⟨Z1712,(R (R Z7398 u16 16) u80 80),Z1712,Z1712⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z281,Z4763,Z281,Z281⟩,⟨Z1095,Z5998,Z1095,Z1095⟩,(R u109 (R u103 Z1911 103) 109),(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u65 Z440 65),Z4937,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R (R Z6310 u16 16) u80 80),Z1335,Z1335⟩,Z2189,Z3555⟩,⟨⟨Z594,Z5197,Z594,Z594⟩,⟨(R Z1464 u124 124),Z6658,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u49 Z2502 49),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4103,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),Z5298,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),Z6839,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2528 49)⟩,⟨⟨Z167,Z4496,Z167,Z167⟩,⟨Z991,Z5572,Z991,Z991⟩,⟨Z1799,(R (R Z7459 u16 16) u80 80),Z1799,Z1799⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z308,Z4800,Z308,Z308⟩,⟨Z1190,Z6090,Z1190,Z1190⟩,Z1969,Z3321⟩,⟨⟨Z502,Z4991,Z502,Z502⟩,⟨Z1380,Z6386,Z1380,Z1380⟩,(R u44 Z2253 44),Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4228 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z5368,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1565 29),Z7085,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2578 49)⟩,⟨⟨Z187,(R Z4596 u106 106),Z187,Z187⟩,⟨(R u24 Z1007 24),Z5693,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u44 Z1829 44),Z7513,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u103 Z346 103),Z4840,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1212 24),Z6162,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R (R u103 Z2028 103) u111 111),Z3388⟩,⟨⟨Z541,Z5079,Z541,Z541⟩,⟨Z1410,Z6510,Z1410,Z1410⟩,(R u109 Z2322 109),Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4295,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,(R Z5447 u106 106),Z920,Z920⟩,⟨(R Z1655 u80 80),(R (R Z7296 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2617 113)⟩,⟨⟨Z256,Z4741,Z256,Z256⟩,⟨Z1039,Z5875,Z1039,Z1039⟩,⟨Z1856,Z7721,Z1856,Z1856⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z392,Z4905,Z392,Z392⟩,⟨(R u93 Z1287 93),Z6242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2069,Z3489⟩,⟨⟨Z565,Z5138,Z565,Z565⟩,⟨Z1440,Z6582,Z1440,Z1440⟩,(R u45 Z2386 45),Z3857⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z959,(R Z5514 u106 106),Z959,Z959⟩,⟨Z1736,(R (R Z7403 u16 16) u80 80),Z1736,Z1736⟩,(R Z2731 u125 125)⟩,⟨⟨Z285,Z4771,Z285,Z285⟩,⟨(R u24 Z1111 24),Z6018,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z1937,(R u127 Z3242 127)⟩,⟨⟨Z459,Z4952,Z459,Z459⟩,⟨Z1348,(R (R Z6318 u16 16) u80 80),Z1348,Z1348⟩,(R u44 Z2199 44),Z3568⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5212,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z6674,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2508 113),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z715,Z5318,Z715,Z715⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6857,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2532 49)⟩,⟨⟨Z175,(R Z4527 u106 106),Z175,Z175⟩,⟨(R u24 Z995 24),Z5599,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1815,(R (R Z7477 u16 16) u80 80),Z1815,Z1815⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨Z328,Z4804,Z328,Z328⟩,⟨(R Z1197 u88 88),Z6106,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z1975,Z3339⟩,⟨⟨(R Z509 u106 106),Z5006,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1391,Z6406,Z1391,Z1391⟩,(R u60 (R u44 Z2258 44) 60),Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4256,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5383 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z7093,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2589 49)⟩,⟨⟨Z192,(R Z4651 u106 106),Z192,Z192⟩,⟨Z1018,(R Z5718 u106 106),Z1018,Z1018⟩,⟨(R u44 Z1833 44),Z7525,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u24 Z356 24),Z4853,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z6178,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,(R u56 Z2044 56),Z3424⟩,⟨⟨Z546,Z5090,Z546,Z546⟩,⟨Z1414,Z6534,Z1414,Z1414⟩,Z2329,Z3756⟩⟩,⟨⟨⟨Z88,Z4326,Z88,Z88⟩,⟨Z924,Z5458,Z924,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7305 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z265,Z4751,Z265,Z265⟩,⟨(R u29 Z1044 29),Z5962,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u108 108),Z7742,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4911,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1304,Z6262,Z1304,Z1304⟩,(R u109 Z2122 109),Z3496⟩,⟨⟨Z573,Z5148,Z573,Z573⟩,⟨Z1445,(R Z6598 u64 64),Z1445,Z1445⟩,Z2475,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4384,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z5527,Z968,Z968⟩,⟨(R Z1759 u106 106),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u126 Z2769 126)⟩,⟨⟨Z289,(R Z4777 u106 106),Z289,Z289⟩,⟨(R Z1142 u88 88),Z6034,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z1948,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z471,Z4957,Z471,Z471⟩,⟨Z1355,(R (R Z6338 u16 16) u80 80),Z1355,Z1355⟩,Z2235,Z3575⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5224,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R Z6698 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z722,Z5330,Z722,Z722⟩,⟨(R u93 Z1534 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2552 113)⟩,⟨⟨Z179,Z4536,Z179,Z179⟩,⟨Z999,Z5608,Z999,Z999⟩,⟨Z1821,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨(R u103 Z333 103),Z4815,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1203 24),Z6126,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u103 Z2010 103),Z3357⟩,⟨⟨Z518,Z5016,Z518,Z518⟩,⟨Z1400,Z6426,Z1400,Z1400⟩,(R u44 Z2264 44),Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4272,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5421,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7191 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z221 65),Z4675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1025,(R Z5733 u106 106),Z1025,Z1025⟩,⟨Z1837,Z7553,Z1837,Z1837⟩,(R Z3025 u63 63)⟩,⟨⟨(R u24 Z363 24),Z4862,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z6198,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,Z2048,Z3454⟩,⟨⟨Z554,(R Z5095 u106 106),Z554,Z554⟩,⟨(R u60 Z1420 60),Z6546,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2334 45),Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4334,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z931,Z5468,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7311,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z270,Z4757,Z270,Z270⟩,⟨(R u93 Z1077 93),Z5978,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z1869 u108 108),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4926,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R (R Z6294 u16 16) u80 80),Z1322,Z1322⟩,(R u44 Z2151 44),Z3505⟩,⟨⟨(R u44 Z580 44),(R Z5173 u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1453,Z6618,Z1453,Z1453⟩,(R u49 Z2490 49),Z3980⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4400,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,Z5536,Z979,Z979⟩,⟨(R Z1763 u106 106),(R (R Z7436 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u126 Z2780 126)⟩,⟨⟨Z293,Z4785,Z293,Z293⟩,⟨Z1146,Z6050,Z1146,Z1146⟩,Z1956,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z478,Z4968,Z478,Z478⟩,⟨Z1359,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1359,Z1359⟩,(R (R Z2240 u108 108) u111 111),Z3613⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5253,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2516 113),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4095 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z671,(R Z5270 u106 106),Z671,Z671⟩,⟨(R u29 Z1503 29),Z6807,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2525 49)⟩,⟨⟨Z164,Z4452,Z164,Z164⟩,⟨Z988,Z5554,Z988,Z988⟩,⟨(R u103 Z1796 103),(R (R Z7451 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u103 Z2829 103)⟩,⟨⟨Z298,Z4793,Z298,Z298⟩,⟨(R u24 Z1158 24),Z6078,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z1966,Z3318⟩,⟨⟨Z496,Z4980,Z496,Z496⟩,⟨Z1368,Z6366,Z1368,Z1368⟩,(R u60 (R u44 Z2248 44) 60),Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4200,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z748 u16 16),Z5353,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2557 113)⟩,⟨⟨Z184,Z4571,Z184,Z184⟩,⟨Z1004,Z5666,Z1004,Z1004⟩,⟨(R u44 Z1826 44),Z7499,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z342 103),Z4821,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1209 24),Z6150,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R (R u103 Z2024 103) u111 111),Z3382⟩,⟨⟨Z531,Z5059,Z531,Z531⟩,⟨Z1407,Z6494,Z1407,Z1407⟩,(R u109 Z2314 109),Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4286 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z906,Z5434,Z906,Z906⟩,⟨(R (R Z1629 u16 16) u64 64),Z7254,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2614 113)⟩,⟨⟨Z244,Z4737,Z244,Z244⟩,⟨(R Z1036 u88 88),(R Z5797 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1850,Z7694,Z1850,Z1850⟩,(R u127 Z3044 127)⟩,⟨⟨Z380,(R Z4883 u106 106),Z380,Z380⟩,⟨Z1278,(R (R Z6234 u16 16) u80 80),Z1278,Z1278⟩,(R u103 Z2061 103),Z3463⟩,⟨⟨Z561,Z5117,Z561,Z561⟩,⟨(R u60 Z1429 60),(R Z6566 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u126 (R u109 Z2363 109) 126),Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4348,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z941,(R Z5489 u106 106),Z941,Z941⟩,⟨Z1723,(R (R Z7400 u16 16) u80 80),Z1723,Z1723⟩,Z2681⟩,⟨⟨Z282,Z4768,Z282,Z282⟩,⟨(R u24 Z1098 24),Z6006,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u109 (R u103 Z1912 103) 109),(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u65 Z441 65),Z4941,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R (R Z6311 u16 16) u80 80),Z1342,Z1342⟩,(R u44 Z2191 44),Z3563⟩,⟨⟨Z599,Z5198,Z599,Z599⟩,⟨(R u29 Z1469 29),Z6662,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2505 49),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z695 u16 16),Z5313,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),Z6840,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2529 49)⟩,⟨⟨Z172,Z4515,Z172,Z172⟩,⟨Z992,Z5587,Z992,Z992⟩,⟨Z1800,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1800,Z1800⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z321,Z4801,Z321,Z321⟩,⟨Z1193,Z6094,Z1193,Z1193⟩,Z1971,Z3328⟩,⟨⟨Z506,Z4997,Z506,Z506⟩,⟨Z1382,Z6390,Z1382,Z1382⟩,(R u60 (R u44 Z2254 44) 60),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4235,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z5373,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1567 29),Z7086,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2579 49)⟩,⟨⟨Z188,Z4602,Z188,Z188⟩,⟨(R u24 Z1008 24),(R Z5710 u106 106),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1830,Z7516,Z1830,Z1830⟩,Z2946⟩,⟨⟨Z347,Z4844,Z347,Z347⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z6166 u64 64),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R (R u103 Z2029 103) u111 111),Z3408⟩,⟨⟨Z542,Z5083,Z542,Z542⟩,⟨Z1411,Z6518,Z1411,Z1411⟩,(R u109 Z2324 109),Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4296,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,Z5449,Z921,Z921⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7298 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2626⟩,⟨⟨Z261,Z4742,Z261,Z261⟩,⟨(R Z1040 u88 88),(R (R Z5895 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1857,Z7733,Z1857,Z1857⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4906,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z6250,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2074,Z3491⟩,⟨⟨Z567,(R Z5141 u106 106),Z567,Z567⟩,⟨Z1441,Z6586,Z1441,Z1441⟩,(R u45 Z2395 45),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4376,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,Z5515,Z960,Z960⟩,⟨Z1751,(R (R Z7405 u16 16) u80 80),Z1751,Z1751⟩,Z2734⟩,⟨⟨Z286,Z4773,Z286,Z286⟩,⟨Z1114,Z6022,Z1114,Z1114⟩,Z1940,(R u127 Z3244 127)⟩,⟨⟨Z460,Z4953,Z460,Z460⟩,⟨Z1349,(R (R Z6326 u16 16) u80 80),Z1349,Z1349⟩,Z2209,Z3570⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5215 u106 106),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z6678,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2509 113),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z719 u80 80),(R Z5320 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2549 113)⟩,⟨⟨Z176,(R Z4528 u106 106),Z176,Z176⟩,⟨(R u24 Z996 24),(R Z5601 u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1818,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1818,Z1818⟩,(R u56 Z2852 56)⟩,⟨⟨Z329,(R Z4806 u106 106),Z329,Z329⟩,⟨(R Z1198 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u103 Z2004 103),Z3351⟩,⟨⟨(R Z510 u106 106),Z5007,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,Z6410,Z1394,Z1394⟩,(R u60 (R u44 Z2259 44) 60),Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4258,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5385,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7129,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2590 49)⟩,⟨⟨Z193,(R Z4652 u106 106),Z193,Z193⟩,⟨Z1019,Z5719,Z1019,Z1019⟩,⟨Z1834,Z7533,Z1834,Z1834⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z357,Z4854,Z357,Z357⟩,⟨(R u24 Z1218 24),Z6182,(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z2045,Z3430⟩,⟨⟨Z547,Z5091,Z547,Z547⟩,⟨Z1416,Z6535,Z1416,Z1416⟩,(R u45 Z2330 45),Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4330,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,Z5459,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z267,Z4752,Z267,Z267⟩,⟨Z1065,Z5966,Z1065,Z1065⟩,⟨(R Z1866 u108 108),Z7756,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4914 u106 106),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1307,Z6270,Z1307,Z1307⟩,(R u109 Z2128 109),Z3498⟩,⟨⟨(R u44 Z574 44),(R Z5150 u106 106),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1447,Z6606,Z1447,Z1447⟩,(R (R (R Z2483 u80 80) u108 108) u111 111),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4386,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z5532,Z969,Z969⟩,⟨(R Z1760 u106 106),(R (R Z7417 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2770⟩,⟨⟨Z290,Z4778,Z290,Z290⟩,⟨(R Z1143 u88 88),Z6038,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z1949,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z472,(R Z4959 u106 106),Z472,Z472⟩,⟨Z1356,(R (R Z6341 u16 16) u80 80),Z1356,Z1356⟩,(R (R Z2236 u108 108) u111 111),Z3591⟩,⟨⟨Z618,(R Z5228 u106 106),Z618,Z618⟩,⟨(R u93 Z1490 93),(R Z6710 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2513 113),(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4163 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z724,(R Z5333 u106 106),Z724,Z724⟩,⟨(R u126 (R u93 Z1535 93) 126),Z7039,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2553 113)⟩,⟨⟨Z180,Z4553,Z180,Z180⟩,⟨(R u24 Z1000 24),(R Z5610 u106 106),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1822,(R (R Z7486 u16 16) u80 80),Z1822,Z1822⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z334,Z4816,Z334,Z334⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6130,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,(R u103 Z2013 103),Z3359⟩,⟨⟨Z519,(R Z5036 u106 106),Z519,Z519⟩,⟨Z1401,Z6430,Z1401,Z1401⟩,(R u45 Z2299 45),Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5422,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z226 65),Z4733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1029,Z5738,Z1029,Z1029⟩,⟨(R u44 Z1838 44),Z7582,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u24 Z365 24),Z4863,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1222 24),Z6202,(R u24 Z1222 24),(R u24 Z1222 24)⟩,(R u56 Z2050 56),Z3455⟩,⟨⟨Z557,Z5097,Z557,Z557⟩,⟨(R u60 Z1422 60),Z6550,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 Z2336 45),Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4336,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z932,(R Z5474 u106 106),Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7314,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2677 u120 120)⟩,⟨⟨Z275,Z4758,Z275,Z275⟩,⟨(R u93 Z1082 93),Z5986,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 (R u103 Z1899 103) 109),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u1 Z420 1),Z4927,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1323,(R (R Z6298 u16 16) u80 80),Z1323,Z1323⟩,(R u44 Z2152 44),Z3506⟩,⟨⟨(R u44 Z581 44),Z5178,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1456,Z6622,Z1456,Z1456⟩,(R u49 Z2494 49),Z3986⟩⟩,⟨⟨⟨Z139,Z4403,Z139,Z139⟩,⟨Z983,Z5537,Z983,Z983⟩,⟨Z1765,(R (R Z7442 u16 16) u80 80),Z1765,Z1765⟩,(R Z2783 u120 120)⟩,⟨⟨Z294,Z4786,Z294,Z294⟩,⟨(R Z1147 u88 88),Z6058,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z1957,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z483,Z4970,Z483,Z483⟩,⟨Z1360,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1360,Z1360⟩,(R Z2241 u111 111),Z3614⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5259,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2517 113),Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24329 ok24329)
