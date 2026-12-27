import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s27668 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359063) (lf 8560181070686570725444) (lf 286725)) (node (lf 1400875) (lf 8264843990133075312664) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 8265105220901695832128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 6789140484234552836104) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 878300893584719896) (lf 11476787339) (lf 11476787339)) (node (lf 401455) (lf 963856087935860764) (lf 401455) (lf 401455)) (node (lf 100344827885064449117683724) (lf 828747552983023628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 8707610877302113878028) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525703317) (lf 105557613084702) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 954858784151683102) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 90168543707163) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 6789140491931134230550) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509813789) (lf 954863182198366262) (lf 6509813789) (lf 6509813789)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1130537660042870852) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 9002839861568947552294) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 129756331606096) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 7379472332187444281368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453701) (lf 9371954907919625748556) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 6789194527430081380360) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891447050372) (lf 1008895936929988632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995961004) (lf 7895990175650529263644) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 85221547442188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084186193) (lf 127552744914956) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 47832447000599) (lf 131948912074782) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 954863182198259742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419007622332438) (lf 1062940781927301158) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16510681272) (lf 6789149506826970382372) (lf 16510681272) (lf 16510681272))) (node (node (lf 303139) (lf 1008911876090257472) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 9371810776238875213870) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695248) (lf 1130537660848177232) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3506477) (lf 9003074048749571244070) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 7896026202248525037592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 747672307484549128) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194661) (lf 7674728314962298044424) (lf 7584194661) (lf 7584194661))) (node (node (lf 401423) (lf 810733699330375708) (lf 401423) (lf 401423)) (node (lf 64325255864371) (lf 7527172387765978988572) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 1130533258372415502) (lf 5436448841) (lf 5436448841)) (node (lf 132507057660081) (lf 747675612059320334) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677893641) (lf 1008913530458210348) (lf 1677893641) (lf 1677893641)) (node (lf 12416639129) (lf 1144024264971190302) (lf 12416639129) (lf 12416639129)) (node (lf 614427) (lf 1044931880975925296) (lf 614427) (lf 614427)) (node (lf 14093884494345342271550) (lf 8707691955289546227748) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1368103) (lf 1144026463994478659) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 8265042163909842763828) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1071986461069115419) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 8560181059691454447664) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 8855355973274968883224) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 1062934733338279944) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 135249057988616) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013707411) (lf 1080953531236483100) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 783720896249823262) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 747687700647411739) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852679253) (lf 1062927585975828494) (lf 7852679253) (lf 7852679253))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 7084333445201925619756) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1130533261190987832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3219847) (lf 1098968477622763556) (lf 3219847) (lf 3219847))) (node (node (lf 7046832167) (lf 1144037461594194016) (lf 7046832167) (lf 7046832167)) (node (lf 680003) (lf 8855355989767643299894) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 78074452492296) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 1098975074692530224) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 127556503011396) (lf 1204357)) (node (lf 15772000427) (lf 783709901133430808) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 9371954901322555981888) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 9002749773083725561864) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020136461) (lf 864780748853870616) (lf 3020136461) (lf 3020136461)) (node (lf 4362477613) (lf 6420241642551826022428) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082829) (lf 1130512367516958732) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946281) (lf 8707655913298387664908) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 109964249595934) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 1144009971319816222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1130500274633703462) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 8707610882799672016918) (lf 16577650871) (lf 16577650871))) (node (node (lf 532511) (lf 1144014371850010678) (lf 532511) (lf 532511)) (node (lf 499765) (lf 8855392013067104190508) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 1130531063107223622) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 882796795020214310) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 1062963869859545168) (lf 4630618117)) (node (lf 97318390292645) (lf 7084333434206809341976) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 9371954912317672259668) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145189) (lf 96766150443016) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 1080947480969371672) (lf 1171471) (lf 1171471)) (node (lf 131954281685164) (lf 8855247889082935050268) (lf 131954281685164) (lf 131954281685164)) (node (lf 14027382927) (lf 792718756098211854) (lf 14027382927) (lf 14027382927)) (node (lf 62129454063665) (lf 1062926486464200716) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615582834823) (lf 139651063988254) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 900825483422728222) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951430) (lf 1130537658029604902) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 8560036937906308562980) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 1144019869408149568) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 8855355985369596788782) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 16846258284) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 7231952435987167510576) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 7822284261949826400280) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 1130500272620437512) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 9002893888271801679880) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288440841) (lf 864776894858919964) (lf 3288440841) (lf 3288440841)) (node (lf 64325255864357) (lf 7896125283639350624284) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 792714901499109396) (lf 62128917192777) (lf 62128917192777)) (node (lf 8892402629997261095088) (lf 8560081961807954444302) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 101715094446217) (lf 1144021519279570988) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 1080976068271767582) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 1071953478740197424) (lf 1810635) (lf 1810635)) (node (lf 1148555359906676926) (lf 108862657576996) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127005875364007) (lf 1008922871206674499) (lf 127005875364007) (lf 127005875364007)) (node (lf 96718788228421268288241712) (lf 8855392017465150701620) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925315) (lf 5239505895649074839560) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 8707800048277673082928) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4899151881) (lf 3473791) (lf 4899151881) (lf 4899151881)) (node (lf 7010555477762724118670) (lf 9371909843336049639448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 1130537656016338952) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 6051171644292049518604) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 1144021518205829148) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 900814488306286622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 828752495148040219) (lf 14430150867) (lf 14430150867)) (node (lf 16443662517) (lf 738671711339446292) (lf 16443662517) (lf 16443662517))) (node (node (lf 121506572181645) (lf 918833285130903604) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 7822230229749414133804) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 1130512371275055172) (lf 794717) (lf 794717)) (node (lf 3482023) (lf 7674638259462424887334) (lf 3482023) (lf 3482023))) (node (node (lf 3825606693) (lf 1144046255204073539) (lf 3825606693) (lf 3825606693)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 6124985639985762959368) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 127555697705016) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 135253084520516) (lf 1204359)) (node (lf 1417261) (lf 900803493189894168) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 9371864833728054919240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 7231871349203642138632) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 900827138058944536) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703085) (lf 7379472334386467536924) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323533) (lf 1044920335097200652) (lf 130306155323533) (lf 130306155323533)) (node (lf 70926084202601) (lf 828739305840508940) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822122132367603810436) (lf 116559171977246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 954862082686615582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 1130511269750145062) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896681) (lf 9076590800270807924758) (lf 16577896681) (lf 16577896681))) (node (node (lf 6509797401) (lf 900827140743299136) (lf 6509797401) (lf 6509797401)) (node (lf 12953559221) (lf 9371954890327439704108) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 1130538759688732742) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 936839990548758566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 130857722298476) (lf 10000343173)) (node (lf 103915728511141) (lf 6715425574329711493144) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 9372026976508780085344) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 792708309798223880) (lf 7449976939) (lf 7449976939))) (node (node (lf 95667109314694) (lf 89620666892316) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170899) (lf 8855256896282189807644) (lf 12148170899) (lf 12148170899)) (node (lf 999913480043151502) (lf 882790748645785614) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 111225898279994892218925104) (lf 6125057700878335901710) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 963853893275631750) (lf 819749701120606252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362543157) (lf 1008911876090232862) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553853078) (lf 828759098861748272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711438234930348092) (lf 6789194542823244169252) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 88255274414894044026257412) (lf 954873083104755784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 9371954891426951331886) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 16846340214) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 9076626843361478115376) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 9371810764144247308312) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 1130511267736879112) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057823949) (lf 891787501600555016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5436219405) (lf 918820090991370268) (lf 5436219405) (lf 5436219405)) (node (lf 93091568025198314593337380) (lf 8265096193911231774748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432137) (lf 10403086356) (lf 14027432137) (lf 14027432137)) (node (lf 7986913395) (lf 828740405352136718) (lf 7986913395) (lf 7986913395))) (node (node (lf 828746454143238280) (lf 900827139535339566) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499739) (lf 1080980466318344222) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 96767426166832) (lf 1827019) (lf 1827019)) (node (lf 8658083905) (lf 129753378816036) (lf 8658083905) (lf 8658083905))) (node (node (lf 1035927981061849222) (lf 1008923970718318659) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 869299194305118384) (lf 9372026952319524274228) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 130853695766576) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109960357789828) (lf 702645109250031640) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 774704900767727644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 42336231399437) (lf 1130481581190922252) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 7231790286609372577804) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 95668450738206) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796951) (lf 1008900880973791262) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 1130512369127571492) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 792714906867990548) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990895282651873420) (lf 1008905279020490804) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 8264961094718503436332) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 13154607172) (lf 761933) (lf 761933)) (node (lf 3408145) (lf 9002803832771928522790) (lf 3408145) (lf 3408145))) (node (node (lf 7046897701) (lf 6420169582758764707864) (lf 7046897701) (lf 7046897701)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 9002677715489687502856) (lf 15369543845) (lf 15369543845)) (node (lf 3440973) (lf 12349079608) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 127556637229126) (lf 1335435)) (node (lf 59926672416805) (lf 1008889885857398808) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 8265096220299510841420) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 8707610875103090622472) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 954852741401444376) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 8264916049926136627228) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 1071941932861472780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 70926084202545) (lf 108861046964236) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7822230220957885309060) (lf 123156241842206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 1144013269854748702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 11141341222) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510779624) (lf 127553416003606) (lf 16510779624) (lf 16510779624))) (node (node (lf 532505) (lf 954868679756505152) (lf 532505) (lf 532505)) (node (lf 12685058205) (lf 8264961095818015064110) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 1044949473161969744) (lf 17114587351) (lf 17114587351)) (node (lf 3375405) (lf 135251071254566) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 16375611508) (lf 11074117765)) (node (lf 130304007577741) (lf 8264952076524132401176) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532530700077023240) (lf 1130481580922486792) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9224444023324234301610) (lf 8560117987306438590472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435940877) (lf 774704902311346204) (lf 5435940877) (lf 5435940877)) (node (lf 8929043885775664726162) (lf 7896071240443822080028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770662473870) (lf 10403037198) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192074417) (lf 8560027918612425900046) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 918828892922937388) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 954873077803057182) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 1130512369932877872) (lf 761883) (lf 761883)) (node (lf 70927023792239) (lf 9002803831672416895012) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1026919682631049378) (lf 963882476215304259) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 8855256909476329340980) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1130533264412213352) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 107763951239216) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 8855337958876459368472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249747592) (lf 10402988040) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1080994218402152652) (lf 127552476479496) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 663601) (lf 963856087936163868) (lf 663601) (lf 663601)) (node (lf 101716973740181) (lf 8855401011470265925660) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948553) (lf 1107970730417373204) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 108861181181966) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 1008913530592428078) (lf 253979) (lf 253979)) (node (lf 417819) (lf 1144031961552699422) (lf 417819) (lf 417819)) (node (lf 2056403) (lf 936849887965347896) (lf 2056403) (lf 2056403)) (node (lf 8657969217) (lf 8707908128071660404772) (lf 8657969217) (lf 8657969217))) (node (node (lf 2617548809) (lf 1144031961552699459) (lf 2617548809) (lf 2617548809)) (node (lf 106115490054320) (lf 8855301946572114755638) (lf 106115490054320) (lf 106115490054320)) (node (lf 7047258181) (lf 6051171642093026263048) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 8707908134668730171440) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006739467) (lf 774708756306296856) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 864776894657314844) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 747682759690207244) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 6789140486433576091660) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626131) (lf 107214463729694) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 819750793317302302) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879364) (lf 1062939682415673380) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783987) (lf 114359142055956) (lf 17114783987) (lf 17114783987))) (node (node (lf 86441664369572064459407374) (lf 864791194952532022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056347) (lf 8265042159511796252716) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 1062957274601717828) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 7674674288259443916838) (lf 3391773) (lf 3391773))) (node (node (lf 7046832137) (lf 7379400274593406222360) (lf 7046832137) (lf 7046832137)) (node (lf 125907840344261) (lf 9371864829330008408128) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 7674521149379438624776) (lf 7986815079) (lf 7986815079)) (node (lf 3375445) (lf 1062950675720011832) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 114362363281476) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 8855139800492854706200) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 8855401031261475225664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 90169080578056) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 819744752580083736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 1008892084880654364) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114947084) (lf 882790748511567884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 6789194529629104635916) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235077) (lf 107215269134366) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 963865983540641822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509764628) (lf 137999716188196) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114783927) (lf 90170020102166) (lf 17114783927) (lf 17114783927))) (node (node (lf 253977) (lf 1008906383028650038) (lf 253977) (lf 253977)) (node (lf 532541) (lf 8855355984270085161004) (lf 532541) (lf 532541)) (node (lf 1826911) (lf 13288128539) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 828753599491670054) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3195235) (lf 13959692368) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 7895981166252251250712) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 9372026965513663807564) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 7231916385199915925512) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828892453707914) (lf 1008889885857701912) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131953275027628) (lf 8264925057125391384604) (lf 131953275027628) (lf 131953275027628)) (node (lf 14027415751) (lf 738675560569667598) (lf 14027415751) (lf 14027415751)) (node (lf 70926084186161) (lf 129751768203276) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 47832447049751) (lf 131954482479134) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 1008906378532012062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1130533259983028262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16376463544) (lf 7231871364596804927524) (lf 16376463544) (lf 16376463544))) (node (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 8265042160611307880494) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 15570526312) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522861) (lf 1062940780115361830) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 8264961083723387158552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 747682759421771784) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194637) (lf 107761266884616) (lf 7584194637) (lf 7584194637))) (node (node (lf 663567) (lf 819744752848519196) (lf 663567) (lf 663567)) (node (lf 64324987412517) (lf 8265042150715703230492) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192781) (lf 1071941932995690510) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 6789194530728616263694) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84122774184073) (lf 1080958479508570156) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 954875276826345502) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955020955674) (lf 1130531061630828592) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1148555360443678942) (lf 828752499980042276) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3691372583) (lf 1144026468625399884) (lf 3691372583) (lf 3691372583)) (node (lf 4362543153) (lf 8855337974269622157364) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 1130534364192292972) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 891809491833110576) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 131403519221927) (lf 8855392002071987912728) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 1130533257969762312) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9127854088) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1080949679992627228) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 810742494416699422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353737) (lf 747687708499165220) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852433461) (lf 1071934785230585870) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946329101) (lf 864790095440904244) (lf 1946329101) (lf 1946329101)) (node (lf 1548443) (lf 7379481350381815316524) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1071957876786708536) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 6789194543922755797030) (lf 3318163) (lf 3318163))) (node (node (lf 3825524745) (lf 1144037459110920259) (lf 3825524745) (lf 3825524745)) (node (lf 1614019) (lf 8265096208204882935862) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 8559928836122088685576) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 1107982273947287600) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 129755526299716) (lf 1335429)) (node (lf 11745452171) (lf 810731499300306968) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 9372026958916594040896) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577798375) (lf 738665114269679624) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167620109) (lf 864774695835664408) (lf 5167620109) (lf 5167620109)) (node (lf 401453) (lf 6641602571436743295004) (lf 401453) (lf 401453)) (node (lf 130306155323589) (lf 936833944040112140) (lf 130306155323589) (lf 130306155323589)) (node (lf 70926084202605) (lf 7674674273965792755724) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117110136348821) (lf 112161125400606) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730988573316399126) (lf 864790088797028382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364932) (lf 828753601303609382) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323415) (lf 6789194535126662774806) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 794655) (lf 1144014369366499382) (lf 794655) (lf 794655)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1130533262130511942) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 108862791794726) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 129757942218856) (lf 4630683653)) (node (lf 97318390292621) (lf 7379481339386699038744) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 9372026969911710318676) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 8560081958509419560968) (lf 15638241481) (lf 15638241481))) (node (node (lf 3154370575) (lf 1144003925751349272) (lf 3154370575) (lf 3154370575)) (node (lf 1466419) (lf 7379517370382741323804) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 1130500273023090702) (lf 16040730767) (lf 16040730767)) (node (lf 111225898279995991999184944) (lf 6789068429939049660430) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 118207768879239) (lf 783720904101576748) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 918839882200645662) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 1130538757541249062) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658002029) (lf 8707610890496253411364) (lf 8658002029) (lf 8658002029))) (node (node (lf 1466531) (lf 1144019866924638272) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 8265096203806836424750) (lf 8523341879) (lf 8523341879)) (node (lf 15101313232) (lf 16846274670) (lf 15101313232) (lf 15101313232)) (node (lf 3506479) (lf 7674674293757002055728) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3309943) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 7896071238244798824472) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455598217) (lf 828747552714588168) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 7674737322161552801800) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435924489) (lf 878307490923020316) (lf 5435924489) (lf 5435924489)) (node (lf 64325255864341) (lf 8265060165114212745244) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 828747553519894548) (lf 6510223433) (lf 6510223433)) (node (lf 1085498367919390896) (lf 8707655914397899292686) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 828746454143238280) (lf 810743601377476654) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 1144026463994478622) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 1130534360165761072) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 8560181053094384680996) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819750800901554310) (lf 1008922877850550356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115691389105) (lf 8265105214304626065460) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925283) (lf 6051162634893771505672) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 936845488106897456) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959783715651750) (lf 8855446045267516456984) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 1130538755527983112) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 6493893502061884063756) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004497941) (lf 94568939094046) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 918828887084204062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 828752501791981604) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 9002758786880050085908) (lf 16443547861) (lf 16443547861))) (node (node (lf 846763051944411276) (lf 954862087988478004) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 8264952087519248678956) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 936856485035114564) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 96768163708966) (lf 3514795) (lf 3514795))) (node (node (lf 3288637449) (lf 1144046259834699888) (lf 3288637449) (lf 3288637449)) (node (lf 1613893) (lf 9371954895824997842998) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 6493920521460625080328) (lf 15906676901) (lf 15906676901)) (node (lf 3539273) (lf 129754720993336) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 13154385988) (lf 1335431)) (node (lf 24741897609229) (lf 918817891967811608) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504384708614) (lf 8855446071655795523656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 7674593206973476683784) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 918823944382414872) (lf 112710479093899) (lf 112710479093899)) (node (lf 532529) (lf 7527046286976412385308) (lf 532529) (lf 532529)) (node (lf 130306960629957) (lf 1130531059214909452) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913489) (lf 7674728317161321299980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309074) (lf 116553870237726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669479) (lf 963869282075574302) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 792716006379618326) (lf 16577896633) (lf 16577896633))) (node (node (lf 532509) (lf 918839888039215168) (lf 532509) (lf 532509)) (node (lf 12953559213) (lf 9372026947921477763116) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 138001997889606) (lf 1843423) (lf 1843423)) (node (lf 3408169) (lf 127554489745446) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074084997) (lf 3260781) (lf 134156257230956) (lf 11074084997)) (node (lf 97318390243469) (lf 7084360455804573614104) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 698134917183275016) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 7231952413996934955016) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739465) (lf 85766403506204) (lf 1006739465) (lf 1006739465)) (node (lf 16308936883) (lf 7379562406379015110684) (lf 16308936883) (lf 16308936883)) (node (lf 1071971074081079438) (lf 1130511268139532302) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192107241) (lf 6493992582353198022670) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386017198226) (lf 864785697394393132) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825639449) (lf 1080969471201902622) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 1130504673351368752) (lf 778333) (lf 778333)) (node (lf 1711438234393477180) (lf 96768029491236) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 99517413499013) (lf 963880277192015939) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1269888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473717) (lf 828759097049808944) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 7527172385566955733016) (lf 61026049810471) (lf 61026049810471)) (node (lf 936859236700815496) (lf 891797947497889800) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057823917) (lf 114358336749576) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 401417) (lf 954852741669879836) (lf 401417) (lf 401417)) (node (lf 93091568025198314593337364) (lf 8855392004271011168284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 16845537300) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 7674728318260832927758) (lf 16577896691) (lf 16577896691))) (node (node (lf 101165338640520) (lf 918829992434565166) (lf 101165338640520) (lf 101165338640520)) (node (lf 516147) (lf 1144030862041055262) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 138000521494576) (lf 2056415) (lf 2056415)) (node (lf 70927023743073) (lf 134151425392676) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8486322024707295297670) (lf 1080981569252753494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115624304824) (lf 7527136373262611120182) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 7674476113383164837896) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 134152230699056) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900803497552822404) (lf 89620398456856) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 783712100156686364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710733) (lf 698139315498287116) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192058031) (lf 81373255860236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657363) (lf 107214061027358) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 1080958476085461022) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 11007123492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 1008913530995081268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 8265006130714777223212) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 16845930564) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 9076590809066900946982) (lf 3457297) (lf 3457297))) (node (node (lf 7046733833) (lf 6641530511643681980440) (lf 7046733833) (lf 7046733833)) (node (lf 97926681115941660810297348) (lf 7896125303430559924288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 666607520231620616) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457357) (lf 8707908139066776682552) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 129755660517446) (lf 1597579)) (node (lf 59926672416781) (lf 1080947480969068568) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036103) (lf 8855392030659290234956) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 8781397851398063046664) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 954846689523949592) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 8855211860285916020764) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707800064226900869260) (lf 1130534357749841932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084186217) (lf 8560226075896518934540) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1237015) (lf 123151745310750) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 864791188308672542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 16845684774) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135256306679992) (lf 134150485868566) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 794649) (lf 954870336271843392) (lf 794649) (lf 794649)) (node (lf 12684992669) (lf 7896071250339426730030) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 1130531063778312272) (lf 2089183) (lf 2089183)) (node (lf 3391789) (lf 11141120038) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 1071986462277091436) (lf 13221601413)) (node (lf 130303739076749) (lf 8855247886883911794712) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077006856) (lf 1130484879457419272) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1941613) (lf 8707691939896383438856) (lf 1941613) (lf 1941613))) (node (node (lf 122889) (lf 878296495806578716) (lf 122889) (lf 122889)) (node (lf 1482805) (lf 8265006121918684200988) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 16845488142) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 6494001589552452780046) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 918841537910636588) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 963880277192015902) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 936845489918836784) (lf 778315) (lf 778315)) (node (lf 14093889002893308969022) (lf 792723702961012772) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1026915284114751620) (lf 1008918473160097859) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325175) (lf 7896071253637961613364) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1071984265065775208) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 8560172052492199690288) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 91277957880799342247591950) (lf 9371846792941266337816) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249731208) (lf 16845438984) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1080994218402152620) (lf 129751499767816) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10035389090457404407816) (lf 1008895937198424092) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 103916265447589) (lf 9371909845535072895004) (lf 103916265447589) (lf 103916265447589)) (node (lf 16175079633) (lf 747680004065943574) (lf 16175079633) (lf 16175079633)) (node (lf 16309182643) (lf 127552879132686) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286299) (lf 1080959579020197934) (lf 1286299) (lf 1286299)) (node (lf 11584834534455200006170) (lf 1080987063388209182) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 12349300792) (lf 1728667) (lf 1728667)) (node (lf 8657838145) (lf 1044925282094219300) (lf 8657838145) (lf 8657838145))) (node (node (lf 7046750245) (lf 1080987066810892384) (lf 7046750245) (lf 7046750245)) (node (lf 565315) (lf 7896107283534492270646) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 6124958618387998687240) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 1044931879163985968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597722763) (lf 783715955561054232) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 900805692213149724) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 1130494775330652172) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 6494001588452941152268) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108525670547) (lf 100066497314846) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258023) (lf 864786790262095902) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544200348022960848916) (lf 1130533259848810532) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 127553281785876) (lf 16577880279) (lf 16577880279))) (node (node (lf 2080612377) (lf 864791188510081078) (lf 2080612377) (lf 2080612377)) (node (lf 9224227824150015983770) (lf 8855337969871575646252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1130533261996294212) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 101166210285606) (lf 3473693) (lf 3473693))) (node (node (lf 7046897673) (lf 7526974227183351070744) (lf 7046897673) (lf 7046897673)) (node (lf 125908377247941) (lf 8265096213702441074752) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 82472499068936) (lf 7047274567) (lf 7047274567)) (node (lf 3391829) (lf 1071957874974769208) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 8560226106682844512324) (lf 1106053)) (node (lf 11745468587) (lf 9371648634557661675544) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 9371909865326282195008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 8560027915313891016712) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 819738699561877528) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 1080949679992324124) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939107644646129676) (lf 1130511268005314572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9372026984762366017710) (lf 7674638245168773726220) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136316053) (lf 109962102112286) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 1008901980485435422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 792724797103849499) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 6494001593950499291158) (lf 16577781975) (lf 16577781975))) (node (node (lf 4362330137) (lf 1008906378532118582) (lf 4362330137) (lf 4362330137)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 13288824902) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 107763280150566) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 8707908152260916215888) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 8264916047727113371672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 8855401042256591503444) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 7305703361494888349704) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046286980775231620) (lf 1008913529116033048) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 7896017197248293535772) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14027415695) (lf 747682759824424974) (lf 14027415695) (lf 14027415695)) (node (lf 62129722499121) (lf 9396289548) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100615582834835) (lf 139648916504606) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 1080963973643681822) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1071947981182058534) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 7305658340891777351716) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 1080969474624847936) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 8855337970971087274030) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 16846225512) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359023) (lf 1071947979370119206) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 8855256894083166552088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 1130494775062216712) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194605) (lf 8560172030501967134728) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219407) (lf 864776894657355804) (lf 5436219407) (lf 5436219407)) (node (lf 64324987412501) (lf 8855337961075482624028) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223437) (lf 1130534357884059662) (lf 6510223437) (lf 6510223437)) (node (lf 1085498367919587536) (lf 7674638246268285353998) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101715094462613) (lf 1080971124496269356) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 963882476215304222) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 1062946279485440048) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678910) (lf 107763145932836) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88859811120685952352403462) (lf 963886874261880899) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575993) (lf 8265060178308352278580) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 1130537662727225452) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 114361021104176) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204809) (lf 3408255) (lf 204809) (lf 204809)) (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925323) (lf 1071941932593037320) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 8707908112678497615880) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 1144003926019784732) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 819749693805658142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080987069898653896) (lf 1130494776941264932) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13724904574675183108148) (lf 82473304375316) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 85837127663780156267462668) (lf 864790088998453300) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056381) (lf 7527055302971760164908) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1130534360702631992) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 7231916401692590342182) (lf 3350935) (lf 3350935))) (node (node (lf 7046897703) (lf 1144037463741677664) (lf 7046897703) (lf 7046897703)) (node (lf 1630403) (lf 8855392018564662329398) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 8707502788712033533960) (lf 15638241445) (lf 15638241445)) (node (lf 3375433) (lf 107764488110136) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 130855037943876) (lf 1597573)) (node (lf 15772016811) (lf 819738698689265688) (lf 15772016811) (lf 15772016811)) (node (lf 47833655336967) (lf 8265060189303468556360) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257863) (lf 6494001586253917896712) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167751181) (lf 878307490654584856) (lf 5167751181) (lf 5167751181)) (node (lf 7583703085) (lf 6715389547731715719196) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 10403020812) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946257) (lf 8707691942095406694412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283269) (lf 112155286855710) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669491) (lf 900818886352863262) (lf 135802102669491) (lf 135802102669491)) (node (lf 990909030104334484) (lf 1130504672680280102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 96767089967126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6510092319) (lf 900825489529700416) (lf 6510092319) (lf 6510092319)) (node (lf 499757) (lf 8855401020266358947884) (lf 499757) (lf 499757)) (node (lf 6376054815) (lf 1130534361642156102) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 8560181054193896308774) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 130857453863016) (lf 4630814725)) (node (lf 130304007577771) (lf 7895990173451506008088) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 8855446079352376918102) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145161) (lf 8707655911099364409352) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745222795) (lf 1143997876692082712) (lf 11745222795) (lf 11745222795)) (node (lf 3691421747) (lf 7896026204447548293148) (lf 3691421747) (lf 3691421747)) (node (lf 16040648847) (lf 828747553117241358) (lf 16040648847) (lf 16040648847)) (node (lf 111225898279995991998988336) (lf 6124994650483552600078) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118209782161559) (lf 878297596391964716) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 954868679756480542) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553951382) (lf 91268055351323) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711438234930479196) (lf 9002758795676143108132) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 1351717) (lf 1144021520621748288) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8265105211006091182126) (lf 4228243487) (lf 4228243487)) (node (lf 15101296848) (lf 16375513115) (lf 15101296848) (lf 15101296848)) (node (lf 3375413) (lf 101166881374256) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 8265006119719660945432) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 1130504670667014152) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873101) (lf 108860778528776) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 401421) (lf 900805692213452828) (lf 401421) (lf 401421)) (node (lf 64324987297813) (lf 8855355975473992138780) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 1130512368053829652) (lf 7583965257) (lf 7583965257)) (node (lf 1085498367650955440) (lf 101164599672846) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84122707067016) (lf 819750800632234030) (lf 84122707067016) (lf 84122707067016)) (node (lf 516157) (lf 963886874261880862) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1130538758212337712) (lf 1810587) (lf 1810587)) (node (lf 8658083953) (lf 114360215797796) (lf 8658083953) (lf 8658083953))) (node (node (lf 1035927981531652258) (lf 1080980466318344259) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115557171377) (lf 8855446060660679245876) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990851) (lf 6493884492663606050824) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 127555160834096) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781442908838841073806) (lf 9371954879332323426328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162635) (lf 137997837139976) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507192090799) (lf 7674485122781442850828) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190542357) (lf 94562496643102) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 954857684640038942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 882795697320525860) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 96766955749396) (lf 16443547829) (lf 16443547829))) (node (node (lf 990878240020267148) (lf 963869282075697204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056383) (lf 7084369473998944649260) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 1130517868833275972) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 8560081975002093977638) (lf 3547567) (lf 3547567))) (node (node (lf 7046832165) (lf 702645106767003672) (lf 7046832165) (lf 7046832165)) (node (lf 46734412161093) (lf 9372026953419035902006) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 81372987424776) (lf 16443547845) (lf 16443547845)) (node (lf 3375437) (lf 130854232637496) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 114362497499206) (lf 1597575)) (node (lf 59926403964965) (lf 954846689523646488) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430052551) (lf 9371954905720602493000) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 918817891968114712) (lf 95118293049477) (lf 95118293049477)) (node (lf 925745) (lf 7822194192156302082076) (lf 925745) (lf 925745)) (node (lf 130305886822541) (lf 1062934733606715404) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 107761535320076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 116561319460894) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 1008905279020367902) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653250196) (lf 936839992360697894) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577798329) (lf 107762206408726) (lf 16577798329) (lf 16577798329))) (node (node (lf 794653) (lf 918839882200670272) (lf 794653) (lf 794653)) (node (lf 12953559197) (lf 8264952088618760306734) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 13959299099) (lf 17114603743) (lf 17114603743)) (node (lf 3424553) (lf 129753513033766) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 15838740588) (lf 13221568645)) (node (lf 130304007577765) (lf 7379508360984463310872) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532530700077023300) (lf 1130480481410842632) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726091) (lf 7674674271766769500168) (lf 15906726091) (lf 15906726091))) (node (node (lf 122893) (lf 107212852936732) (lf 122893) (lf 122893)) (node (lf 12282388627) (lf 7527136358968959959068) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 1130512367651176462) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192107185) (lf 6789140487533087719438) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386017198214) (lf 864785690951942188) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362543129) (lf 1144019866924613662) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 882802294390292528) (lf 761939) (lf 761939)) (node (lf 1711431637323710524) (lf 8560081973902582349860) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 125906229502117) (lf 1144024269602144328) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 7822239241346715402292) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 2056320) (lf 1892581) (lf 1892581)) (node (lf 3522869) (lf 7305793455477668479024) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 7896107267041817853976) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 1130512367248523272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057627309) (lf 8560226073697495678984) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 663561) (lf 954848888547205148) (lf 663561) (lf 663561)) (node (lf 93091568025196665124454420) (lf 9371900838335818137628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948557) (lf 1130533258775068692) (lf 16174948557) (lf 16174948557)) (node (lf 16443662515) (lf 107761669537806) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165338624136) (lf 954858789453594670) (lf 101165338624136) (lf 101165338624136)) (node (lf 516139) (lf 1008923970718318622) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 1130511270958104632) (lf 1826971) (lf 1826971)) (node (lf 70927023743041) (lf 135250937036836) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 3288653861) (lf 1080981565829988419) (lf 3288653861) (lf 3288653861)) (node (lf 106115624304816) (lf 7822284278442500816950) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437)) (node (lf 3522881) (lf 135251742343216) (lf 3522881) (lf 3522881)))) (node (node (node (lf 109961364447366) (lf 83567380250648) (lf 109961364447366) (lf 109961364447366)) (node (lf 1450033) (lf 810733698323562524) (lf 1450033) (lf 1450033)) (node (lf 59928820162629) (lf 1130484879725854732) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114734831) (lf 82472767504396) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516071190675) (lf 98966985670686) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 1144008871808172062) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1044925283906158628) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 8560172037099036901396) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080563215) (lf 1080962874132160564) (lf 2080563215) (lf 2080563215)) (node (lf 1400987) (lf 8855301941074556616748) (lf 1400987) (lf 1400987)) (node (lf 761885) (lf 1044942876092203076) (lf 761885) (lf 761885)) (node (lf 3490065) (lf 792724802472640550) (lf 3490065) (lf 3490065))) (node (node (lf 3825606665) (lf 6715317487938654404632) (lf 3825606665) (lf 3825606665)) (node (lf 97926681115943859833552900) (lf 8265060184905422045248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 6051207670890045292552) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 1044936277210497080) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 13288603718) (lf 1335443)) (node (lf 59926403915789) (lf 1143997876691779608) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 8855401037858544992332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 9002758780282980319240) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 954870333587488792) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607919) (lf 9371720694350722990108) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132620) (lf 1098963530625744908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722695761) (lf 8707800028486463782924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 30238650343447) (lf 123158389325854) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 900819985864507422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 1044926383417786406) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16510779576) (lf 10067378198) (lf 16510779576) (lf 16510779576))) (node (node (lf 6510092313) (lf 963875879145463872) (lf 6510092313) (lf 6510092313)) (node (lf 1564735) (lf 8265006131814288850990) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1062963871671484496) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 8707908129171172032550) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 7084369463003828371480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 738675560167014408) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194667) (lf 828737106817253384) (lf 7584194667) (lf 7584194667))) (node (node (lf 3288457225) (lf 783715955829489692) (lf 3288457225) (lf 3288457225)) (node (lf 31339638579237) (lf 8855301932278463594524) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 1044920335231418382) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856721) (lf 6789149494732342476814) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13745439023113) (lf 1008900885470511148) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 1008916274136809502) (lf 106115288719513) (lf 106115288719513)) (node (lf 778267) (lf 11812429872) (lf 778267) (lf 778267)) (node (lf 14093889002893308837950) (lf 7305739405685070168100) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1026919682161262724) (lf 1080976071694614604) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 1130537662458789992) (lf 1876131) (lf 1876131)) (node (lf 3473719) (lf 882802292578353200) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 7896125281440327368728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 1044920334828765192) (lf 1663051) (lf 1663051)) (node (lf 1080994218401956012) (lf 130851011411976) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1543675923) (lf 1008892084880957468) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 8855446047466539712540) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 16845553686) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 129751902421006) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 1144009973803499566) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 1144037459110920222) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 16845832248) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 9003074047650059616292) (lf 3187075) (lf 3187075))) (node (node (lf 3825606695) (lf 1080987063388209219) (lf 3825606695) (lf 3825606695)) (node (lf 581699) (lf 8265042165009354391606) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 6789041405042750504968) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 9003074054247129382960) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476770955) (lf 810737553325326360) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 918820090991067164) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947140) (lf 792718755963994124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 6789149493632830849036) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 100060054863902) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258007) (lf 900815587817930782) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262509879316) (lf 1071946881670430756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 134150351650836) (lf 16577880247) (lf 16577880247))) (node (node (lf 253981) (lf 900827140072210486) (lf 253981) (lf 253981)) (node (lf 1548349) (lf 9371846803936382615596) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1071964473856475204) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 8560118003799113007142) (lf 3490077) (lf 3490077))) (node (node (lf 10920724719606016802824) (lf 7822122132363240767512) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 117111747289221) (lf 8855392024062220468288) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 6125057697579801018376) (lf 7047274535) (lf 7047274535)) (node (lf 3424597) (lf 7674737355146901635140) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1138821) (lf 3473751) (lf 8707800059272789360708) (lf 1138821)) (node (lf 11611234443) (lf 774702701744472088) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 8855446067257749012544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 8707601867903835865096) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489035) (lf 878301993096364056) (lf 5167489035) (lf 5167489035)) (node (lf 7583703087) (lf 1144000075715035164) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 891797947766325260) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 8560081960708442816524) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 109955995164702) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 1080959575597105182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206597) (lf 792724804284579878) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 91269531746326) (lf 16577781943) (lf 16577781943))) (node (node (lf 6509813785) (lf 1008913531129298998) (lf 6509813785) (lf 6509813785)) (node (lf 4094074909) (lf 8265096202707324796972) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 16845946950) (lf 8523620447) (lf 8523620447)) (node (lf 3473695) (lf 9002893904764476096550) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1044949471350030416) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 8855211858086892765208) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874311) (lf 8855446078252865290324) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 7674638242969750470664) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828892453707908) (lf 1080953530968047640) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131954281685166) (lf 8264952078723155656732) (lf 131954281685166) (lf 131954281685166)) (node (lf 16040730823) (lf 1130494775464869902) (lf 16040730823) (lf 16040730823)) (node (lf 70926084153393) (lf 8781713105571002810380) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118207768879251) (lf 139646432993310) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 1144014369366392862) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1130534359494672422) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 91270471270436) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 1080969471201927232) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 8265060175009817395246) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 15838961772) (lf 15101313244) (lf 15101313244)) (node (lf 3408175) (lf 1098969577134391334) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764917767) (lf 3309941) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 7527136356769936703512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 792718755695558664) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 8707745983091911983112) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 106505) (lf 864780749122306076) (lf 106505) (lf 106505)) (node (lf 31339638464533) (lf 9371846795140289593372) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965261) (lf 1130494775867523092) (lf 7583965261) (lf 7583965261)) (node (lf 1085498367919587504) (lf 96766553096206) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 101715094462601) (lf 1144008874291871788) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 1008918473160097822) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 1130533260654116912) (lf 1810643) (lf 1810643)) (node (lf 1148555360443547838) (lf 9002893903664964468772) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100617059360903) (lf 1008922875703066708) (lf 100617059360903) (lf 100617059360903)) (node (lf 8657575985) (lf 8855355988668131672116) (lf 8657575985) (lf 8657575985)) (node (lf 1990891) (lf 138004548026476) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 8560226095687728234544) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598025) (lf 3441023) (lf 598025) (lf 598025)) (node (lf 131403384938639) (lf 8855401009271242670104) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 1130534357481406472) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 1044909888931430408) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 1144000075715338268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 864785690750451742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 792723704772952100) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 9002749779680795328532) (lf 16443662549) (lf 16443662549))) (node (node (lf 103914386137229) (lf 878307492533633076) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1130538758749208632) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 7305703377987562766374) (lf 3449251) (lf 3449251))) (node (node (lf 7046750217) (lf 1144046257687216240) (lf 7046750217) (lf 7046750217)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 6051198663690790535176) (lf 16443613413) (lf 16443613413)) (node (lf 3408201) (lf 108863999754296) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 134153572876356) (lf 1138823)) (node (lf 8633859947400709554314) (lf 864774695634059288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 8855355999663247949896) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 6789149491433807593480) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 900809545872900120) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 7084324429206577840156) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301325) (lf 16845471756) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856946225) (lf 9002839847275296391180) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6641530511650192507012) (lf 112163272884254) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505339063) (lf 918833285130780702) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364884) (lf 882796796832153638) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 8707655918795945803798) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237593) (lf 900825483422752832) (lf 237593) (lf 237593)) (node (lf 499741) (lf 8855446056262632734764) (lf 499741) (lf 499741)) (node (lf 8523603999) (lf 1130537660177088582) (lf 8523603999) (lf 8523603999)) (node (lf 3326245) (lf 8560226090190170095654) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3195245) (lf 15570305128) (lf 9463472261)) (node (lf 95119232770189) (lf 8264925054926368129048) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 9372026971011221946454) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 9002803816279254106120) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222791) (lf 1144021517937393688) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 8264961085922410414108) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159878) (lf 1130504671069667342) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 111225898279995991730552880) (lf 6493929531958414721038) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 819738705199775878) (lf 810742501865848876) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655833) (lf 963875879145439262) (lf 3825655833) (lf 3825655833)) (node (lf 1108003719927611542) (lf 137999850405926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711438234930479164) (lf 747687706687225892) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 3557138469) (lf 918844288233209928) (lf 3557138469) (lf 3557138469)) (node (lf 8523341871) (lf 8855446057362144362542) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 16846323828) (lf 876647) (lf 876647)) (node (lf 3391797) (lf 8560118009296671146032) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 8855301930079440338968) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 882790748243132424) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 8560181037701221892104) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 663565) (lf 900827138327379996) (lf 663565) (lf 663565)) (node (lf 93089501971846011145191444) (lf 9371864809538799108124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7584096337) (lf 936833944576983060) (lf 7584096337) (lf 7584096337)) (node (lf 1085497268139327664) (lf 8560117990604973473806) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 101165338640532) (lf 864786796906020910) (lf 101165338640532) (lf 101165338640532)) (node (lf 499755) (lf 1008922871206674462) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 96765613572123) (lf 1827027) (lf 1827027)) (node (lf 8658083937) (lf 127554355527716) (lf 8658083937) (lf 8658083937))) (node (node (lf 1035923583015338118) (lf 1144030862041055299) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 869299194305118384) (lf 9371954894725486215220) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 129754184122416) (lf 3375425) (lf 3375425)))) (node (node (node (lf 83572078723204) (lf 734172511369134104) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781505959783715651726) (lf 9372026936926361485336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710789) (lf 698136016963354636) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735783) (lf 8707502790911056789516) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 107213926793246) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 963864884028997662) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 891802896575283236) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 8707655917696434176020) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282651873428) (lf 1008905283517022260) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 7379517379178834346028) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 13153894427) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 8707655927592038826022) (lf 3375377) (lf 3375377))) (node (node (lf 3825508361) (lf 6346382606463792283672) (lf 3825508361) (lf 3825508361)) (node (lf 97926681115943860034904130) (lf 7896107289032050409536) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 8707529810309797806088) (lf 16443547813) (lf 16443547813)) (node (lf 3391821) (lf 134152767569976) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 8560226107782356140102) (lf 1204363)) (node (lf 26941055082509) (lf 963853888912605208) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503794375) (lf 9372026963314640552008) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 8560036922513145774088) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093893) (lf 918841536568459288) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583834161) (lf 7895981168451274506268) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132676) (lf 1130533258238197772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202577) (lf 8560172032700990390284) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7822230220957683957892) (lf 117653516083230) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 1080962874132037662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1130517866820010022) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 114359276273686) (lf 16443580601) (lf 16443580601))) (node (node (lf 6510092317) (lf 954868685058244672) (lf 6510092317) (lf 6510092317)) (node (lf 12685058221) (lf 7084369475098456277038) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 16846028880) (lf 1827031) (lf 1827031)) (node (lf 3522857) (lf 134151559610406) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 15972958318) (lf 10000375941)) (node (lf 103915728511117) (lf 7896017195049270280216) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101424440460528091144) (lf 698136016694919176) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943787) (lf 101164197019656) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288457229) (lf 774708756574732316) (lf 3288457229) (lf 3288457229)) (node (lf 16308953267) (lf 7822284264148849655836) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065127054) (lf 936833944174329870) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192074449) (lf 90169483231246) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870385950048390) (lf 900827139401121836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 918844280247222302) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1130511270421233712) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 8707655926492527198244) (lf 2089087) (lf 2089087))) (node (node (lf 810742502000967812) (lf 954875276826345539) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114341567) (lf 8264961099116549947444) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 1062977065811017832) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 7674728336952530599984) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 8265042148516679974936) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044945627757707400) (lf 936833943771676680) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497500845) (lf 8707800026287440527368) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5436219401) (lf 954870333855924252) (lf 5436219401) (lf 5436219401)) (node (lf 101716973740197) (lf 8265105201110486532124) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 1071941933398343700) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 8707745986390446866446) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 1008901984982138926) (lf 237595) (lf 237595)) (node (lf 417835) (lf 1080981565829988382) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130512370469748792) (lf 1728715) (lf 1728715)) (node (lf 8657969249) (lf 11006902308) (lf 8657969249) (lf 8657969249))) (node (node (lf 3825524773) (lf 1080981571400237142) (lf 3825524773) (lf 3825524773)) (node (lf 106115624272048) (lf 8265006136212335362102) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852597349) (lf 8707493781512778776584) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 11812208688) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109961364447364) (lf 107212584501272) (lf 109961364447364) (lf 109961364447364)) (node (lf 3288719405) (lf 819740897712521244) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 738675560435449868) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 6493992581253686394892) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108257235091) (lf 98960543219742) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 810743593928343582) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 1130531060825522212) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 108861583835156) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6375596047) (lf 1144013272338382900) (lf 6375596047) (lf 6375596047)) (node (lf 2056363) (lf 7896107278036934131756) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130531062973005892) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 7231952430489609371686) (lf 3375389) (lf 3375389))) (node (node (lf 7046897713) (lf 7084252369413516525592) (lf 7046897713) (lf 7046897713)) (node (lf 117111747322053) (lf 8855355995265201438784) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 6124994647185017716744) (lf 7449944167) (lf 7449944167)) (node (lf 3539277) (lf 9003074058645175894072) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 127557308317776) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 7084324427007554584600) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 8855446073854818779212) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 747672313524437000) (lf 7584161865) (lf 7584161865))) (node (node (lf 918820095354028164) (lf 963853888912908312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132504104607917) (lf 7379481341585722294300) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854107422429315212) (lf 1107970729880502284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695729) (lf 8781587004781436207116) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47830836387863) (lf 131952334995486) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 918834384642424862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 1130531060959739942) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135256306679992) (lf 6494001601647080685604) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 794689) (lf 1008911880586788928) (lf 794689) (lf 794689)) (node (lf 4362592311) (lf 8855301942174068244526) (lf 4362592311) (lf 4362592311)) (node (lf 8657838161) (lf 1098992668690514000) (lf 8657838161) (lf 8657838161)) (node (lf 3457325) (lf 1044926381605847078) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 7379517368183718068248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 1130493675550572552) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 7305793433487435923464) (lf 7315742797) (lf 7315742797))) (node (node (lf 5435940873) (lf 810737553593761820) (lf 5435940873) (lf 5435940873)) (node (lf 31339638579221) (lf 9371810766343270563868) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418185) (lf 1130531059349127182) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856689) (lf 8560036925811680657422) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910025) (lf 1008900880973979692) (lf 1677910025) (lf 1677910025)) (node (lf 12953526455) (lf 1080973869248479262) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 16845766704) (lf 680011) (lf 680011)) (node (lf 14093889002892771967038) (lf 8560118002699601379364) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 8412526040113556504708) (lf 1080976073842098252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019871287656622) (lf 8855301945472603127860) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925351) (lf 138004279591016) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 108863462883376) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 8265060162915189489688) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679563) (lf 1130531058946473992) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 134149546344456) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 9371954881531346681884) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 1130531059885998102) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007157) (lf 9530507278) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 1144021519413788718) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 1144046255204073502) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1130531062167699512) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 1062939680603734052) (lf 3195139) (lf 3195139))) (node (node (lf 3288653833) (lf 1080987068958376032) (lf 3288653833) (lf 3288653833)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 7674485120582419595272) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 1062946277673500720) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624254603) (lf 810731500307120152) (lf 13624254603) (lf 13624254603)) (node (lf 4362477615) (lf 954848888546902044) (lf 4362477615) (lf 4362477615)) (node (lf 100344237589254090412032012) (lf 1130500272888872972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 7674593209172499939340) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339658901) (lf 105564055535646) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 918829986595848222) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308434414017740820) (lf 1130534359360454692) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 9933160468) (lf 17114783975) (lf 17114783975))) (node (node (lf 4362330141) (lf 918834384642531382) (lf 4362330141) (lf 4362330141)) (node (lf 4362575925) (lf 7896125292435443646508) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1130534361507938372) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 8707691956389057855526) (lf 3522845) (lf 3522845))) (node (node (lf 10920940896786848202760) (lf 7895909108658213191704) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 8412670172896167502018) (lf 9371900858127027437632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 6493992579054663139336) (lf 7986864231) (lf 7986864231)) (node (lf 3539285) (lf 108864805060676) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p27668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x458e0188072a2c300c403848458e1214ba202c3e308091f762bf816c8fb3155c2a8852880931f644288049108912561f1803b09291bde3f187dd0ded457e1248666a2bb2f5c3ac8be8a2b7117c25a430f8c62192a186c30d061e08aa8acc261215d455e2e185c5004145561f285df007610fc24ac4950805454e3008666a2a31804207484b825a054a411c6f90ba116ce42888230b651f7640a884a83a3069c0e847638ec61f72422c7e11089453e18981d0a29b0f6c01283f2a29708341bd514982ce045a8a3c60f216108ae11b822b06f5451640487e0a1b71f8c3108815105514c61f2844121b514be297854f0a6141761f1905c8823180c28c84108643185c028841c863f0c7c1b38320a28700bc88a51418012001409742ed8e021c0c09942e985da0d7c174513f8b2e1054294513d8aee44ee2c885a4900b01744025139820215fc287513789b6029a89ac59b0cea1d0a849c3bd212504d6017806f001e0282099c135002204ca283c7030a0d44ce0d28039036d44c61998329066228f2897c45f096144b627185aa8cc315dc2d2465d8cc216dc32e512b8ae2023429b8649044a44a642d879f90861e7a3d1c7d70f45449e101825ca24b17c40df512380f6027288fd11f149e062450d5121a24222240c48872a243060c0cc88fea23f060c0cc8b32a23b446c0c1819b1609446e517905b83162822762c55309613a1682d825c9cdb037c08a4e6b9cd63a1473680cd1d89446603d80b0a22f165c2b0511580f60282889d07d06f61b6415c5111944a060c578510f81f643fa535d10f14d6062c50d510f8306066c5ad50bfa17e063c501817d1435442e2a2910aa21b164c2d2910b8a9212ba881c3e30aee15e420345ad8ec2440a2d5c5ad0a8a16aa3e6c86d06b61f5c3e65109860a441e43387bb909a1eea882c3e30bda101c2bf8509207d440e8808a0102fa2862880c183031e2a0a87fc57f207d43f687e90ff033e062c50750ffa1fa28640c48a4ca1fb060c0cd8199166105c60ad817093ef0ed434243d987b2067c0cd819513ed43ee87d81990312064c4f650fba1f627dc0be8a0ea1f7060c0c78a789d0b030405a8e84a1f301ec04f50f782be056c04f50f589d61b72735c0c3019e036473550f38352081c01050f1876a0f3a877c0130ba12116303840f87ba103a41dc83b108943b6157837aa1d7069c30a85d0a1d3185402781cea1cf012c04050e5840a09a2871c04b0961438627c90df90b21ff642687fca1bb2b4c0be8b50a1b700d420246d78ba21c9c36b856095bb2b740be8b5aa1b30e841e4484f8ad21cb21f8c3db07e11f7e42787dea1af060450450d58a9a157c24c50d3818e03540698e84a1a30e2439750cf87b6176421683f0a19b117c24c40a78b261692040c205010202c2051c0a3000e029a865c57d07ee1262864c7250b321c343a350c7876e1c9437c87468a6f0e343248732890f16548604481890214dc24350c58aca1682861c5710c86413a860c725076e1d2285fca0303062a123b0c19b032a062c4f6475f8ebe30243a68c068ebf1d643a88c3087b30f64500819314990f660c781991575046623287290b3619ec3a483690c71044e089800902310f5e0d280330bde0b7c0de407787b20d741eb407580ee001403a4489807e1002001c0030ec21d7a03fc07f0912028285ec7250df21d1c2a786dca177412440b50858532421285cc3bd0e9542de2f183fea16b069c0e750b1834e42c2859c1a70c36073a858c31103a1141e1dd87448a0b14142838560a15f069c30781cea15b0adc1bd50ab8dde1c7a3a5c7250e95072e0d381ca908f0f8c42350a987c606940208020908f101c2688404892717a424983fe9073213c41c47638ec6211a661ccc519861582853c5f10082100a3c7c8150fb91d963b2878e8107057c04150a58af2117c2698498a14712a4253826ea14305cc2a5837aa13f18640e841d3834e074a84ec0df025d41062bd9040a1370e6c0b74109821203ec010509981ee040c010416f8afe05ba84bc57d0a1942560ad9094a1271c942cd86830e9121260d3861b03a520c60ad90928f6b2124418476d8eda1ed2404c8510fb1201630d81d09003218c400479b90ae1e6a3b3c76710091efe404881f0f7d42562c09093872a05c2821c58120851d163928744a1231f644288826a11f18cc32d484190821ab2846c7b1109a2162845c20504d521863be885c90832184431883c8ed31da44205071871641c2844d04910a5421e0be8b40a10b0e4c1e750478686411a841c32321030dbc139507f812e05c283ec1a903560dea83dc20504851de642b87788eeb41a41e4476b8ed61dd23d7c8570f5d41e61f383e90ac141de27384fca0eb139c28f504da09a1ac2839c645044941c62ba906f8c8a1cca836c2af20d708141cb837aa0d321543e8506794f6284458690658732418e07f903ea0c305c40b683990229417e2ba8730a0bb17b4202482190da0f243eac76d0fa91d763ae88210b65416e82b873ea0b304a40a9505790d21ea642187a8a0ab097441e87a590c61e92829c0df00414146274850ea09f1ab4399904d907e215642b88548f03218c3c0504b90d61e2640f8788a093218c430504787220f3a822c397047d410e0ad809b20830e6c0b8477d8ed61df20b7c15b020205ba81fc15b02dd40f631c83750ac1) (q (ReplayFast.packedGroup 6 0x199452c8a53098e190c3a69029207612ac770422b87261c941db859504561d1c1e986d901c20b6418682b894ab060c52a92818316295a52ac18324f6295493fc17d13f129561c98a590af645ac52d83d500ee0ed41d98a2b147e19940558287064a0ec41a2924f146a295415681c302461bd4183825f24fb1ea43de527b830605f40c589f914ae49e62bd9136a4ef217440785a0a4eb0d1403b509d80b64272939c6431083210439f52718fde120a937c18903322842936cb3f0c862cda935d129044149a615681c30f92499e3d48258a4cb0ecc19f83d2a4c70ebc1d88afca4c34234169525f89d2142a92ec369047d496e085903ea4b31ff427c5257876a0f5292ac57b2351494e37a873ca4a30ab43e1524f8b22169a926d21108f9492e1c2856b011e49260788164a48f15dc2d352458c1e0732921c7f510b9490642d87f3090548fe0b18ef2a47b00f40db523b876205e439e811b0de60c7291cc5e5037120c62bd8830a46f06e40db85b5000a42d291ac3b3067a0f4a919c5e5246300cc0dd4cf1888e33c2829c05320a548be07082b8a45b09743d487c8a45716543a345dd89ee1772133c05504cd48a63e187990449489e35b862ea44b00e40dd52238f86214c39752218bde06e290ac5f12429483e01e920e8dab1b5415c5149806e452290fc5f1008247aa170c03d0bde0b840de521d9006146a90dc03b080148662f88041080d485e16f81bca42b01042025213887a20ba8cec03f233920be01d882ea4231fcc408520f8bca483616e81bca4171b0c904c4490c5d11862308638a40f18343175205855e0c72901c43f0805480627e91ff8ffa150a8fec5ef037947ee2a2852ca3f3049c07351ed8066013c8f651f78bca06ea8fac4e9222d47ce2be917ea3e3153c2d251ef8dde14428f6c60f0bca47ae0e890b5037a41b40dd51e98be206f28f3c3690485479622786c30c5d478e01a844b00e147862f881baa3bf08cc0dd51dd806606da8edc59722b547662cb8528a203014422380709eab001c05844a181fe0e642c0903e8937126c2a484a084cf099c8804f039eaa3c0a8ebc33d079d47563cf87c8a3a70abc17151d18c3242d28e7c54f0aae12d28e6c8270c41472e37786ed080d472686d840ea38f15542af84b0a2eb177c8ba51c58a12101a8e1c5bf0cb118de31b807d041d47068488620a37f153c28651bd8a1604528ddc581235146e623a90cea36f092415151b584721ad415151b38bd219628d8c5d50d3a18828d7c5770a19466e014919a8bbb17741f94bdba35e2cec08e8bdaa35f048408f8b1ca35b00d48d5c5e3080546a61ca903ea34b469475b4f558a323d528d3c02f00e146960618f4ca2db45b479f8f2103c23cc28d1c58102d9468613190e8a33f17a48bf519d8a124172678c05120c133be6778cf10ac1420e1dc9082a33711dc86746d38e461b4c39051998a9e155c25851978af605b28cac0c3019e39a28c9cf49084e3d3a8c2c04d00e145b68b68f3503ba3ca28b6c1e503ee3c7a895c2632203185485a507f82fa2b0a839c61b08394186306841ca07b029c2c9918490c7056c8304857871a44aa426c7292079210e1c69072905f0f8c8c9481f805e01ba40ec609105d2056347916c88230f742084813833644023ebc58120fd06c60d081b082cb055c0b243ef87b60fba1fac3db07e905e60ac8178838b068c0e2441387ba104a3e0c7d70f811e5e3eb87968eff1f5c3bf480d903e2032407c81f10391fd640f87f48fc720543f147f390861fca3f4c8430fd11dce42187728f6321343d84795909a1e523e5c8570f951f1642b87c48fdf215c3f7480b90c6202a3dbc8630f6d150e4078542902320442a1480b9016150a406c8130a851f2e406854286b71f2c1ad47c78f8e0d6a3e4c7c906b51f163e2835a8fbb056c3ee5151808a4542190c3e5064144960d29124a1d3069c87450f58e4e43d289ac725226912261f18488a10b0ed4842449387c6124a85bc3e3216d42c602c90b0a083056c82040e782ba039a36ec7270db9083e0d4820e8e871c943a147478e4a1d1a3a4c7250e9107360d381cc82d7056c0b5416d82b605b20b9c15b02e506fe0d281be837b06940de41b9834a06e20ddc1a5037510061f18400880f0f8c20346398e5218e220ec3e508390ae60d582b889e70fa427941b7834a06da82fc38f20bd100e1f1840287ff0f8c1ff431780b20c5a85cc59b217145ce30b9172a28f01648a3515980aa4562864c3bb2191212602e8848a14f0f8c8535193891a100a0e7c0210b86073a8c8c04f034e09840e7424788ce1582120c24106c2091a8c7c54909694636074814ea3171a243105189802e02728c3c545230b152425844958bd21252835c2a720d60aa2836c3b920d9460e027914ea303151c294517f88be127284fc04f00e10c5e0d38317213d45f60d383130c3207328bdc45f095d453e0d3914ea2f320643fdc8570ff50fce1ed83f2a2ef17ec2074311834e0c42402c0ad00410c461888804a29f18648a751758c66196285cc6832171458e0a49162a2e70f9402d8527083945c62be850e90a31c248b4482f8d7218ba25bc851105d12ce2598551096d45be2ee84f70dc945b610d85db08f60c3a3e1c8630f860d6a8b5c3b707a945a60d38804a2cf1c2418f4515828601ca288c5110a8e14528b2c3930479) (ReplayFast.packedGroup 6 0xe542bd8831207e02140748a2114b219149328a3f051a0e345948a35068a2cde03b83d3076a0a8a594c2ad065206bc16792b7044d2c7679d8fdf161b17ac0dc4a7b94f61d5257ec7030e8d29ee0c1927e8f930ea40ac87c8942349ec3aa47c98f8e1f243dd87a9210d1ece0e182568eab1d5459490ff0f6628440c7832f14f62c74574c39524c91ece87f83250f662cfc3aa8b2920ce2ba41e983b716821d3c4848b3c95d31d5459490ff0f662cfc192807704562ba414e8afd040609d41c68395072229ec5868195011206bc59e821f0f3e16ac42d84e116722cda833d0ff064a1ecc59f822b15d21d545949067167a01dc13a829d15fa080c42b8b3724c713842d55067827243fc3d98b3f04562ba43aa8b2924c609d414e8afd032a080c53d8857072a2cdc2c090670652499458e5263864a01da87fc755165243fc50887b3167e242459e834900ee0a7457e819514f60e541e99235076e2c745a081c30e9e3e0c0e5804f00aa38f405d8ed0a11b423416850ff8f662cfc0cd8b3d031e49e453d4b39871a4b0c3718b3919b715dc89b4bdb8aee493a3d9c22b15d21d54594928319b60ed45ed92cb064a19141c6833f06922c7450882ad051a06bc87f82cf0f661ec43cf88592592089a87fc0e901d603bc53d8b39072a43fa78dc4830a7616825edc74d0eae2d0459e833f068a0d242ca8b0d14221d1c92387130e020bb459c8bdb0dc63c6a66dcae9071a2bf4101827d24c62d041db92cd0eae2cf419f8345069216542438b1d161a28443a38663074e070c8be870105da49a45ed8cdaa59b2ba49318b410c8a0e3496687330ac615a49608b3ca59b2bf4322838d040609f442d879f044206bc965c3451619498e57e827d0c8a0e343a692630cca4b2c432873f0a661aac39952cb8c8a0e343cd885524de4b263999071010a15a453d883116794a0e3aa8b2900ee08ac5748645071a1d5459492cd16820edc96492cb0eae0f4c59e83950722165453d8b0d0e8e491c0d7870316722c7437180f1055a4a0c39a52cb8eaa2ca49668b41076e09d411592cb15d14b261db857525911aae101885310b61e943cf876904b208840ed86aaa59b1d54594868704560a8c1da8ae904ea1d34965d2cb161a0e441e952cb835e4ad4964ca7b258f0e541e952b58c8a0e34838808925694b161da829d07a949be101827d04491d56115926f032604e40cf8a7b167a15ec83383310ea94b0e32485710e691d562bd8ae9051e49e459f92c116821d5405352c18b2a169a3aac381074a1d541e487d110aa134c59b92bf8ae214da95ec45f092d4ade3d8879ca56b44a411349058cee141a115d2b524de4ad41158139120a064c0cf8a7b167a0e6c821909b0af62cdc59c903f20ce15ac07492b70ea2169c2ca8b40a56f1b8c1bf83252572498442f83530faa0a4c1e452a38ffa13f2327c6530c9e1742827c3a50e79241695a822b120a413a936c33121b12416115890516824ad42ca85a70af6064c53d4905a56a1d4495a8905032608ac9368b3d02724ad453d9043213615ec59c906706fe2cdc2b58275074a4ae442f87d506620f22936c19f2569241695a822b120a413e0cf8b3c920b08ac4828b3f1213136c2d5490582724ad41158909120a1a1c95b8a7b0736410c84d8b37167215ac14b819f098e2cf42bd92a320ce0dfc936904f0cc6199457e8205015e09b40278a2aa56f064c95ac22b256a29ec95b81951679475e1d991d6a56f08ac95a8a7b1652063c5088aab04564ad453d838f256e2d045948275053e0a6459f8afd0e9a19942d584bb2186134c59b52b784564ad453d8b2907260edc1e9818f0692284295ac22b16524ad450892b70af6066c59e52b987121b8c39852b784564ad4508819b061a2cf2938c8410d5a14ec938883ea56b0d248218b3721362ce42b592b9161a1b8c1c492b510b21ec41c992b701d248d458e82ad06520b4a95dc66521854ade1c992b6a5730e4c1a180ff256f05540b5814f005e46128b5c29f22d54ad61a4873524da0a7c03b52b38cca1cfa958c2af05cd4abe429878102f14ab63ba8730845706241155069879241a439952a78f7e0c12115c22b254d4aae921847ca5530c14883873ca54f4a844fc817d15654a96082850ea54715ec820903f006e02440798020a543062c5f8526187124984398529f8f761e1294ec5ed08054a6e30a81cca533136c2d252978cf209aa94ac4ed01cd4a3e0ec8f6ca10f0c040ba825694b7090c947823c845708ac1c98a5b15870edc81d4a5b8456296c5618ac7a10e27e45634ac395864a4e1db9288a52341343965289872640ee1a483d29587062c60a4a5b94b640ec9449085158541fe0c5907e95871d34561528f8bd606f2946c0ff05cd2b0e2c783b102fa062c5618ba3208619941438c0d2517131c9395289869208aa92bc3930532495a943c4e90a5540ee52d903b04554a1620c85d0a50721643d882d48607070c181503b83163b846094a5b845627e452d817d158a3b8614f8aab869201da52dc22b13f20e4c91a858f076205f4555834900ee421413a8a9f0cca070c055825f0f5221a43a6873e94af04141734a5580aa0082529c665108128ae02c815293f315ec186c5930b4d0b6626390c284570e4c0c1927b14b2295414c8a2b02fa062c05589f914ae056c82188310af640fc11c822b14b6))) (q (q (ReplayFast.packedGroup 6 0x17fc07881d119960c4c66c49458abe056c2a68c9918ca086c01a8031093e35f466b847b129124e61ba836b1866314c06890a318ad24de49b8041006a30f249bcc4f006633b2496c92d126e057c05b8939016230da49cc0c9125b24dc4968c7703d630ca49bc36306ea090c4968945042e24dc0ad8d3518de0944544817d15c124de2a6855f117600d424f836306ea090c4968217006a24dc49c8cec926f00d40f681d5126e11ec6ba90af1a1d251667e81ed03aa25124a4c1631525251669290af1b7524b62a6855f02be0574854849f117600cc1b18375048624b461981df18f242d430781f9192124b610d892d127311ec49bc28116c924b60648c4e91770d8c1ba8243127631841b18375048605742aa836b02be321c6418217127224b413581a70042325445d8c990d1e251449b8c9119421d244a487390e56327c3888c9c9177056c04588ba992b085c0ad88bb01163252496c2171259073e0d381ce925b24b469a855f02ba15540af8d45034e00841f284b8842f085c96c8c949907321c630836306ea090c2af815d06d615340af849f07c600840d3826b1a6a351449682171906325210bc217043633e26a2cd4504a209346924d458abe15542a6855b194a093c6614d3582be02c2643cc6106c60dd4121855f02ba0dac2a6815f1a8a31f46a48ce71a6a087424f83e30042069c1358d07125a09540588ca898c30d8c1ba82430abe05742a6815f18c2351463e8c8719ce34d424e849f07c600840d38d070b8a16f40ed8d410d6e482269acce7043a05740af893908f211ec69d8d3507c600840d385bd1a0e100c22581d9188d321e1b18375048624ea641cc7918de31dc1268219125931861b183750486321c6ce836b18c209a4630855f02ba15340af8d79043624b4141893b1a4236dc01089430d6e12746414db78abe15541f289450d6e12c249dc15d02be24ea6cecc8706c60dd41218c610abe1534255849d190635e663c81d503c231dc8fb8c90990705740af821b1272320c23c90a91a2a07547a6493b837606942dd8020927305740af893912760082641cd7908f211d46414d79991611ec6b54d219a4207b40f08ce29a4333d40ea8d1c990f0d8c1ba824318c205740af8d21190e00840d28d78990f0d8c1ba824318c234846438d7983aa33e2630c55f02ba15340af81a700420f8c2dd849f25ae325463081bb19f131861f18d790b76185410b893b08ee36740f68db70d6e07ac317844f18c14b5e2a6855f07c6127c96b821912764b7496d92df83da324296dc54d0abe0f8c24f821912764b74641847525b6322a96ec21907c611ec23c8d6b03da35d496dc6b70c86251296bc5bb07c64b6c10d893b08f606ec676493786c60dd41218c950c3a31f4364893725ad4b6e0dd8c76a5af31f40f08c78925b05740af892d1256008249bc15d02be069c01083e319064b5c49b92d9843231da96bc1a702ba057c0fc8c3300660084643c5bb037524de1f28c870846136449b5241833e49020dcc2df037147be32686510ba1043608691eea543025c0b942278aae15442964223844e0d3c111515b89aa456a920c195031629e2802c45f093d28468028e55084a405a3aac57124824b0a115c22b0eaa28440c492a0a5ab1c0c1dd859b0e8d4b4e07f82e8a5a3381c7ac81e71e554b3e2f3865b0b8f171c37852cd8bde06fa965c35705a94b262cb841b097109c638085990e8d09b6138836904d94ade2cb81270a5943fe08087dca0ff0e6487f4c0d8e0244d25d1c701217114de2b392770a6d2846115875513f22842559c67715652de6080850c958b04ac0a94ab3877a1d2251fc57b20c928460be8189156508ae1158755142228fc5bc8ba312120e545624bdd876e4a025e0c7b70f592e8e5d18755147e2f04562c17d15892f061158755142228fc4848b78974708ac3aa8a11147e2de42bd903f01e603f44188349155640ec92785ab246a0ed415184e10142003c038813702a52de683f8395069201dc5d1818b16f12e8e5d18085178205aa5d1c275178240fc2c0818b1826303414e838d0c922e8c91a83ad040602ac5ee822503861e643d28256978303fc0c5827518262f0414e8385174648d41018bdd16fb0ab40e183290f912b1e30c81cc90af080c13d885695831b8c1694a9f81e62a4627880e6947f28443aa822b15220d2483f839503162de454f8a3f17460ed41e94a3f85220e3432283ad040602ac93787990f4a09743318665147d2a7e042808d212a3032548c68714221d541158a91158e121c9418645258216ac2bc80a30cba424c255817d15822a7c04680ab1cdd2b1e5be8ac6a5471e943cc4b7d84561d543438a11152219143a6830d0af615e4051865d02fa2b040468ea896ef0ed45b14b6f84ea2aaa5b1c39520752a460be8a91072a15ec9418b7d246a40ec5b783b516c602ac3328b39249e2dda59cc58f07621bd459c52838af64b02940c39106860f4a93fc055039549ee9518858a4970ec42c7873ea45f1ec4168510788ce020a87fc0ff02d5421e2f581ba8eff0e2c92586e30efe217c96140e181c20452833c5710e65412e1bd82ab182b080c9144b418db248ba59fd1070e812ce60918741209605e2594c7c30f320882508c7550306284253dc34507a528fe60a8a218b364302508ca7b14221d541158a21250128d61c28b289443) (ReplayFast.packedGroup 6 0x76467a483583ce07cc67146839886076c61e42eb8d060bac46b884d045624dc0d3804f186e20d41f29169199631e40188075127704b40a749378d7e183c61948d79a321a0c49d827503ae32c2426c93b0d0632dc17585550a9a213446b8937089e111c2d28c4f03ae3d34650806b18ee030c6514c4f8a9a15542d28d15194201ac63b80c3194921362aa854d109a0f942228c790b4a01b4650484d8d0646840278c83109924ee1758d5a927308e404e468385d61a0c02589391a62030465649398d06013c025800512762da406180c1127234ea49dcca503ba32a23b2c5eb047606ea341c023005e24ec1b582eb06c60f3c0ae815f189e00840d386830ec9313e1b582eb06c60f3c6274c9f993e05fc0c688de993f232c0c089a2989f056c64f46838d0601c25b2c903116a065c48e468382ba056c2aa854d02be113c2d28b650d060084627891c996334f465b8cf2926f33d40eb8d1c91af235c0f881e519c5235e67581db1a150dd6228807085d715542ad8cb1028e24dc1ba81a7229e30dc296882d05d641cc46b42eb834e05740ad815f00da0bac01081d1067a327e6278903032622d2627c17d0312232a5b2c15b248124e624890f6905b183c1a081d086eb32c40a385550ab60dd4416893919e120b649b837507ca2d9464f468382b617d646d817d12310dd649b815d02be313c34183750bea42a463b876486eb24dc6278683105a057c058837506d61144255826b196e327a416c071045600d441a4683926e313c65886830e2a056c2aa854d02be01c4058802f2172008c35f83490b4e49043af8db28d07313c49b8cb10aaa15340af844f0b4a31dc058882d0cf21a0c1a4815b24822b743af82951aa1313e49b8cb10abe155462784b10bbe0dd41b5844f0d7a469c31780230c120d2413982a6989f24dc6588c4f00da327c64a893b0045327e64f8cf2989f24dc0ae815f045620d42fa90a9193e469249bccb100d608ac0258051126e313c8e349378aaa157c49b493b847624ea49bc9370971332e8d0855f0aaa42cc8398261088a12d265bc033192932c62aa854d0b4e32860ad85ac993f368c0ed8d188ecb34843b28d40993b16fc32d4c95846a421a645c33b025d321e02a8c8384c234d2640c5ef242d207640e84b898fb10941154c7982ba057c0d3805d004131de2af855502be02c413284ae98e7157c0ad854d02be028c04e803b092d31be05484b096cb05740af8b6498cb485c0de8c6185ba143a62bc6212122466a629c575071e1cca627c5f500a220d2623c05d216525263cf87d2926f004c00a8609126d0dc6319861506d60dc42ef894921d61bf418e4c338bbe18ba5b4c02316d231f406380b5188e012c6544b6981a603340608c33009631ba46bc22b106b35c46d184231b0917d62f48035089617d2011c0231a7a20d40d281a71a4120d641a8c4f00662da469e81ed11ae31da627c023106a34f40ae815b02be00842dd806f0526313c465817d1205313e175836306d6411c8eb81bd03a234825b4c0231922235e0668d3c8047235c41a80230abe0dd42aa836b0bbe1af4227862f0c12183c306826b1a6a12e246bc8d716d2322c6278d3d04ce02dc65b4b699a7a034469e88d7189e099c5b44c4f989e20d446b81a71a7a05740af8c531b3220b41f28021006607b47a64c53906a235c0d3855f02ba15540af8c530066315a629cd3d189e314a62bc02107ca12ba629c0d125be31da627c55f106a235c2aa860f03a212bc1b5837119e2111c03a8945868204b44a24c4b8062053a61bc15d02be0f8c01a802096d3031463748d796d2235c69e80d118f2075463b4c118b96197a5b4c8d7106a34f401180d118f200cc2f581dd00de06f41a38c8096cb0694019802091af345464588351a7a05740ad854d0ab6057c0f081d503ba36647a68d59034a42a4019920f07ae00846b58ccf1b3e144c27b816311ad24ee019893a9293069c49b49458e120c7249cc7150a5924de2ef83710ab618cc2e887170e2a1b72496c6b30cb120d641a8c589177177c8e1862e909b157c2aa84b8906f36142128d70906b034c69e482d8abe1554257476599ce076c68345ff8bd217d6245840285d705740af915683731ce460840239a7a369c45d836306ea090c01181b90a9a00d4018855f093e323410d85f508f60bac66845f5806a17d40688d6a8beb12ac05b8cb08373008c0dc8c8d0bea12ac05b8c368beb034462b42eb82b625220dcc0c9004606e405e8c6e8373035c2558c8a804722ec005800d06c60dd4121855f0aaa0dac2a6855b109a24b4135802303d607e40fa82eb06e2156c63b8c9119021794307914f03710bae0648022842f20d43c783f0837317440dc86dc80470dd41b5892d04d615342aa855f0ab6213445d800b001a0dc4011821707d624dc0f681e918ba312c30785e3229e174438b86dc842f008c619836306ea090c45d892d128a1a3c3188249189e2054416883922a624e2011c8bb006a0d8c1ba8243128a35c41ba836b125a22ec01982170a9a157c01a849f00621a3c318826b0492008c1b182430aaa156c1758c77102a20b441c80d10cce3d3430090a319dd0bae34783630a9a0dc42ad81ed03d217d423d8c9118e6320438b8c9d0a1e0bac27b82cd16d117d62ed863102b62a4c325882d106a20dc41c878f0eca199c1fa81b10bea)) (q (ReplayFast.packedGroup 6 0xebc5ae521f89b2487a983ce0f1bfa07c470b53058ab2152c28653038c321c6a938c4c7050e0ebc3329270a603446400290f8a51f0a4c14a8c069e6b45a425c4dff9bfe3cd49478e2a9bff37fc0f381f31e3d20a63da8828a5ff08cc17152fd85260a045ce52fb80ca4b8a97cce311eea076479d4dff9bfe076c70652f78c2a1a1297ac281052a2eba979c091010538460ee8e10a5e31bbc42352ef8c461c82976c4d50d951b7627786fb0dd21b726ccc64f1b321742975c54b19e9392e2118e4aa5d30abc18c52e787da400a972c4c709054b8e14081c31c19235e46b823c820f0e5c083809502d54b86429904919614b7e6998c4d03ee317a96ec5450a9212e2699cc491a6607ec6a14ec388be12e2757cec31d5e0bcc75d52db882a378e2cb84ae9bbb37646ee81f11bc53d560258f5500e1321e2cd86ff190e1d2208cc1190ba142861cb815b01fe0b8c119822921414b662608bf0a5af3e0c70f81ef1e5d4b0e1db83d28e8b4a6c5638744a57309bc1348615256f013c0e84fd19fa23f343448fcea567162c6764cf38cea33ca085c57f021549fe94d927ea2ff026c2c0917ea33346642954849958e21240e580590a5d49fe424927f0965496e157918520da1c9c92d430782421bd418352a58eb2277a950c335065a290a386c70d0e954a3605481c104d945be3d084c122dd496e157906d07721ca468552538dde04141744823a1ee208c174521f8c5a116290bc20d1b31482e768927f1f0548260d682e4a4072eac0e18be2a3c30da412250d58cea43528efc6f30e39471e3748ce6a38b13048d6c3ed090132861b3836f194135e60d58d7898bb0a6c10283bd0cee317402a86192115467e1b382e2a3170c7c6238844a30b0e5c0da86ed05c945be1f687f50901455e2cb915a85f70bec12c5153809601c28a8c64504060882839d073175d31ce04d8c72a24b01840a550f7836a1bb417450ef85421b2a86ac59b0e9142f60aa90b9a30a053a859c4e92271201605788049a6b095c1ab830a86130c243768d34a15f041c95047c18f82217a0d9c1b321f142a688c8005222903e607c8107004142461d083a3160941ce0558b5a9a770a1414b8bae983334645c08d3b183141be53281231431419e5218be7023e2c8a36ec2b30db91d8e3b185dca09b0b94173803d037536ee49e89410ba1277e4ed89df0ba136de3228b809b3f0acc37490bc9b3b1b7c377873120be15b45684d9988ca18e26becb5b1a322d1a6bcc2b1004135d6376871a98e716040b94c1998324afc5c3405584d60154137455f8a9a157c639849c9aa340fc6a881709ad70e8c1cf8b229ab70a141478b669ab300e48fb405580aa07426a8c037014135261f183e508a1351641287df22a1350602781ca9a7b0a5c1478b8e85af0b5c1bd4d3b8ada41ba085c10b02e533e63248cf89a6b1c8c38e862b061134c61cd809b0485348601c91de99a30e646684d1d8c86131c8268d198c86419a68ac1050a21343e1fb85109a17174437e81c90635341e37085b28e0f09041228205054d1bf637e87070ba133e604682248cd719ac33885d099eb0e6481f4cf389b21b32339c597096919b633686730ba133be227909e99db0ebc9594ca388be328a63cc58520e930f62fb8c3c887f31e421f4ceb89e24ada5bcc4e916f1339e1cc928c99c7178c9054cb78b1e32da658c3ab196114f62c9853c8dff166c37f4c4f80a2313a66cc56d2571177601585dc99af0e349614cd18afe496a208c04708211f5e0ad87d6999f0e540b74c438bda310a63cc3e518f1332e02091e0998711348d64cbd80ba41ca65cc041224912568538495047932de1d8873c9963162c9294cad8dfa1c1c8f74ca98b2a0eec3a344e18af213842d14ca58dde143a651d19f093132861588a54991b323c64685608a7b15e426985a285f7412439f873b0a7a0bec3e14c9d896a15242d14c998dde4a9252ac26b04de01ec52a46ff8cfe1bfc3a14c958e021c72648c7010e8531de63b84b4990f19ec2e84c8389aa45fa63bd11900ae12ba62ec3bd0cee1d12411c6e90ba10c2637f8822860f0c241a98306989f11148d34c43807e471261ec5d5231510fe2f1843f240601742029061186f15f422f91f49867013c30c921e96d3376c0ea8dd8906b05740af8834927313448974937826e053a46bc655013d20ee00a90ee906b069401c80208bff17641f8448b887a17fa1b8c43d0916429a175cda705d60dc23b2c33b068e04ca1b8c37116d2114e01c876486e3235c67981eb1a790bae6d3883b11ae0bac1b88d1903b233ca1b8c5df046a1afc64e8235192a213401c86bf1866197426890d485d7157c2aa8c87126e0dc449c883506e20bac49b84530abe321c2a685550ab6330c61b88d686e3183c8958263002a01641b881cc986f02cc64c48358aaa198c49b8c870abe20d449cc443096920d6643855f0aaa198c25c445382b608e441a80a300761244229484d8082325241dcda705d620ec62c8da303ce346241dcda7109a325401c82eb190e316449c8cb88dcb20ec372493981663232426c84d11af0bac62c484d85d61a0c46b8939000a015442680b3106a324249cc2eb0d06235c0ad8c83109a02cc05f8c911b3208e424880a291af07cc679483582b6057c49c4683906a1a0c62e47638ec645ba426ccbd03e6328a41ac8351a3a) (ReplayFast.packedGroup 6 0x41243d287690e76096c37980c30d5e18743904a578dde295a12ed25700ee09d41c983d3073a0ecc17d874d071230648218ccf20e60ab4194825d17562e9c2b686e30c8649847fc80e9047205aa839c74d17324dac5ef4c19840248ec194825d8386097217dc74d185a16b461386650386410c12e832f1432297c12fc58f251509763a6825f25363e0a070c0e1069201dc13a80e105a21d3417d8af102fa0ec42c78a99072a333c1e98b87076a2d9c33280ab19da219443488550f52336412e8b6b069e128416c8c1885f70384168911124460bec1da928107a62c541ca919e85f719141c6874d00ee09d494f8395199e0f4c1b392b505f62e5407f907f263a0b8c0429323035a41ca95acbb717322f8c250932f17bd4a7e1c6874d04020bec91dcaaf02fa2c8a911d11105a219143a6807704ea0aec15183b507a60e540d79223256a0ca4557511181c20ecc91a9281072a44448eacb15233f05f4553511181c248d41ca835f07660b443a6807704ea06bc95a8a830b1e1d34322937d0446033c05a9111196e4de491d511190ca21a442a876921a21ac436f861d0e4541ce894822284032c140be8aa281c30b442d6839522220e343a6907305220c9419f8c2705f630b41da80e104020d1451c420183060d1458a40e1a22219143a6829107560e342d6815b05760ab40d7937f233e28640ac8b2904020dec8848a6523aa16043eb8c3701c240fa8eac65d14be3d7c04691331d5144260919108a33f0ab40ad818323aa4e445aa8b4f0afe47d461b9334a0e71d341c685ad072a0f4c03b83b3076a09d461382fb185b2c140c18a2e984f2c8c0c18a4285f71994322820305f61e6441e926f019e1ab2168c2d10726495c535923515ba41cc6138bcd068603fc83f928100ee08cc8cf4c2796b62ebc5f481c306520d243d68c2d10923dea5c7c12b0096054a3d6c2ad0652163c1d786f502460c0c94f817885a32e3c5358add072a48d45f48b5b05a22f343bbc34301fe41fc940836724490b460ac83ab199e309c1c681af0dc60ca415682d10f5a1f0c1018b77175d0afe0ab8777057e0592639c39b18e539560ed8e548a2748845869133197248f428952239ff22c347a14213870a084c16482bd24450f461d983d082db025c0b6405f8836017a9d8c3830e654ebe2778560a75b1bec2778528a7571bec382864ea75315fc8fa46d78c2e1b5a9d3c3ed09f14e9626a8496a7470ea41d88beaa743080c1c287c49a631954698539f8dc62d3a9cec3890e694d8e2cb93630ce545461cd83891a3233645fa8bfb020231ca161c79b0f8a0b0c1104db78c8a0e3442a8db70a721cca6dbc203071a1e6c3e282bd22a11cbe39786431b6d1cbe3978b8ea73717ac32c42ab8032004c05841c186ae0aac0e08256a4a30e9c9285387a70e0b3a36dc6db09e20ae29cccb31052e2d6a9cbc2ad05a14e5633c86c6a31f15148c74b3f87562cfc1855393802e027a9c8c6e30ada03bc930538f8d9e12ac3634ffb9ff6417a9c6c3891a314e2e38487209a7734ec1438c0687a30cfc1e8532d805e027a917c64324e1475609091088f8f48bc3e34ec388be098c761932d09691c361dd870ca31318342e842bf858e0afc8ea821ea29300dc8c491488eef0e143bb538987420ebc60453878f621f1a986d30d17320eac5d8477b973a1d645d747778eee1dec3e1879f06ae0af410f510987561bd48848cb0a70b081483d9383847e00e49c0c5e5037943d615b86e721e94de63c186f310aa4de4868537f9b8e2c34681537d8f321e7c824885b196e43447fdc6f326f1097e3a686651ff5096e12f835504b5462e384812d23153ae60f78eb8a6f7425c2ab90caa6f31b7c38e5377958e4a6c3a5537583e63fd28f4c04123d14dce14e90f0a6e34dc45db833117ad4dc6194832d17794dbe004801100dd4db637585d0a6d7131c95d5369848608fc8fec03923f94d9e00c800b013d4d9601c803705c54d8e25c841509c908961c082248c6b18d425c5361801e0014050535f805e427a289c57d093e155c289535d87324d629add33d00660b8a9acc0ff244a41fa921c48124864afa950d2a117ae0cbc5264c199832307a79acf3504e5456e33c915aa6af079470f535598d21cac631472f8c92307a10ac2150e5d4d4e1f58484a333165c8cc4d3d9a7a2dcc1488c06a6a3048408e8b54a69f13a484bc3f7212d4d363af8fb2a607188c981534b933e1d444f053498416441a9a3c1a9034e09aa9a2c46523e94d0e1c682910c8a210c9a0d1290e5d4cfe94f8300a67b0b8c99481baa67717ac32d5339855e1bb43748d0aa2971ca48a553378cfa1a042e8533588ce3542999c75116b942be2c08399215d4cc62788560a65f0234323856b24e10c6612b811b0383070418c532d89a232f2942c4b5096611949425225a652489417152098dbe4822995c0a90cc6455a57ec3bb15f94ca617185ef05cd4c9e1c68225263344a439a4d5b9ab64c645ce5325a61e3082991c6df0e6a15b43778baa86b71e241ad5321810a425298fc08d0c92088a98ecce706ce4a0298dc203261d4c66142827b16e515ce2b9808b24e14c46988873285f70ebc3d282faa3e713548f953178406087a98ac62d0e454c4e88c800522454c46299873ea61f0e3466b912919f14c361d383af17d54c2e1db90d49edb07c47b65309875a)))) (q (q (ReplayFast.packedGroup 6 0x2d827f6c65509aa45fa784c29305022bea768c28b15cd389e42b8b2a9b3f215c5734d059f5a3dec1278fec86070e9c1814c878b3a43f2616c27f05122b825a0c55709712c7603392e29047161428d47558c920e343aa47c99452215c523477b8022001408b47498b1a048c0bc47458dce4db2397c3a507462d72299c277040609621bec329055a1f22184cccb161a44cc24d425da1320552107c33f00ed0466844873281c3083c11690fd068e083c299822d21fa03fc83f8ecf0732038437f825d06ce4d64673932905c61ba40d2823b0231097611680e121260a9c1078533073243f4831854501fe1284767825d251e056c392907d0e921d1c6cf867b190e0c2487b822b09ca197439784cd1f91083e070820f07760ef437f81cd0a66083c1ae822d21fa05bc61380e1077a0a9c1dd8369251e0df4821877b26d21b662f385c70cb10df61168c2721fa038410783bd054e0eec1ae928f0a6630b417d81af163a389c78f420f86fa08b436c93710a66083c1cd90fd02de309c070928f2126166c3a2874716821c4c3bdc77b1eea3f8437192028ef7097494787591c4e2fec3718f7086fb08b441180e0841f08b407082a9041e0df487e8c27185a06bc58e92d5045a457494780e12126166c3a28e270ef61d246828203074e198c9344b1d845a0aa494785331e762c740db816d0e5d30b65b9818915e1309e5de863783122c52107c22d0a6643f417d80e10e4a056c154928f2126166c3a487470cf61c0c3a2820f26e22d0438a8dff029240fc0b585810c6e02841bd80170571083e0038009041e444a5a0c22d251e3d8c7138fb2845b14cc0708395076e29ec11642fba26648f40b542ed8bbe179c38d422d81c20edc299839507aa03841db90930db21c9429983950b361d1c86082a31da2410c116834901c21d1413882ed1d72309c6168a6b05f6070c3218f08845b056c8da822d02d62d041bd4eb99d72419a814c38905b12de62bf8b789fbf15fc0b84ed181c214cc614c39525850aae1558c290ba132e665c81bf0bd6125a767c91d0312268a75cd35120dd389e8ae81c30ef537762bf850c9b3b080c9164d7d812a03f40b545338a662aea60cd0d31ba6033471345338a6603841db839318320f4a69ec6e301e237c269dc03300dd30c600b8011016130a641d801b016130866ee81fb1d712e4675a8ecf03e63772420cebd1d6a076c7674823a1260a9a191c1ab003a004c09883228e77166c25390c08a6714cc55d46d9a5aa038215cc6d9057114ce0708c1900ee424c151425b80de37fa070c0e104b63024168c18916b9096e0708c3105a2208c92b8bb1050e14cc5ae80ab24ae2ec41ca923517d6070c986873b20863084321857106922d8c55583671b3a2f3c194920b03860e24156939d0652214c42c87a50f6e1e543d8825b06020b4c348811b01d244940ff482385a203846188b91052219142998ccf185215b439d882304062ddc5d8473b86921cea411d32526424c9a39dcccf18521b7c371931d179d14ce0708a6d03062d72168c0e115be05f45ae425f870e15bc924423982ae056454140e184720c94070875f21fa2aec12f8189074a0e0c5ad939907921f3c3e8904910aa35f482184a10b022bc458a864519b21ccc8688b4f0a661b7c1a08101209e414459186f516a9097e07082390ebe4a3c55d90fd04be301c1a390fd1576410c5fa834117ae2cc42b8909b17f60e6c1928bbd0712454415686e31a3a214c88492610c3e412460080e9045632dc81f86f30a8e44fa12fcc071a7a2dcc32282a91fbe19742509057177908e616880e10ebe41cc55d815b2086097c11c8189074a0e0c14b8919123a35f442f87d507920cc41968b1524b62c8a11cc2d101c241cc55d904317ea190c2638b310b1e0ec44cf89a30ebe097c1cd873b251e21043318d3b04724d347ef937101fe41fc0838ca104760b8a11cc99f1346410c768937101fe41fc11c8233242e40a47af882309ca07c4313902e9da30e6c7fc823902d63a4407e80f3016a20147684d3b9576410c5fa864321362fec102839b02b60ee469d8d531fbe41b41bd8bbd056e1b8c7f090a18bce1bc269dc3b91576410c5fa8b311a762ef41c491511a3a214c30e9049196e1bcc3904d3b855e428212fc25f03120e0c14b8b4726d62c1212fcb9d16622fd469d93890cca097a839c73b05a203843af8abb1a7a44440c48af10c8a467c5788645094241cc58a416d8b0203f40b651119a7a2dcc3229111233f19741548fdea22334f45b98645157612845de90738552415e0d78b1c95772aec0c9818915052aee55d817d166120864108cb08e77038487e42d181c20976603818916b5038612e80e124ae0b4439d930d1832410c1a4874d185a0bec3328287098e15c4321927105b21ab405a834f20a930661a485ac8e771d3419e8337185a16b497a8665075e410c17d84c70c860b6442083890b1e2c5217dcb470306297a12ec0e105a20e4c1e983b3073a0d9c03b827524ae0bec12e873b2086415c60c8b951b3b03fc97f907e98331d3433281c318322c546ce8b46a0af1d345db8b9917be367683f85710c860214938473b8e9a080491d86650386475439d8c198156492c82b825a8e7719943a68a83071e15d460c8d9d05ce03a483991df0e7541ce43288690ef21ea40b280b504b53066332885310b6) (q (ReplayFast.packedGroup 6 0x2efc38887150c5617942ef85e317a23b0c5e4832d17721c0c5e18751201e3d5c9a4903509ee075c72f8eff1fee3e5a5e8c6291dfa08b45df87111fbe0cb45dc87031ea62f4277ec7110e2a179431485df0bc608b477e8f5d1fde401476182c91ea1401638a85df0e221cac76182c91fd53fbe761832917b21c0c60590390e9e4c846034feb8bca3d5a7efc7110e2a177c7614f538ea240e277ec7110e2a18ac2f286290bbe08b47ae8bfd0dc63b0c7a9903303ae0b1c9b48f971fee3bf27d0c53d180d3d7638887150bbe0cc4761cfef1fd534f661183ed18552f865f283ed17c1312e18b8c4b02a5313e2128f4496f74d9c0eb8f96845b1c4438a85e50c56177c116936900ea3fbc9b381d726a23e5a52cc3951fbd1a5e0c585b7832a2a12116c6970bbe18a42f2862b0b6e16e438a860b00ee29641c98b7b1d86313c1168d3d1eb9313e03a8299072614f481d85ab076e4c8c2a4857b189d3b0e31580750bc616e438a87110c161444081814322023b0c94384e90a8a142a7aec18b16a134f638885df1a7a40ca761c3d324ca0edc3874d3d8e221c542f28b7b0c5601d499286e326d52f0e5e886e318552dee38a85e50bbe01dc52c829907264df49328ac694c715dc8f8850a94b3296438887150bca4cba52cc7110e2a18ac2f286290bbe1a5c03b8bc316f601dc15183b5258e296403a8a630ef64582531c14f062e298c37190dc94c73e847ae4a59a6fe044c7f5833314b2280c53180671a792dee2f187112642178c38885110c520a8c2ef85e50c5616f42dd8715266e08b45bd857d200a142c01b854f09da13a44028ec326f92dee2728b7b035e3d425bdcb8316f613140338e56a66f178c38885110bbe17943158715266d4e269c48f50a66f00c484f8f5127123faa5e1c7110e2a18ac31485df0d2e2f0c033807705464cdc1da8b63155205f458b536b8e221c5431585e50c52177c34b8bc300ce01dc5e684cb1ea23fac8108e5f03ae13949b58f94a7234a3c8d3538983ae3e529bfc153062e4df69be8e071c76075c70c537da6fa07bc0f18f2aa6fb3d040ec8f7ea6f3454c25c536d8c5608aa9a6c18b15d93fde018909e9f433fdc0eb8fa0989f2aac2c982a3072640ec1b483b7048a1a149808c4f09712b568498ad502fa2d4a7fccff91ebe075c7d1485190a232f234bc5df0bca18ac38a87110d2e4d3403a93699fde4da49b346978bbe179438a87110d2e4db47a88feb268e075c0f48e5f1f2a4dac7e7536d8bbe179438a87111fde4d9c0f481ef03ae397c7cb936b1fae1cac7e9536b8c16013c0e8870919e2178c2ef862b22b246849af92dd20091a5e38885df0bca1c5434b8fef26ce075c7cb935126d307bc72f53679ea61cac7ab4fef9fe21cac7f74f979f361cac7cb53518c561c5418b8c4b9896427a34bc5df0c52179431587150e22182c81a8f511fd64d1c0eb81e91cbe3e547e791592342013c81881d10d2e1c248108cf109ca4b74186534da68e4cda9a4cf5703de3fc29a3cf5103de3faa991c3b326454cde03a8e5ea66b1d5c070532f8722488c1e9500fa01e404c395900a9cbf396c731872b1cbd4c969119280a64315dc9905323a49e1c3a990c50b263b153c2d3530d8aee4142983c3492629001e003800500da0972975c4d7014d32861599337194149ee19383c88f9b080c3e68cec9f6b3364371927a98430ec40bc46738ce612ca5c8cc21172136666cc843108563ed290bc34326391d261d487488d5702b49a4467d8cfa485a141c2830d5529569a38a5485af056c16e92eb05ad494e721842d1cb141be1c68730908b04b44224fa9963632c459a4e33868e494a07ac0f520dd38467088f7703be38ca708c1f51c213d967118f6503c63ea297fc5870b1216145ac44078bda101a97ac0e902954b7e2a9855d09694ad62cb852a9683153c5a0529f80b61072947c00f000a0272945c61b0ba100ee01d84028ce719cc20e4fc1862e14a27ddc1f303b23e3a6cccfbb084a3f026a2cd45187908262e882091b3149a68a8917f9c8645fc72c52499c56388c2118e24a47716d420e45578aae1524287522386ce0d74172520b802e002405051b5834a46d20d9c397047e06cc1215203a482128464350d183ce3422699d0d11a6547e62a9855d095d43c61c890f082170e6408551259e4e44928efc4312005434696f81f503f2357a6e7d0d11b9d47569b3823c81f303e481f5151a2a240242129018a36b06a411f519fa2a2390c8bfc4231c99454621584311ffd3b461498ed0a24b3eb471481ef1e65444e2f5865ea22318ec175506f89e241ba884d0a707fe12242f682e8a1a717842f282e4a1a3077c0fc8f929b9f38540f08e589b9b373c71080d11c69306660c90d3019e03646e64d79873235e417382e5034a03e2793cf271c2a07547014f2783d6077c79350c18b02125a839c40300161742608c5bd182141be15891f8a0af0b7482b506d800e00140584f3fa02a407c2158e528bd317a41ff4f2980a238e6019807085b700cc8a942d785b60b5a702ce051e5238e40ed81f3260d3ca670281fb03ca4c1a71cce0103ce3c82702ce051c72075c0f793069c733df40ec8e389c0b3cfc79481e31c09419e833906d03b607cc70a506d9c06079c79350679e9e39640ec8f9296c30a4c5b050638502253a82bd0a705be14425b0c2810516) (ReplayFast.packedGroup 6 0x1e2c0d0849e892f15742a5849908a6125a370c54b0ab232921b8c6e1036a0dc43af8d888dc30dc40da8c5b0856361a134c1b506e21d720dac371006606d49c091e904d21b846c44269836a47a401993810f1a013c4198a3b04d235da51dc4231b4920ce1b881b523d200cc9c081b70f1a012c1198833084632fc05a8c9290671b846bb481d8dae429a0dac41f036a01d2134cd1103c234da0dac78d009e06d413481e51a3509a61b8841f0a9615643708d5d242a0f5c63041b5836a36943c6804b06e2107c2ae85530bca20720dac78d0096154c026804f06e215740da82690c1212e2134c36d06ee09a465f8d4319be20cc1a181751e1120ce68f81dd1abd06d61b683770f1a012c0278269002a1ca439381a50ba217940da8d43208e2d823c6c033083e01c21b8c41f06e22e22372cabb14751b5e2ae854b109a06c424e437186e22aec5698d77034a17c431f8d1f083e485485391e90dca1b5c6de46e585be0de236bc5590dbe45c416e837983c6357a1b8cad3083e10cc1b8861f03f6079c6b983e508121ca42ae83790aa6152c0d28041199617c48f48639214e4854108863f0dae0aec309846909ea1e346868d2b1a4e32041878d2910661b443724bc38c621a243254bbf9af61e2c69b437195a6102420f8d7323d248543778370977307946264bb5988a07846244ad395a610c420f8b899e52316a5bdd35518d92b4e6d28abb834a179440a4aa9804a46e231fc7290e4e0f9494545ff805217fa2d9c63f000216ca522c4230bb9175e2ec843122990dc62ea85d71b8a36841b88d8e947717c46a18a3b1926484c06b8d9a947703246a14a278e5636fa40ac7290e4e0f948c44807807208cc88a478b8d821e2a3f4c1e51a451e3e23d83f08f1b345c6888d1306e2348a3c5c729046a4cea3bcc4a718cd1d7e6d2842b18b51d7662d8d87084a35ca3a3d24115751bf638285288dc3361c2118d728c7b050c73646398e521c9c0d283e30be21742315c5fb0bfa344a2efc5d90bae36022abc04f1c7114962f6930c8a2b0d149b944fd872a05aa21fc2dd226510e61c9829f07a90b261db874685130b7c8fe422d809a00c428a421785124072106c41f005a1c44305862f045a0034002800b059200fc01a821710a242d40e884390dfa1af435b820d08c218e42ab90b6842f085c11682c9006a1c5402083f48873398c80e842920450fd696b81e309f90b26116800b001a00b4305841f0c5e085c38a871107ea177c0188033087e33c442886fb0e12149433592850ba20b2435f867d20d90b261748511087218f420f90391dfe3d5c51382c909ee2ed221fc43920390fd6116802d0c16107c31782170d860fd40198f5703d23f5a1fac02d0c16107c31786c3051218aa116c02d0c16107c317822d087e177c36183f50c5718ac80e84a91dbe02f47eb463d9f1207747de462b805a182c31786c3042e394471881dd10a2387a2efce63202610bc811443f8c1600b410b822d07ea398c6da901d087e078c7cd44fd83ae382a1fac41f0c5e0a242018e630852135481142899cc61094809422d805a182c10b822d07ea10e48f282891fad10e6809842120450fd6880901c86c7075c7ba422d883e08b410b83631eae427c0eb8f9a86c736cc6da8c3303623e6c0ee8fd6845b107c305822d1d490a266d98db503ba07a47cd91ed1ead08b68a98edf016e02e47eb8ce32045085e38a8ff0836308cc66541a184663562086c47b0052085c40a402d8bbe179438a8711005a4da49a38e5e805b3f7c9b6810d045a178c2ef86290bca1c44305802d03624adc38181a083632dec9c441a1a01e1d643a687570ebe14f45fc83ed26422ffa016c7110bbe178c80783db1fbe04342f285d30c163d5c81c9035034207a40eb802d0592190c31e86451fae3e5c0d891a1256e1e2c3c690370e121e3c67883f5203a1b84300875c832f4d24731410d8c5608ac38885df0bc6403c0868fdf032e1c4438a85e50c52177c116860b148a0d8c569822d0c161c4438a85e50c52177c0cb8fdf021a29141b183ed17ee0ba42dc861d0ef210e43808c0b0e9e0a24603443981d21bcc601870f087228ec603443989ce15b44118803100e1fec3f484fd0b3e1cac9a384388ef3065c38887150bca0ba4116860b0c52177c7ef810d148a0d8c5ec832f149e0fb45fb84251cbe050c3bc8c070e9e302c3808c0321262e7c5638b330386048c783436387da2fdc38182af18160d8c3a78fa0948b13d45548703055e0d8c3ad87510ebe14f469e436385ca0d941b192231eae07a45224aa9865a13d45f08aa915a740d47ab936903ae4adc7cb4aa98eb61d448ae8bed147715e49604a27a03a45cc8b48f1d05e63e6a3bcc7150e221794911862b0b72182c2bc92c1249e312c974870e851315e4927410d8e221c5431585e50c52177c2f1822d032e3f7c086838305d203a4379828925a638cc5698575065a2f943848703055e309461591850ea2162c5c48feb206a413c10e88650ef20592144c7110e2a18ac2f286290bbe178c11681971fbe0434911832d14761c0c157918505ca0d8c1b2833514de289c3a88289148b41ac7eb4a3b866a2912086d22317fa38cc0868a4f00d20cbc5ec8e5f00e6013402792e8832f1c4431485e3045a3bf45df8bb91fbe144419a8a3b02022aa40cb932117992ee63148efd045a))) (q (q (ReplayFast.packedGroup 6 0x333205bc453191217ec6c4878b1a7202dc65a82670c4f0784689460188a632243c580c91a7117ee3c58d3908a632242f586bd0bf6032462a45fb9a7206d41bb836d0066113c677878d1a263634135824f174a1a646c942d795760b5c6dc84530f16324c6a180c90b63111462f42d78c4e0ddc1b682d70b6234240f384450c0116c60f081f9188a11162228f2886eb0ddc1b682d7a146311a0d9c729222501162ec85dd0ec620242d891cc804b01140128d96808b06cc0128497081206d4394855d0e4e154c39281a5138601142f286091076174400691f7037a012416b86850962099c13283751a8e348c0ef81dd18c635842d9c34700dd0dd623a89bf0d421a946a942d786ee0d9435c824305ae11d44d742d78d7200342a58d471056099c69181df18c6207c83290f880931ca449640458366012423a8477008a36e42298c92808b0dd44e181b3009211d423b82d70d0e009424b81b5046a36e464b8d21100e17bc66085b300890b5e0128497081215742a985df1b72325c5c48bbe8093270c0d98025092e10240da82d70bbe17ec6dc80491a861a943ef40498bbe36e42ed81b50c82347c41588070092324a2fdc2d7004a125c20481b50bf61f7e2288c0e8bf7270c16b83750c82009424b85df081215742a9869d1a46079c63187df09610dd601289c308121f8c067837485af270c01284970bf60b5c229823519262f241ba8c70977f0094204855d0aa612c41bac0250812099c3af8039177e34240fc837518892efe01c80250812079c0f0837518911d7e63f81e118f50b5e2fd89c3004a125c204855d0aa61b3c3af8bbf17920b5c4038c7b03ce1f7c61a42d786ee0db46538c7103ca08cc657913305ae028a5e4c4090aba154c6374bbf881215742a98c93171300e41199115096117ee34389c30366009420481b50aba154c5c4875f0bf636e468f85db0093012401445fb836606d42fd4b8983661a1c0128497036a08d42fd8ad381a2350a2fdc5fb0bb2315a522ccbf195607846534a3b8aba154c3af49af8c5a26ba348c233026a06dc83280a28bbf1ca49cd41b3804a125c20487290bbe35dc2f281b30d2235ea0d9c5df1aee00946b684090e5215742a9872503661a1c34686a51afe34dc4ebc6090d0a099425841b38366270e204802523f106ce4e1863b0bbe35dc2f280251ada125c39483770e4e0d940d286090ba200340dd81b3190a090c23c86b9137d06ce2ef8d770bca069439387290c12174400681bd0376099c688883b004a125c1bb854b1a4234dc0ef8c511a7641940d949c3804a20ae20487e38aba3b122efc0251ada125c0da85fb138632cc02287e31056177c69b8235236235ea11ac7290bd608d432f45df836a07dc0fc86a91aaa31441eb85df0c41270e30e802508121f7c62881e71a22099c8fc47df80660dd60258374808b01148bb478f81a234da3afc26709611b8630491f88d5f43ac8fc4135846604d2014c0290f1d1a4632c86b323f10b7e23a847719aa114c63a41d18c5a3522021c5ef05c20b7c98286f0804b06d4012804303a235746d881fb03ca07dc62d8d1b1a7e18643c591a1232236a46d58d45197518f635d86408c0718642ebc1e31a3d16ce2ef85fb21b5010e01280431b4a36c42fd87131b5e35cc6d285d9036a36d42d98cd30bba202441386210d361a9c6d4878b1a7d16ce1b885eb0e5636a2207c03307e70b740a483f1a6de0452134c1b50c41018e2ec86d10c42209c40485d707e60fbc2d98c62804b09a43438603008606d46d28d730bb2009466e90db082100966b982690d0e010c6d2863d081e316c01285d9036a07e40318d3f07e21e2c35d88091b5236ac4138c3c80c715742a9854b0ab2079c0fc8d1b1a7e42c43c585b51b523484031463d8de6010c39045ff83ee3572207c0331ae6176430181b50a9615641eb850b1b5e1884413882510121f7c522841119a6337416e863c84d3010c1348da486f30de468f42699b6a09a46d58603036a12ac37087e10fc6202441585ff081e1a9c31085d50d5d103e25586e10fc220242ff87e31056180c0da840f0c421a6c3138d468bff06d439484530bd61e2c32c869108d21a9c63f85ff1a6d1b860da9177008a32ea357ccc11af601142ec91c88d2306d4394872508a617ac32c90a509a2305c3a78c128c831ca4392826325ed189e3c58da88c03318c3c58c48881f17642ea8bbe84d31024021826903a10dc601e920c84d31bcc0da87251b6a1ce43488c1708ae1c641eb872083a33694021c37104d2010c0e885e50e521c9c0d2862d0c4e174469f8553081215643798529081e146466e81df03ea346c8a38d5c881f0a544eb41d180860dc413485e50e521c9c0d286270ba220ec006938103a21c546ae81f51a7d07466a6840f03a20cec0fa8d66881f35340ef8d2a80871d7c361878b04ea0dc413485e50c3a12ec0da87290e4e069431385d1001a06ec119840f0c02010c32086430e9a1abc41e90492496243a320cdc3192e12ac0598cc08c031c944e186431b51103e2ae85530a9615644df8da91ae6018e23d8c8c80871804021840f0fc220243a68dc70c82190c03183f11ae50dc60da822a84d3316c2f284090aba154c227878d05b612e20dac37104d218e430791e9083e48540da86e1241e316c6ae883383c6346a3c6c609244d1d7e24b855d0a96) (ReplayFast.packedGroup 6 0x9601282d7157600040d28d431a8e079c2f5863f1a11009616b8abb07ca000405b84bb092e1c9c0d281f903be36e468f85df0366186c3274001816e12ec24b8025036a069400085e5157635a401480451b1611d48fc87290e4e18242e889af137d01160128abb1ad2179405b84bb092e06d439487270e4a069422985df009232246c684771b2626bc2e8860b0c4a06e46c84029804a000455d80291a7202dc25d84970d0e1a942ef8d8a805300040128abb18aa48cc1088d690bca02dc25d8497036a1ca42ae85530e4a069411a8d211b1632242ed847500521f6c3da80450d0e1a344eb8d8c808b1ca4393830f1b1a182435c89bf0ba1000605b80250002315402280cf191101160228033016e12ec24b854b0d2101160128d891a72189c05b84bb23f202dc25d8a3a800302dc25d8497034a0004031804518c617ac11a863f176902e60f08c44808b0f9405b84bb092e0d942a581a5006601440fb821b0172325c1348cc1008a03146a3404583ee09bc10d80b9192e0c440d287270e520f946e186130ba217bc6e285d900a200cc05b84bb092e06d489581350466348c0db80a301ce0aec07f804505bd0c4601980b70976125c2a586a90d22351a05cc1f70436370c05b84ad0172330210dc3e5016e12ec24b87290e4e06942f582350c7e1744309821a84df0f943948727034a35ec6bf85eb0c2617420fbc0b70976125c0fb8d7b08a608d43c78c8483ef06d42fb80b70d26176431088271012466c028803307ca12ec24b81a503ee114c2f582350c7e1d7a0fbc3650a96325c13480c31981018e00080b70976125c6dc8453046a2b4c64940018002018c6d28d73016e014425d81f7188e09bc16ed12b04c24b7a137c1f704de069431f85ef1b5d09be0d281f70c7e17bc2ac854b0a1602dc23a869d0976125c6d5803305ba13dc66983f304dd0b766238679183509be2ff8d3e83ef07dc12acd1b03c234fa10dcd2703c2352a0fbc1f7016e12ec24b80c3019e33144038c9a83ef02dc23a869d0baa0f943948727034a184c2e885ef01ce0436694872b1a5d039e2fe81e5016e06d407391c1219d039e0da802b238206d41f784f51aba103c669406380020f9405b81b50e521c9c0d28c5f18ce314430985d10bde31a40318c3501ce46c441388090bba30ec0868c4503c23124119913305ba2ee2086c05d2256099c62480c51871039e62f85fd0bf23114635805d2256453c699406388ea1a742ea919b0fb620243da88270c4216bc2fe864b188a086c02e912b1891000605b81b50002317c62885f700c631240738c3503ee466a073c0b70cc612ec24b880725bd018e05b800118a211d41ed8c5f0bee175434686630c760f9425d8497036a0ddc1b683730ab209d4300810d0d922ea461a826f04d600e469980570622453c52a804301ce31ac63482dd00c61b8c5e34001816e1a34331863b07ca12ec24b81b506ca152c0d2803300a236942ea800104ea1b2412a8475021a09bc1348c8e84df09d4331837706da09bc6238ba904a2291212ac27500a21a3433183e506ee0d941b6854b04aa09a41378c4703c23442134c07b21f201bc01080f3207d095613a863b06ee0d941218c8508f2086c5c140019b4a17dc05b868d0c6212ec24b81b51a7e000461e8825107209546598807019e321212ac667049209546238d10800309a42f78da5016e11d42fb85d5036a36bc00083ef03ef20240fb400187b617dc2ea8631036a30f441388091a0e00048dc42699b4a00cc05b868d0cc618ec1f284bb092e06d43948727034a17440dd8269046634dc3648475082e303a134c033037608442ea80b7036a09a46428479187a20a45e14269806606ec10885f70baa02dc0da8475178612dc0fbc827236102de0128d9703ee02dc13485b11b1109a62f28abb18aa113c3c686a11b1902de0fb8d97016e00941348d890d1200946ab85e5004a07d40f18d391a2645646908cb501663222134c1f7157609a41ba8d5f03c6347c55d8c4704c202ec65f43759b2e02dc55d81f70086289c6de426983ee365c55d8d4303be0dd468f41f784d2365c21f8445016e07dc34d80251b2507de01285fb088a36346ab81f703ca18f22fdc5fb088b11143bc45fb816e175401281b518aa17ec40488270c4217e431591831b2110fe6cb80b7004a10fc320868980861d8a31ecd390c7a344a320c0250fbd10fe1348d97094e36aa134cd970c3a19043c582691a66365c05b864104d21a242fb878b087e07ec6ae443f816e17540da91cd18a202dc2ea863b036a20240148c351a4217bc5bd42698fc61e2c2fb80b70d1218c42ea81b504d2209c41288091072207c021883b1056314463480290bba30d421f8c3a9077457c623482b8086202405b85d5036a079c6888d290052177463d8cc7087f08cc21f40438e4e010a40fcc4906ea4342134c0b70baa09a23f1c78b0bee02dc34485d5004a06d46b48d3918aa1f7c8e081b50052322411982892266363c16e85dd19991f7e0fd8d568f1700942228d868ec7363c3958d928d4300cc331855d0aa64de2320cd9705ae11140698c5a8c0309241278c47188917ee0128d69036a152c2ac83d71b1e1774666850b081d0b5e0128d86816f00940da82d71ad2362c2f5878b1a7217ec6c4860118aa00cc0de82bb016e363434a81f71aae0f5c16e8d8f008a)) (q (ReplayFast.packedGroup 6 0x62c481430f876e2d8a012c7370b3a00941a4818b032a0c3a256c3e507c612b45088423096310ac72044ad87ca0f8c7fe8135202d12761f383e30d6e1acc86044458b36111224bc7f31035111655983e5002a0f9c00d8675016212e2212c6c31c090dde7b08fe103aa3e9a0dfc4251346111455580e1088a10944d1837711be003400d829f037e11de25080a120fd06fe070842513460ddc46f8395088a48d466789cb0b7617344b986f10dc606fa222c4451149112600091ea888b060c48e443f8dde34521f4c10107d110961e08ece882f241462e440f8c76127a1f9c79f07df06bc10f43e987c60fa46ee431187220c421ebcd190c86216c3f98480837f25cc4c385c30b760054006829d053e25640e98941037e06bc0e18f2c86f33ce479681df1c110dde0be891c86eb0e0c956431387121dd466c4311855e0cdc173426984d24302187c8b5185224a216fd0bb0b41039e07381d113210b7626b85aa85af15542d340c785ae031c0698e8885af38b40668dd6851302d405d8dd684df37940638e6e84d3410c32d42558de21c8a11ac5ab09ae086e073822a817f02fc7df4217832a232a0fcc3b521c907de2bd85a681cf039c20f8015001a01c20d9c39322d5039e20f85c30b760f941f181b301ce454431786c303ee085c0f581f8842f06cc1f183e501ce454420f85bb0b8618bc36181f7106e1d7400a800d23d6085c21281df1f15085e1f181df1f0907e607383e507c6313c7a441f781ce0f941f18fb9084a3efa0dac01f001a0f8c1f481f90229039e0da81b301ce08d40fb821b13c907de1f283e3042e06d40d981f70d7a1adc72f8e5d0e221ce47304235846a06d40d981f70d7a1b0c72f871700ed08d61f283e3042e1d3c3ad81b5036626b410dc1f70d7a397c388913483f3142c2bf810e83ef0f941f1917e8373166c16441b18b92170c2dd85cd0362277c3a689e4836b0f8c1f2919f1cb2107c2dd85c30c5d06c63ab874f13d5039e1f183e50eba06c40d981b501ce134c1f2800d00360c342bd809f018e3a62073c3e3001a006c21280e70af215ec04f80c71d2906d61f283e30366085c26d84d307c6390c2e485bb001a006c186857b0cb2027c72d8dd508f602d44df8de10d1612ac72e41b387ca0f8c0d98e431c9a108472941b387ca0f8c0d98429085e3ffa0d9c3e507c6400c212901483630f941f1883718b104d62188e4a821b0e4428a410b8aea4aac62940e78b2641e2068ce111ec903163168070817f3f5428c8f0c8173061c0c08a02816f396470181ed1c51018e1ca92c480bb017406980c11bc1017676380bb1c5101266cc9248808b0e3432285690e6500a6286929d0a1d009664f8b64800300946cb800123d200a42f8804125e100a600080290be20dc42a585590a1e01044234029800200a4021c0410be2211a014cd5d0002010c224844b0c7200a430c804503f60172022c0010c7218642eb8c5e8053000402184490051010e00091e906ca0dcc17381050c7201d40228043009242ac03a81fb000218e430c805d83ca3112024c36506e60b9c082807500863134855861903ce3432022c00123d20d941b982e7020a01d431c8d5d18b6183c41940439abe317c30190aa804b000431c80250c2e12ec02e4025804a0114021861d000200a685591e8804b011401280010be2152c2ac83d70051011601284bb000217c41f187290e4e14c435784bb0002486436b8255008700940008043089a3692021c025017e00048f48041242a011425d855d0aa60124082804280930d941b986ef05cd01160009215214e00942f8855907ae0122021d0e300e5009603184bb0002010c0228001004a318c229884d186a0344624406380c600042f881a5016e02e462a8abb018902e602280b780c6009400085f1034a21346c58d61157618fc3f48db880c7009400080630362213463180cb192d010e36b80432431018e20484bb0e5200041f187270be21abc000863900c6011420484bb0dc2317a031cbb5008b009406b80cb1a8e114c63f40258976000431c85f10aba154c0d2804500c602dc0128c5f189203142578615017103166248c5f0c7e02e2012c001199618ec1bb836500c6090c25d8025017e000431c855d0aa612c4340804b2231009601280bf8002110479440b7800212ec31c8abb0dc1018e25d85530a96169400091e9036212ec36b921902160d941b9804314ae16b202ec61123f10116030863b0976000431c804500c61b9405b845900b9018e00084bb0dae4864021881d008a18e42f881a500c62aec05bc6090049018e03084590c7e0de2022c0610c7612ec30e804500bb00042f8855d0a9615648539215103a1274699828900930dc48b840458c3a018425d80010c72105c22c4043800217c4020854b0ab23192014c3710a1d009625d91f8800302dc25d82d70052311c02e82dd05ae2aec00080b70086069416b80290c7e174c8b480251576000403080b7036a1a740228aa91012209c0fc8d33062635342fc8620808b02dc00080d71a6d00a605b800105ae2aec014804303ce07e4684404381ae350a014c02905ae2aec00080b70976125c05f80cb197e201c6494029804a00040f381fb1a1a010c08640258002018416b8abb016e12ec22d82d71576000405b84bb092e157401282351b72079c6918c470c36017489582610ce5) (ReplayFast.packedGroup 6 0x25ac4d888d300d203ac0d381a51be237cc6f38de90e5607546f78deb0d8216aa077c0ef034e069437186a11be11a962de800b080a173c37881a7034a21f444c888f0dc614f444983ed1c923e1c0ec8f468d433b9c0ec8eea8d23002c009806e827f045c16e85c50b7a069c0058013034a18bc0399066827704ec09f81411dc904ee6f6813b1bf519b62c992468b53060c48f44f38726002c0d481a500320a7c46b91b486ab004c00e8130844b216c42f879f0faa08941aa83c880ff19b42c9857b249e056c08b800b003a173c92385a9022a218c279903f06ca0e6c03f85608cdb045c348866d11111a460cc818f118d19b60c9886e822f045c1a489f908d319b434888fe822f0c342d585bd0016004c2e78577022e1bc40aa84690e451a6e4d2874d13511a4e30f8d1c8cb3172c2de9043073619648da4691832622c2345c68b02fa1a3632288ea8d17191445b4289923e05f4470426f851209ba08bc00b003a15dc2bd81168d13250c95f89bc87c7138c1f1467f8ea21d644f3467b831e22fa339cf031e9119b60c4817d118d19ae4c983ed1319199e09691668c9f14a429586f302364aa2172c00b003a06ac0d282e505c61bbc088464b834e06ac384831a8c8324bc43c80eb116d18fe33b874a813f02340458a9c801f003c002809e8c7b165c20a89388c7310fc8538e328c630414986462b855e0ce41734627a48e1bc230bc56d0f95184e2ca87010c264b042d585470c2d09e613c90d88bcb05d476a4017964a062c4fc8be88023005c00885e48a5b164c297852d094e151c2d142c385864e72312c415256918861028091015a441a30cc347029d185e25385288c2b165416446138b321d0a308c57b249d183e33f867b0b49180e17b82f31ee50bd678882f51e091806036806b004100de03d8037001917fe3818ca88bfb139c2c2851c8bf7104428c86f6801b003482945f9801a3282003c00d000d17de006907281f3003407c45e5801a35e2104c00d04110976006825c8bbf00343a245db801a4eaa2ecc00d2671175e006866a8bab003440245d3801a496a2e8c00d19591736006864e8b93003468545c3801a19b22ddc00d213116c600691ee8213003408445af801a43ca2d2c00d0ba1008600680208aab1664648453189ce15b47da4515806a100227ad1d1063a072a229d0b900e90f968a991a4879f00046b08cfb03ae348a19bc60f256d09a600081e703e63392132c00119ee076468f4235885e08aa111c60b03a300b431741cf835e088a011c00d106a008a0dfc1bf14e2064450341bf8302061c4f740498ffa1fc2006c00d046a0f3c0df4025852e1ac2006c235037e003427a401f850e0ebc529400d8aaa08d40df802508a6410c024800d0a1608d40df826507ca14c40c58269121e23cc4918753050e0ebc332927280370ecc19b40158b0e33b2006c4530092170c00683b5053208140e88054801b007c00a800d0036073a285c3b50532422a1f2c3e51dc2114a25bc4d925b512b63a792be866f0cdc902445388a60f9224ec1fb03e2382a24cd16d01cf039c0f481ed03aa3df2073c0e703ae3db223bc62d0e4111a6227807088a7142c11a81bf0a2a114c234874f04d111a611a81bf0a2a333c2dd85cd0de2169400681bb031623e448a81af0dc63d82229c00d003611da222c34325a50fa61d787cc87cf49dc02243e5846a13d40df43e38c5a1b3210dc39523ad085e21384331c7d074e0f581d503da385a0d8cf211e62077c70040e79ec6076c7d74049809208d40df4049833e01240e980e70361074e0d886790a2a06c427a8ccf009216ec1f280150b9a006c058918720ca086c378930683a30cf48424049879e01240d886bb09ea0d0c03b419d9e763d6c0f08f2e809301240d886bb033a067c5558445135a161c4b384bb0ad2085c1f4899b036b49dc66c419d809206c40e884450cc6074c0ce8897115e159c2c383a5036a1cfa0e9c04903621aec22286630ad2066c44688af0b0e06d439f83ab041e221a0dac88107120f8c432885519b21cc444e86df036a1442024c1b109b206c422281d30d761adc1f28015001a0f8c038867900921d3c140895e83a306c426a81b1088a114c0e8874f0b5d074e3a789b483a306c4222845308d207441f383e3093a430435a839507a2018c55580150b86074c1f2800d07c601bc2568455112225f497d895088a707440d883e707c6145424e8581096e430424c86b51f96409c0f684531e9912de26a81b083a30f9c1f184bb096e43040e845af832a23a20e8c4bb0362132c0ca81d1119d12de2cf81b10caa18ec2228269096e219442a85690e660e342d2c18b11dd12de2c381b10cc6492c39f83af0cf223ca08cc119249511a63a7875b135909962c38589125106c611a850b0362142c11a81bf04ca09a60c5892884cb170c2e4850b0d0a08d40df8555043609941e7826908d216ec32c84bb0b0e062c49182950c8614dc7e7829911dd0f3e0cf84b684cb17242e1850b0d0a155410d826908d208d40df819f09ea12dc1f2801b076a0e541a483cf210a09948c38d5084d308d40df85a5046a06fc0c585c90b760f9c1f18269121d1696268818b121d07e614c81f88aab08d428a81be8a63133c26289be8a2b06540c588b48a1f0e541e7450b846a06fc012c02509eb062c0cd8876804b067c012830f096f))))) (q (q (q (ReplayFast.packedGroup 6 0x172c14c865b0cf6180c1bb81a720fa031c34683ce8cf7180c1e9818b043a0382301c3770cf60ecc1db83b50cfe03840c58603124919fe1bb85cf0b7a172c2e283b505560edc1d9867b079619fc3428603834e23ec30188f08d0b1a1405586651dc51a160d581a500fe0b8c0be8183117a03fc43d467f834e2624492895d0156070c76043778b9617142de81a70b9e06ac0d2874d0eae038410e83d307660edc1da8989124a19fc15580ab00fe0b8c0e18ebd065e0ddc07f88aa843b0d1403f40c7834e002c0098d2f043a07640638c6c8c83172c2e281a7034a1cdc34286650c8241f46b18d2503ae33f2320c6c91aca075c69341b18eb61d3c4d440ef834e06940d8864101dd1d762ef875c807b332c01e85108dfb13a42cb84190df91d762bf810920a11d168b48fc08e874a6c56387428e6700d43994739895209b2399c051088201c2392c6492485083638e820d0e45177614d907a882310448a285dc8def336453f4241848247a424d46e58a0e0d0438186690cde177c38e416782ce45222ecc33b0bb1190613a8640826b10b409a40158ea60052370c57725d5199e1a086668c7f0ef431f40118012004236bc58f1841005e00b8ab08d93000467f4353800230fa10ec0011a0501163ab80448427087410942bf87160afa0e0c35303811ade13e8db68d5f0e9c69a45c9877217222ecc3b90bb103e61cc80f88413175c10446a5871a33e22e9c33b0ba51a861a0938a8d23165c8ad4271876e09c2344c2051a6110fe7198ccb087d0c8e0d581a7064519661408689034e06a413a86590d220d741c9839b252e1a82348c2750d4a1abc34892570d6b21ec0c188f08d231a44667927512aa16f42e7894b0de21b8c07546afa2420db413a86a50d5328fc03f46a5a36a19540d481a523a91966140868904ea19642349257052a256a350c26b129d1a6e0d481ab0e4a0edc1bd469180c613ca0fac1f50016004c13a806f0c8107d60d3800b002606940ee81e903ea01bc6fe468984ea0274256467f92b61d344ae467b8b9617141db89f687d319fc34d41ed87d221ea08bc1a7022e07b47ba81db1fb507b60ea81ed1f3d19060d381a5036207540f58e0e8c0719940e18fa48497069c0d4824a8beb17d42fbc195031622c22d4c587003d14b60d381a51cee39ec0eb8e82895b0a4c145893287d323c408e894c86f316a44534377924a05f4472436d86da23fc0cf891886db062c0c4899e86d70d048c5424b877a092a1b1c74f19610d560d581a5072e0b8a191c32306820c6a195c591002600743a1812f0a590c062e585c50b7a173c2bb925f2276138c2fb42ff92a602ac48542d78a9a0b5a17ac1a706760d5418f42cd83b63112135c3c108d1093e7a181d51f05092e33b826a8433161c39f41e1834e06a494b4141929e069c009801911fe02c40558eae827f04fc0a082f51e15050617f86031ec504fe7d886031e21027693a809c821f069c0d28f3b06c63eca04ec10f013a0ed41db839d00fe078409f8947125e23ac495893d07120ab40ac858f0ad21d3c0e187310432214c82487c304961cfa09fc1e1013a0ed41db814112ee04fc4ae4141871a078403f810f013a0ed4127894b12ae0ab40d78329211a0502127c1e100fe070c09f896f0e9e09dc10cc1a71ee9078603f809d076a0ecc1db81a5126226244b0894d130609dc0d7874f1e7505062b4874f20dd04fe0d381a504ee070c0d78f1e821f05040878569013a0ed41d983b7073a069c0d288eb11ea249447d88f1071a1b8c2c3874f055a080c488813f03c2214c2568733121618ec127873f10ca4e8468082191a9d093e33192ec83c341243e1873f1a9e093c696413f91e2249447585cb0b8a16f432d8685123e04fc33286451b8105060c5810e827f0ab41c6839d06da0dac10193a107d21f0c432885319621a2461b89d2821f01fc04e83b507660e7449e89191306255c4b786e3138e0ab40ac93a10f72043c46d8ccf1142047419581c30601043e0bd8aab1141027604e836507a9027604e8aab0d2103ae0d381a506ed027604e83d500ee0e541c8810f034e069407587171b9e37fa087c10f1556190439581a7034a050443e92f9059a0de2087c00b003a2aac03f810f03c204fa1bcce0b03be3cba0f0c1a50e563ba410c8ef08283078410c81411c1507860a08e30833b069c0d2912481d70de40758f7103b238ba09fc8b7127a064443c4117834e06940ce40ef9c4207647b140c7869201ba04ec2eb20fa0e540058019013a069c0d280ef022e031c7448f371ede033c05a8fc91d9604fc0ed8fd8827f002c2279152822f41f41ca800b003202742e585bd0cb6304408b80cf09aa002c00c809d1cd6172c2de865b0b9617142de85cf0556069c7b481a51e9a06a413586b303b63f1a08bc4d50b9617142de81a70352173c735811704d60aaa08bc1a71cf6069473b86b303b63a1a077c2eb20fa0e441ca807f0016006404e85cb0b7a033406c81170cb6304426a80ef0d663a6c0d381e11cfd03be06c81a7019a39fc0d4826b01de3a7a08bc0c101b2033474e8e6f0956069c0668e81035209ac75380ef849e255c0ca88bc81d707ac0ea8e1c80ff16f4005801d0b9e045c03f866d0de20454348813f225a1a9492a80eb01de19ea075c07f0016007408b866d022a49542de85cf0de21a4409f912d0d4a) (q (ReplayFast.packedGroup 6 0xe6c0b841d3840a09ca0d8c367210106ae41e883f2092215498841a98b26134c8bd41a78c6618d20d2c60b005a4792005c00b0eb9067600586e4806f002c01b41418016180209fc00b0c1d0036005800c8263002c2fc40078016001a08ec00b102903e600580f8822f002c104411180160972087c00b0bbd042600585da81df002c2ec40eb8016175a068c00b0ba9031e00585d2818b002c2e840a58016173204ec00b0b91023e00585c280ff002c2dd4073801616c2010c00b0211007600585a48033002c01040138c5a1012005c0c500322aac005801300de031400c809d072646d431d82eb0d3601cc04782890b9617142de85cf003a0aac1da81e0803b01fc00c80c5013a0e4c8da863b05d61a6c039808f05120f44062809d034a069c05281f9072646d400e824d0d690076009801d025e069c06381d303d61acc6fb8e1b04a207b2063c1a7034a034c6fe408f8032087404740a596d2077c0f58eb0811f031403b801880ff031400c807700320d2406281a70016004c0d2825b00e6031400c809d072646d431d82eb0d3601fc10e828880ff031400c809d072646d421285cb0b8a16f40d3800b003a173c35986bd0a1613cc15591cf0966463c8aa91a90e2e49d48de40738cb211a200cc1a7034a0064039807f011e07740f48f2e811f069c0d2824e80ff0064039836d078e03140d481a5095a0a544d281f500fe28fc82283970caa4752039c01900e602940478658814b01fc052833b12f20aec2fb83470032004c00e88ff025e04740d3800b0026069403780651bee07546fa40a580320f1c32c408f818a092c0d8407380320a4c8318019811e01cc00c846901d61c04191807f068e0caa00cc0a500320fa423440a5811e0d1c234807f036100660478019018a069c00981a5014a37fc08b9163225a06c2052c08f00e6006406281a70016004c00e81a50e2e18b48b192f9036216442708301022215ec94c408f80e6006406285bd034e002c0d2810f093202940d883e90b22138431684030bea03440778131011e192c1ae8611018d04c603f83cf020a19ac4cb40a5818a069c0d28499021e01cc2e285bd181a0bfc16e862e80e701cc0528469068e01fc07540a580e604e400e8013014a04dc06281a7034a1264087813f0b8a173c38e870f212604c41e2814112f104c60628fac80e7029400c80c5034e002c00981a50262043c24c808f01de01cc316819d05fd023e172808f12f104c600c80c50b8a16f40d3800b002600740d2846901d606748b18dff0c5e336c0989136833b002c00e92eb0dc204c62bd811081d7006406281a7002606940d882ff226a1c546ff8cf322c5029600c80c5034e004c00e81a505de0c8c0528131033a01fc0d88f75022e043c97c8f130e2e1c548b1844701d63f8c20f8fc30c0a1b442fd419d818a069c0d2833b05ea126497487112445029619180c5034e06941a0810f09320fa431685f50339023e1978888803311a418f801905fe06c41918013003a303409b4019863e004c00e807f00320d1c645401980fe0c7c23480c5034e004c00e81ab034a126417182e906aa0d741cc8711063609ac91583e9003213842c88136803303140058019014a023c296431f863e06940d380c51bfe1264005801306da16cc03f431f818a069c0d28eed1e663dac78681d903ae38a47d685f50e2e107c22684471fa63ee47df84110e2a3f5209fc0c5034e1c4418f813f110625e41e7875b130517de444834712c517d6005801300e111a60628fd687770ebc742424b84960bfa191c3bb0645109606281a9034a459404e43f5a5a20fd47ce81d91cc90fd60f981db1c310f3e03f8a3f04d50c8e864870306450a2614485cb0b8a16f42e789e10e9a277a17fc5cb0b8a16f42e782ff254a267a1e5c3f51f063d0c0ec8e3c86f3075c7cf43779fea3e0c0ed8f42811f24cc463808f13250bfe3ad875713490b961968335110506c60d8934a85131d5c3a789e6818f0b9403f40c58512031c1bb80c7018a24940c5818313c21aa445540c78bea0bfc458818f10e601fc0638289034e002c00981a5068644b42d5807108490bfe0638289053a0bfc2fb85f50b9e16f42e585c505560a7c0d381a5030605f4055886f116e01fc1c8923506f2230c0e18eb085ff22f40be88f0818b031c144829d018a23c40c5927912ad031606382890b9e16f42e585c5053e0314475818b030636ec3548878818b0f3c1448395018e0a740d3800b0026499447d81c3018a02ec061927912321d3c70f88571f2201c426882fe818b0a241ca815b018e173c2de85cb053a171415581a7034a3ac465380c520fa0f2c75e43cf85120e5406385cf0b7a172c14e85c50556069c0d2818b030602ac93283791d62070c4c186a911050de606382890b9e16f42e5829d0b8a0aac0d780c506f208741a2896e818b069c005801303e207bc0eb8ebf018a376a1bcc1a7034a3af442081c30d8616ac4c141b58ad206d2144c36d1212031e0638289018e0f3c4ed86a906f10f3e0c5891e86ef056c1ca869a818f031c23480c706da01fc51f9120818f16f42e580c70726196c1ca8391079a069c0d283770d163fe21bbc75700fe0382063c3cf0c0619fc83e83770cf61a6c4788925018e190233fc2eb02b619ec321890b0a7a17d21e7c67b0b9616f414c865b079e1a346d343cf8b7a) (ReplayFast.packedGroup 6 0x9740c582d3199e09740cf890085a70b4c489825d05a612840b688f70b0a09ac12686e30b3e36b41ed83dd05d236546c1843d1add0ba61ed905d1add0b4e0c5825c85132664126896484bb006c12e891b02b20a244e4824d094225c2144c01b199e06244d0426b8ada0c8a12ec01b0b1a246a127c189123509361ed83e107be15b4371824c843b006c1ed83e107ba0e546679065246a40fc4e48971130a03a41c486e3055a08743fc87ff10021db428e851b05ee0b4a125c3db07c20f7c2b282fe82f7006c0bd88a310e215a412588850036228c2c283e107ba093c28e812310e9093e1f083df10061f2c0ac887484972ba4445801b033e228a0bfc5a1092e11fa0bdc19b02ef006c0c1891a82af15c44dd410b840607d2076c56507b60f8427e80e90e9e13ec8bc85a0803703b400d83c702fe093c08588e70af620c48d4808501d20db4024c3db07c20f7c024410b82fe121c2ca80ed078e0f742d592830b4e15e498584ab0e7623444718ed91b060ba40bb88b281db055c00d810b13b203b4127856f07b60f84135817a81db05fc127810b01da03c444f8bdd12d905ee0ab810b02fe006c4ec82dd13660f1c1ed83dd0fce10d4985861f13a9055e00d817b0b1a092c12e8157023e22b20abc17f003605ec125858d04ba048c4c583b30236093c2b78157067a48d41af835506390976127856f02ae0a22125c58d049e15bc0ab817f06aa18520bdc24f0ade006c1e3817f07b60f841ee83df02f6249c30a86f30a7a4c2c48689210c8611f417a87ed0dc6200447b852117ba048443a417b8036249c2ff88fc803705fc12783db07c209742c5824b02ae15bc1e287f900360c6c27d84f90dea03a407886df11fa0c4447b401b85ba08ac125825d0b16093c2b7815702f60f143fc87e502c20f1c0bf83db07c20f7421b82eb063613ec030811b02461bcc074801b0692052a125c53d063e09742c5824f082223442bd83e9121a092c44a4411863e05fc12783db07c210440ac841f0fe21ff4459857b235203a427d441f878e05fc1ed83df08fe021441888b288230c7c12e858b078e05fc1ed83df078a0ba43f6847d08fe18ec32480851062238c45c839306570a7c8f38438863f158c186425d849e042c12e88d9065610442b5831e8823042c0bf891702b220c404283c707b60f841ef88110fe611fc18fc53d1371097618f824f0ade0f1c085853d04ba26e218fc10b063d0fa60bf824f07b60f841ee91a9072a03a491a84fb0ff220041e2851b02b21bd447e401b82fe093c438888501e2006c43f43558de60c6a0bfc17f12020d541e3c4bb0b550d560ac810b02fe26741e389ab0b160d54445824f05ba263c1ed83e107ba0f7c29e89950ad61f2c17583c50fce046c09187f9086e25ec27d806106824bd21e3c17f078e0f3e0ac8900878f05fc480824f0ada042c0bf899d0b1a0a2409185ff12f50f161f083df0b16202a1aac17f1202093c085817f04962672127c24f02fe0d52127c66d049d0db629e89c086370f841ee831a849f093c4e789f911aa121c2ca8157021627141e285ab155612ec2d386bb0af227344db836d05d10f1644d810b049e273c4fc88d50aea055c4e285ff13020484144836d8b1a244a1aac66d1331093e4fc824f0cda235219dc57105110cae085858b063f163c48b424f8216093c2c1858b248e2712127c31f065616ac1a4866d12260ec419d874d049d0cee0ab83e107be15d43e5880d10ca21747fd873c865719b444d817b12250c7e0bf832a85d7162c14440498ad611fc02484fa85d30f6c1f083df0ae20c7a12ec3db07c20f7c0ab808b04b9093e26d89cc821716440fb817f06760d5429e82dd049e05f448482eb0e9a042a127c3550a7a093c16e83db07be233446884c11212238c321847d0fe6216c3a682e90e5a0e2436f88c1068a08321aac17f067609c4473817d124d0cee464832b82fa240218fc64324990bae0be892085130f841ee8288830b117c8fa84e902be057403f812b08364a1a03fc07f00320ff4286417f82fe14f40c4890c82ff05fc94182eb12120cea0bfc17f05d60c7c66d8921030a22a218fc17f0aee0bac18f8577065643fc84d808507b61d441b688ed06aa1c921b6c57107b60f841ef81590b1e20443f9847f06ab12ec053433b8326238a191c3db07c2336437190e082ff0c8c175833b139a24842c7835502fe238a1aac3db0ad60f841ef815910161fe427d80e909f215ec67a86e312e90cee93c832b8312064c45943238646064c47343238af60bac18fd13713d10c6e0f5921c860310041ff800524750bfe8ff84fa85eb0f6c1f083df0ad611f402484f882170f6c1ef8907121a22cc25f810a85e315ec1cd9041006e40fa175c3830ae21d64174c3db07be131c32192ab1a310b9614290d88557151c95a428983d6200c28e426b8ff613ea12ed21108fd092e2c6815907c20f7c30b824a84b710543ec92da8497200c125425185e21f12127c5750ae22342085c6430215093692c854284970f841ee811f0a39087627f85350a0508267fa8e6703c63e7a01cc20506be0ad411f85dd007200620fcc6f714e907d61d381c30502095a005c6fd0afe056c00541ed8dfa165c2bf815b09d214a4005c41b1b6a47d42328467001507ae1ef83e10f95078631684df08b5077e58d818b17ad077602b906083ab))) (q (q (ReplayFast.packedGroup 6 0x2a942438663076e17fc81d8aad07260ab46ce8a9680370c6c18f835921260df429e83bb00361d4493c819315b50eee0c98435096644dc2bd83ba896706245ab4435877606242bd92eb07062d143498b3a86fb301429e8b2f06fa1d34601927908690df6597837d086b05f455c437d8af644dc51f8bbb071215ec5f98c031a3a4bac30f8bee86b30d64484831e86b30d641be819307770624540437d86b22ae40be8b2e86b30df41ac801b18061d34602435986fa0c7c18d8a3f06b210d40c4853d077510d629e843486b328fc2bd904303aa021421a818906b110d65cd8c03177630145f9866520510df6941831f863e12cc27983c106fa0c6c1ca843501c20c7e0c58195150213ec27983c103160df418d8395063e4bfc21a856916ae0fcc26783e715dd0c7e031831e89f713cc0ca818b06360c3c54044f3888e13cc0c48b5489e7067c22344e1873635f21f9c34921090df622383f306fa12ce56b817d16a912b6894884286fb2eb418d8b55095a2e2c1c68b8b04060e541a48b6324ca0d9c5f3935903860df45e544ad863611fe77080e087e70fcc0ca818b15010fce0c5847f07e5125e125909487e70c6c667830f16062bbc5a68b59071a080c3a783bb212a12840428b1319b20fcc42d447f86362c0c8218b45061e2d642348ee116ad11a63a784c50c8616a2233c01521123362223cc0103162cba21ec29d155510de1ca843586924dca212cc1d0c922e3220fc7a703e910460e685c10b6a1bc498143f9955a0ca4552423183f64d5a114c22904620dea1edc3db011a022c54b43db96fe022456443bb96062d1442b8aee86db03fc0a7434d8c8619145bf431b86da0c6c0c48a1686471c9c856401b8ea21d6461740038036000a18dc31b06da292c191834d24c6299c50b83bb07b6410c3228a22869b0c8c1b68a4b07f2018c1a643f986da29741918a4b0636299c321834d07b70ed41ca883124aa4b1c92b926507aa021407483451446290413a8a35146d0eee0be89fe86470db418d8a2d06460d364ff817d142d0c8e50b9283015629a42c7832324f2299a191c74d050e19941a683bb14ba080c191436d86da0f6a1f4cb570e9a2d621f0c29d076a081416984db0cf21b34311805485a70e4c16943df8c864b921edc18f07b50f762b686e327390f6e0c18a80879f19941a6c643098e0a1c86186ad069e0d3482a43c784f6080c35243c58dd21bb4075436d93f20c6a1accb5916ae2d14581874d0ae248ba1aad1cf09da03420f0c3f703c10d4614d86888677119c979432b8eb6300a181c2ad06050c8e8218a22863f1d3c3ab8c2e863b0a045cd431b863629940c18b548637062c0cd8a1686230edc53d42ff81d2343a17bc1af06523d0a01cc0a500710bd6316906085d744d433a86f90dfe029408b86290d8900f60db9221007903ee07d909685d30a641a290f085a70a7c1e840498bda0ffa00dc049032a006a144c30503ca0c2a135c10f0e3618a487a801c8037006c024817d123506162be818484bb105422f84d11bc5096e60680e0849f04a4125424d8cf20382125c093012e006205ece411da602f47db421d88364ad20f5d0df0a0105fe0a0815482ef1cf439f86f30cc6096a0abd3ad08a20fe407540ed84060eea024c157009203b40cd8177031621d20bbc74f0b0e062c2b483db07be067c4808ccf122609ac47b84a120fe243404284c502fd03b600d80ed02ae012400d81771146246c2c78159199e27241ed83e107be15b430b824d10161e0c1a180ff094241fc3f689bb010a11fc0a780c302361b5a0bdcdb5186d01260ab8049003605ec0f5821d13a209c44d0421d843a2674187889f030e245a10ec271043a30344d3421d84e215a41f083df0eae24040ac85891016205c42985a1008a130c49a9043132907ae00d819f049d05ee00d89e30316249a0b4c66f0aa9055e00d88dd031622ca024c0491166012400d818b11b901260bd825d009205a40ab819f132a13141e7858503d620642d0818b05d105a6024801b01db268400d824e809301240ab801b07b60f7c27e808501da26ec0b4847f090a131c32489dd127e4c2c14f89e30436162c48d898502b2048c19d41698036333c4e483db07c21fc43fe84f90dbe1b8c90b897081db012427e8ccf02ae03b40ab8169031624320b4c58509fa02141ed83e107be131423f87ed0fe2202c3fe815909f21b7c371921711ed03b62c2808507b60f841ef824a8093055c1ed83e107be03a408080ff051203b40428169043a1614024824b936e131423f87ed101605644894049843a16141ca815707b60f841ee84fb04961fe43fd835106b2200440c88230bfa012419185a1098a25a2024c3db02ae0f8427d87ff0eda167c91a804912fe25a417b8ac0843b006c4e489bb0092131c4ee821d2616162c4f1428981fe040400d8289123605642c6824c8513040407f82d301d2055c2c2828905d6067c4cc42eb8b0a0f6c1f084fb0ff6206417484c50b410ba63ad890085a7006c4dd8995136e0b4c4b440ed820203a400d80ed137626dc2c2824b02b22432076c39501fe0404074815700360f6c1f080ed139225c427d86e30ffa21640708cd7273a24fc31d832a81db0404262818b0b0a244c07682e882af006c2b4815685d30c3c49342d38eb609aa126c01b139209344b8428982b20634144425d82f6) (ReplayFast.packedGroup 6 0xdf63ad837c8a670e9c29945bf8316066c5094533838614ca2dec45d0b3d16ee2ce8a6a8b67159c40787f51e3516c60cd905a830327cc0c08a0a8b5f062c50345a9831628722d2c4af01d508f61cd823c810716bc04143cf8e9a0f3a1efc57107bd160e3ac85828a430e6c290459f82b64ea21b6c34306d912463a984908b331a1c99a431187220c42112c38104490e861d083a507462c222c1c643276105960b290c484f30e0413c456f8c862e4a2adc6dd0dda0072011c205004515661b5884880ef0ae403b45358e524d1224ad0a7092a08fa11ecc73013608f2296c1270c490ade24e8e66838f3acc76481db1d7500e67648e2b01663a1a011c1c70072008c1bd4039856e072401c4521a21e037a28dc03500621432285c04d00a24a1a097d141001e04ba121d383048514267d68fcd03ca3daa097d393025d120e980906d14b5101e2418fd286f311441bc845883a31c140e84379806a101a1bbc37704630de40f281f11e5d082610482311c7a079c7c1437986f23d6a281c5b523850cee2ad833a89ff170431744fb8b2e18b426c84150d9a1b3c9d68671014913ce3a78b0884ab1b4c12a43719df2394c09e8f1680a74464029834c847b08f4279837089ef30c4836811489e7090c2f5823c8677156436d837a8107006406f8082840f081c19d44e5a11a4e7226ec75b0e9e1d5c60544b388ce0342258c0eb08320902257c6ed0c521c8a24fc623022d124626785a889073bb427b8fb88483117c26a84ae82af13542cb84150c5a055c12e409981320902233c15d2661118e1538c18887b0a5c1428b06886b190c14386ac884b133c2628bf687f3105442243e387c62de21f8c54723f50f8e94e90b28043118c0104231846208221edca11026a12c47fe42458002091218ec415243d07e65a092b4824f04ac09340df8122037a02ac12b0a5601440a6400b8b3a002c2d68747032a062c02a8ee1150a1d4c1388a8680ab167400587470b5a06540c58ee1150a133c1388a8706924214539801510d6203c43288550b0e11a453e8055030a431453f418589d215f464c405583f236d42cb8184801701540059257190d015618e800b24ae067c0c5831f00aa0df63a78b34863b002c1f9831c869b106c297431d833e062c005831d17462cd20eec4bd2189015614d82050b320ef433b863f0e1a1c2c02a4127824e0062005c1dd00160d341be83bb8b3a1d5c535437d8366066c0c583598e9e28721a6c1dd00163b840c5827105ab1d3c3ab8b5e8163049c079814e801707740cd818b00160c6c50490430316066c509859d04e228742348a6b053e49d203bc5af06f5002e0c5819b03ba02c45048a0b0336062c8218a1304e228742cb84c5075e161c2ce846914d60a7c1698167141a01dc50a82ad064a13a4005864e816307747708ccf04e2062c82180b115fe2d245a58b0f08ce2d0a058c1dd1dc2333c138818b01622d4c5a88469160102c60ee8271098a062c0588af702ce2c22058c56901610a2600c8141158902c626281dd1dc20d24138818b2086167416a8b1916be0e2466c82870c86214c42d8d1d05b21edc3f9866305120214048848308ba4d8c5c780b0851307747708ccf04e2410c2ce84fd03aa151c2a49363069a1394254913f108a4ad43798b2702360e9c1568288869b4b6c115848925cd0b56262818b0b0e11a40da8b1683bb07740c5819f05aa0c7e3ab8b3285ab1d3c6068b3483bb321c27081dd0316067c5858c87063a2cd42cc90431656159c262839b02de2cb457d859d07123364371885910b61ec43f98c0d1666190c14390c32522198c30e870d03be0ab42cc904307361c043a5836905aa40fc0b585470a9214a463b84a926c50b56675838909c203a493082d5064a06b438f831f010a0244241801908ba2e3c964431f873605bc82186d904890c760c59043033e2cac1cd816f165a0c6c58584c502cd0c6e27081dda0ca03d483f854701220064095821c82cf161c0da4165a176005207dc03107e1037e04a8018813b13b407d401b803609d418d8aab003609d40b2809d01be164c26d8679226e0f8c64e86cd03ba442a0b2c31b00362dbc27941618dfe44d433a86f9014a1b1a06fc01b0526006c14a8c02813b006c149831d00370c6c00d837d087a006c1be8359063e0d341ed8579076a058418d85ab06922aac81d85a709ba4a041af83610a9e15441f4922102ca4a3c248939102a6055406f8167026e1bac373809d0b7e118431782631c09059636f838f0aea0c6c1fc84250a1a127c074863b0e6a21743be816502fa0eea212c3fd0a1242f21fcd2cf093e41748ce803502a90fa638e82230e450f6e00d837d076a4a2418d434d80360df41ac816106360d2484280a307b6197484983e9069a10921f4cea902fa0fa21bec37d0a7a0c7a1ddc08915dd0df618f890900360c7c2d584bb06b20df421a83bb0e9a0fe221ac17d16ad0fe61c783bb02fa2c0c95d8b44877705f45ac437d86360edc2ca8bdd2076491c1c9817d168a2d34589877f15dd0d6618f853d063e006c1ac83b506360d245559085053a2d8c9408a9701460f6c32e8ad9159219247548e8d0e9a0fe42ff8ada86b30c7c29e831f0636006c1ac89f915422b6c5648a8101560eec3a6837c87770f3c1bec90915b10d669418bdd15422a941c48a8102b20eb4055928317ba)) (q (ReplayFast.packedGroup 6 0x171c53e416584e2002c1a184a1030a08c40b2401d8c461ae435f8461003905962db82d504ba08ac0ca816484bb002c31e825d0152198c0ca8a8714e2161c13d80ec82cb13245438a7f0b0e0592118c4af030a1b742cb84d502ae1694075906d26260904202841900e6126a0ddc169072216c42ce85d1068a09c4302927524ca0a7c2d6832b212a1d3c2e8859d0b5a42bc0dd80750b2e135422f884918ee1ae410441bb8c5a12bc7f88849037608c2307c6cb0d9a188c03946058ba2167400585ad14d612b484a808504f9064650d8191150912b60cd8a0684fb080c13e84ad00890cae0cd8a1c82d3006c901832b0b62067c0b486050c17062c1be46058bee062c28e45f7833e15560c58b2a8a3b002c6cf44dd840609dc3d941698dba1c040b485550cd2156c00e86290e310cae2fb875706561b7490184dc863f1d6c18f44dd8ba20d1c26e85550a3a32522fbc5f70035180e42b8af28bf3062c59945f7833e16c40c5800b15ce321c92084a11c4d16c62d8818b15ed16c62d8818b0bd20c4458484f30a7e128407f84fd15fe021426285c71dc2002c2b58b0716062be432183630b6621aa2f4c18b0bcf067c57d45a589aa0d1c36e85a523b5171e1c887768b070d1c2bec169192a1554334855a8ae715a402284c924ed15ae832854b01fe056c1a1839107660abc10d822923a514fe0c5819514e5061e0c3819114e514861e5923904110f9e26783e68a3b1bb409f43d783860f5a248c645092113ee26784c514c1131e0179122865b09fc19681b2858f3bbc16382cb1e6e4b347ee42ed85da423a10ac2ad070a1f4410a87af272d103e15683a7270d01fe2be807e842b1f3c3e887c310aa08521c3d31904410e061c3820320e206bc322926a8587048c99f8748857b0e2442a82c283cf080c32281e6842711741f5840e83cf079c15e82130701079e59482c126820882004c009000a04da0edc1db03ce07c40eb8f9c83cf3d640f28f2a83b73fcc7a081db1efd078e0f381e303ca07ec70c41e39f3a078c73241f3898e07cc0f781f11cc907ce71d81f31fe5131e7a08f5903f6381a0f3cff31c76079c7bf44bfa4a6394a01fc03f0805120e72d902b03ce3e52232c1af15e10f8657881af16290f7e8c98f4c86df179c2e3865e856b162c1b740f7856a03dc94a43d79eea2b1c7f1417582ea3ad21d2c34110950e0613e8c1485f32ec40e18bea85eb499c4344279870209e212fc7f526a507b619c80c683670e944104119865a2c8a063c2af26b902f625f91ac803f06cc0638909017a097c05e90bf003e1d3432183cf05f2495c1eb8572803f02f400f8271023102f62bd924f003f007c66d80bd07be097a05ec01f09b644dc05e829d07c2119433c80af22160bd436640bd803e44dc26d927903da131c1c9829f08720da48969275045617a4241807509820fb405e44c789b607b405185f9225a08ac26083ed1d2610041ff800520da16d420e918687bf49e400fc01f13f2097e4fd817d1425007e336801f13f242fa00fc01b04be162c4fc86430e9a0be492b84c70ae6007c1ebc17d13e1097e00d89f90232165457e83110c8607b42b5909304be27b44f889f307ae16341d680ab0dc64abc9ce425f8ad605f4505808b0dc64e74430825e87af27b409189f485f3197405185f91d5107b650a817d13f90466502817d1439031e0638909036503e697092be818f06cc17c84fb148e14745078a51223e43ec2bd839b20820254042859325d608ac2fb85710c860f3c51480c7149233448878521146603441c4938d0232214c42d866320921fcc65b83df0de611740f684b9003632f402d8cb1210628f2063d041010a15ec26386430122056c1f691c507ae1fb41c49049146632dc92580c701f21bcc3318a3d015e1bd400d92c908361f6228ed28321f513ee27d911f0312131c87d857b25d608ac2c99041010a491c1c1875907ae0fb450a427984f249ba17cc1b3223e0be452384fb8312284a17cd0fb0af6197432182f9143e283c14884fb0bee493c2ff801b147a04cc0919093054a3c3a27dc291011a131c1c68a0f21f615ec95f87c91a3a1c94429885b21264bac82488010ee61fcc528822b07be163c65b91c50862108c29f86f31492036c0f681750a3a006a17cc6430ae20e0c3ac82970b06216c3cf8189140e4c7c0468d1d03e2089213cc94904f106ce87e80e114be28642d6839505f2289414f81b314da0b4c93a9257148628e451780ab0f5a299442484fb045601d458e42f982b21924046838d24ca4b145218a2f0752080c055827b078e48a43cc87810f4a4c2c12b8a6d05f21b5a25ac33106250f3e2b88643079e02d493844658b26136c33c8465096918061968331146117f631486530d9d17a62f490b70d9d17ee2c6801a8ae727b42b98a088bf3023404589ee8bef17dc528875914dd17de3a68751149d17d62b885828bdb18a400e45dfa4fa14ca2eec0850ba7191402291290ba5073e04281ce8bb70f1436245d9872249922ebc121023e2c6a2eac277262d0dbe09086f520e90b9e1b7836105cd174e14681ce8ba317342df45cf8a4e1c622e6cc870316066c2e6827106b11736138818b033628740c5819b0016281c26285870a6d043e37e810e8b970a2c0e745c98e9e2bd22e2c64915e5170e1dc90ec88cb1b3436584650c52197a011c0010045) (ReplayFast.packedGroup 6 0xe7437986f90e2a1c4c36084d9022e08ac20085f3046605ac0a484770386179c091818d07f6143223bcf931f0a10c470a443f824e2a7c00c4365870a0d921fec2ad040606bc19487c685cf0e1417343fba54e31e21f6c757162d061e0c390d687cf09dc0d78203074e0ab41948b290e561f1a1e7ce9902c63bda1e5c74f150d0e8e3a78b1886ff01cc1bf439f85da06bc503437f8d961b3c33485ec86cb1b8c32484e4862b1b8c90042ff87da08aa17bc6290d9d0bb601d8a0a859f095427f86f085872c1c2fa8afe8523070c106427f86fe09fc936420d855a0ca41064229824e06da0c8c643064e41a205cc0b903210076314801c841b0ea416141ef8e9a0f3a0e6c69715b9065e1bf839e82ef13ec00f4167800208a20b2c3a30795011628b8164807b16c45ca403b857612b2003c00702ce00ec667818b0add001e0c5803b02ce333c003819702ee028401e8195069218b414581af08ee0bdc1bb81ef1e7629dc18b806b053a0ecc18a84f4800f00ec0b38ccf0d2e19141a48177014207740d7800705ee3d7c0e6870305da141a003c03b02ce333c34b804510b61e7c0bb83850c8a06bc146822106ae02841a481dd10b21ec41b280070522073407b82b1041a0ff2158c14120b20062106c03b02ce333c0bb820d010a1aaa148c329272e3d0416786df05fe19720e6c19514ed05de050803b02ce333c158416782ee4d340c5817702ce0284571803b069215bc1ca806324ca2b8457282fb03860ca47c18d41039a188c0f7416782ee2bcc267803b05220284571830f02ce2bd2148c56f02ef062c01d8291072a0d240bb80a11622499417d82f716410a460bb818b099105de0cb817700764c1c05083490c5a09542f78ff1205e07c47ab4177831600ec1fd8197090a0a4466c885b0f3e21643d8885320921b8c187839516be161c1f38b0710ae0ebc5a4858109a240fc0bb80e9087d0f9e1c28349072a0ed42878275035e4c7c5a48581212a40fc04280e92596087a148c19707f6121466c885b0f3e21643d886e300760c3c1a482910922159497f83e6892302c41448415108a06bc23e931f163d0a260b6909501260a22242c03b061e15940508b171632161c1f343fb8316159401d83fb07fa09c400d8585032a0f9c54243fd8d2e06545398491150d0fee84985650b6d08362e98696832f00ec050820d072a2d8c1d982fb0692065a106c03b0692028411582b1041a48841fe436584561a5c2b98589096d0ac60c5819514e9077691e91dd02a9065e2598196836f0d240a9403b833e156c1fd8567033e490495f864910b61fcc275803b0a1a04045bc816f0fba0fac1b280850b7a121201dd241036e067c1fd8649257e216c3f9885d101e13ac01d80a103ba062c585851d15f61b8c04684c50eaa117415841dd833e0fec050818b011a12f201dc22b0076077428644eb87f6067c275450d83162cb2275c4eb098a14da275c5850b122cba173c20305cd12f658585d3166511f61c281af0a1900ee08084e900761f720eec4bd0ace0fb40ee853b08f90fee0db85f6873f0e7c93d435589d60fec04784d506a906de0db819f0ab7062c57341b7831606da286c329272d10fe298801a836f067c0508b0b248205b40db83fd835e3d5a1e5c3b1075a2e82173c27716f903de09280f6802b2c5c58c80150b610ade1a0812902a109ce0308152807704042bf91390a1a1bac01d420b85460f52081c10307fa14420a5c37f029505a626281b482970c9c0d940c78336062c50a40a18ad2052c64382b709420aec050816920fe4d8490580ff068e031c28b893681430adc250907f20ca15142a380ff07320d1c0778155005e450c050820b029e18cc36e8273056e03bc1a380ff029e18cc83f84a1241605548a190650a92052c2ce865d068e4d8c33e86810ab60b9a139d3590e8a0d9c13942b7a482052e15d814b095a0ed41c88a7a8413066c506414b8b8e0d0c1c8818b05760c4431a810d087e05a494092650a2e0d9c1e586df056e21643fe814b01d241dc264414ba6b608240a54635831615bc18885b78b6e011442e880f096e133c2d0456f832a29c2264c19514fd12de2c384c884e709cc257808e81df03fc1cc815b055e0ee4077862a86db0d1c07f84fd09424d8490580c7026e0db224ec56f17090b9e24e80ff07324d6c96982e706ce00cc91880d10b6a4ae495b82a90cf209ca24ec0ff07320abc19c935a856f417c8378a70856319e425b420980124cf410482b100b204da0f7c1ef056e38f20f7c1ef26ea3d0a0f7c1ef093a3d6a319d07f0942482c9b0813689673fc47ab81f103ae40bc19b8f9a88c3165c22f84b2879741341e584611ae9183e21490188c0b39846fd85191c9903be8a580ee8797434c8264209841247dc1e545cd9fa216962d2868f0d2a40aa2d2d0310d3e40b226ed0110a323c52256c1690b62321c0c58311033628741d78359072216142b482df143649d4932829f141a12b4658886910d61ea440784dd0186168216fc585099e0b7c95944618b7216d4387432b8e9e2c9a0b4c01b02cb05a40b2818b0b9a2f742d8800b08c213243a78195065513260ca8a8688c3002c2e385cc8657215c53841658316059212ec6dd0c1e03ac31486510d9d08c6075860e8377117c26a8597048231dc20c818580e6320a0b2c1690b6206ec0058165032a)))) (q (q (q (ReplayFast.packedGroup 6 0xec604804516e609ec05c8bd70682031c0b08bfb020205a607b824f029d05860008085173a02ac0228b7304f6080c1d683890dc615b4993863b02c21e9c893866309aa43ba0b0c79b07dd04963c187a7063205e2063c001010a2e745b9820304f62cc41d680ab02b20e245fa90a90c924c3c91486e305820b145fd81011d550116000803b18122e7497e8001073605bc5fd856d09ce410c5fa83ad015616340ac80b917ae01140b580e9018e1dc43c18179023605840b483150ada1b8c2388473024905a61a0827301b505862b686e302c2150c40587fd10a6140423a83dc82c315b4371846d08d604960f583dc818f15b437187fb10aa185c280846f07b902e61d681590712048c15686f50e922ce43c187870f0a1f143d487bb04a61aba022c045024a04a406f404580020d04048808520862fd41cd816f17f613840228771029e03cc0a982b100c24b6406d40458ada1b8c3fd88550c2e0f74237918d0a0100ee0008b9d01560a4496a8bd6802f426c5fd401593f2002a008c1af16e1002e00080e0800f00045ae8bb105f22fac055820c8003067c0ca80010ec20004005800700c6066c2dd80150022410c84a85dd02c100560c382e9030100462dd81bf003605dc0da80c714b202142e9925702c1002e00380010336002c2c091a9072a1f5c01d815b008a117c00880170035004601d800b0b02410c1ca87d70316011422f801109aa32e48d480e9002a14c406380b90996008411540b9873e3d3200bc59702f604546da84668017002c008401583160bb2005c00b20b606fc00d8045031605a414f82d302fe0822008c19b0b76416c05c90430b7e07bc005c0110b51001e643800180020054022800707e6011429f801103162a1c003800b003615a416f8ee10d2d0056000820b008a001c8218001031600547708476802b062c02280072086002c00d8569002200545a58aff05be3b845a4401583160114003909b002200545a98b0108d23b845a84015808a001c77080450ad2001c005801b0b0a168440b9049036a062c00880150ad607245af8363002d07260c580450ad2001c005801b0b0a168440b9049002206d400a907f10361da440c88550b62190c21a8287109e198c35886df0c3a1114119823b0b9900060f09241008a001c005801b0b0a15a4008909b2086072428685550316131400041c9808a001c005801b2136410c0e4818b073616142b48011165614342f484c509ce0ebc0da85a11616205c40c80ff20fe419482487fb0a8a15247d482190c56198c36f8c7709f2136417f41e1a4820114003800b003616142b480112136410c0c5842503c21434000c1b50b42000440b90491f5107860228007208607240c58b33165607bc2f441c98316004459a418588be445a052c15b0cf20612000c2050736056c0f08b0b01fe0ce48e980010b85008e1cd815b0c4219e414d820507720c8c1bf81c90046029411f420b808a0fcc00341e18532086a0c2c59722ae02bc120858108be36d423384190ac2092c277818482ff0a0437a83d682d301140cd8a1310ae078205ec45f0b2e36d49d781ba8143167c00d4011808a00440b480a1082e004402281690076028404ed0d506ce44d41a386ff0df2461408b401182d202740cf859d0e8e01140508c8720fe0244042800b003616148218397041615a407f85f90a1a155432184c30b4216cc1a3881910ba1fbc39680bd0dbe08ac008817e82d305a404e819f03162c2a0dac585008a06d20b4c169013a4902135c28f052e2bca105c16f190d05a60cf809d008a05a40058007190d05a600d8585013a011464380072086426c2aa81690a1907860228007140d06fe02285d10016001a04ed0930139061e0228007014206060c58a0a82c3011400385ae813b066c0c0905b013a061c0c0803b2616011482185bf0b76062c1438a0b0712058416c41878ec20606949809c82c3198c51040b9808a001c0c58a07143609f442b8085212a16fa04ed30b076e166c51092d50592198c379809d072a082a04ec045000e02840c081bf01720fec1468381030d0116022818b013a0c7a022c045031602741be40458eb6424c0c5809d02c22c2c01d8347008a07841cc80ff20ca151457e90d5226a1bfc1b386f92652045c08641e1813a4902086c633029d027604e826b0622062c04e816107d902760f0810d00763b840b081e1021a00ec022836d2616027216acee10b8d0786985818b074605860f0816104d7062c16a41e183c2058430541e182c2062c0cd8359057607841ca8ee105f60d2491a816f0316018c0b084f308220cac0e183291e4206bc2e441e182c202760c581950795008631684df03c20fdc04e845100a2092c865802126f505ce899923d02e5073662091dd19c102a605480eb22ad031632680c525de09aa0b0c1cd02c2062c18f41cd82c2073418783ba839b05842ce8599039911de26784c516910fee4f789f513e2177c0c64161a6160584643437f8536422a0b0cc0d02c10c0e26a8f4c82c30584150d093226a1bfc26a86f905d60a841bf4161a5aa0584920418d86520c0a0b0c01b0b3a05843ad81de82c3424c19482bb0bd205840c6859b0cea1d0c682418d83860a8484d84111ef505862f481c306520ab40c6859b226a1d0c38a816116c23daa0c6c2a121360e6c270859b21aa44d437f82eb0e86) (ReplayFast.packedGroup 6 0x7542a3852907e212a41cd816b0286118a011c017003613841cd8207024e14bc11383f1207e106c0114077a232091403b40f980022fc40c48b3c81df00b4389938f02ce17ca063c625082a487c873833a818b0dec36a871c80af04ac02b852e810707e435d919880770e6c0ad80fd01e6008c2ae8076804703f40798082802f008c00b8347000e03bc07f8517021900961a382b3238d008e0008017147e001c83f810701c219e414d834701fe43dc1cc813105c6339c11d86e9093e1b1a00bc9f90002001c00b800b086e2ef40228017800e2ddc0008007002e008c3a8818921262d72011c0010046005c1c48007004a00ec1a88d6b018e2c8c5788327051e0c4c06281b3169e1b7c5ae810122e2153c55940c78312005a01dc03b0312424c0008b2315e22d1c07c8b5c807700041c4841703122d745918b470ae2049484d939e804b000401d8d6b018e06245ad826b16462bc419381970c8a0c4c06287d3169e1b7c3b481011a1e2cf4266861f0049031e821803b80020e246b5818916b62c8c5a382970075008e0008017000e008c3a880e1120a0b42011c0010682001c00b800b120a1cbc011835103123b44232833106262d3c2898f428047000400380170016008c0c4809795e22d1c1988096818b0e241e483750a72085204bc28f0c92023411292be802f0004003801716e6002c04b810317ea03140008097000e005c598800117ae0ea409182ad16e6424c60486f526e2031a081c00117ae0ab4324808d02061b7c3718bfb2272153c5598c090dea0eac9b885cb0f3e1ef418281231661040e0008bd719ae03de42c87b108f9025e000800b002e2dcc003812917ea025c062c6df0dc62fec080810322720d5428840978002031442d879f10b21ff400b8b73001604a45fa81af05160d0426a830901ee0fac04b800117f6139c2b684f881ef117c2c090c1219a18ec0e740c58002005c5b98007001604a45fa81af068219e426a83090026025e06280f68027000426a858117f60f7431d8c83257a1b1404b8629002503de07b8021020213548f9809704960f9415b412980020d04324808d0252216c66b83dd0dbe2fec98a810117e2144426083eb09021fdc3d185ca82530234324809d8f3e172a00bc001000e0e6c598800b082e0d446048bf50ae202745eb867902521b8c00b41298002048c37a82ad07620a6c094938526e218ec18287c1273904a609182ad0d8e18ec9ce88530f021edc3a4928d0615027600380230015001e4fc8001000e027401e8b05000233445d584e70b1a06245ce830f05aa2ec45d7859902962e6409186f519620584433409d800e04a404e830f02d20b54005416980022edc58a8bcf01561d2459c87870cca1ea45e68ee102162daa092d2e10e6102760008129000e04941cc809d02de05a41c1818916ba2c8c3a8832c82d300040ef8b3118122fec091858d01561bd427387490f0a05863b3851e813b001c0948125068e03fc28b810d000e049404e800a82532ba4094414b8ad607b2094c0010682001c092839901fe0abc31580e120fe41949b285450a920f1463b814f02aa13640948070824b00046134045800218da01dc5710321001e02292790002011401d800707820e248488b05050a058408081250ea22d740ce8b23055a426c5788177040615c4324808d261e0f1c91486df0f42150412f8510824b00040b0810100762c140038285008a426c5788857168e05a45ae814b16460d0407b812521fd05a61e082a082c3000401d8b05000e0a1402283c1169e1b8c0b0875116ba05a45788203261e05de1508b4682d3000401d8007008a05843a88b5d169e15b43718b0520862d1c96a8b230002139c175816909b21ee459e87fb274d05a689a86f3031905860008b4f160a0a1484884b4808b00ec00383c10576058408081692506465c84d83a102fe021461682a502ee2c245838ae10296191457c8341008a0554161865d005e0b1c1124177a50605fc84d817716be2bcc0a58857164a01145a44177a50605fc84d838902ee052c959886510da1f5417286b702f6011457241778a7a05da0b4c00102020f041c49091160a2d6c1428759213643fc57882a5010a080c322934304f20b2c66481e682c300ec003816125060e840bf8169160210f425a417f8eb21d445af4169800e00ec0b0928302d209fa0bdc17702f6180c5a4417ba56607bc43286b715d505de57a8857169505a63e787d12092215466c8b5325662d420b0c00121222d3c5828b5b0dc615b4142875906620dd2022c101008a465a092c155029e01341254045868205a201dc189000d00560ac8389055a0d6c3a4400793f2000400a8389057600ec1ca8ccf1dc22aac5b1830f0692499413a839d05f6001c0228b05169e2bc459184650dc60ca467483fc808b000402286e317562f8c05cc0ab0171011600081250156011405c8be2824b00045cc8b6702460ab437a8329018f11f45e08304808b00042b684e702b2162c1c480ab01722dc40088203070e4c3c31d8bdf0b0242548d4808501d217543cc879d10161ff422e850107d64e92008c001002100ee0008b31173a05642c680ab075a00ec604804516e609ec10180b917ae0d0406390ff17f6139c371930f17ea16048d1817101d20d7c1ae81250ada1b8c3fd82bd0c2e084c28040c7800200545988b9d0156)) (q (ReplayFast.packedGroup 6 0xe2c0c38181043e49443cc403b852600ea047c253021a04c203ec2b50f7e0c1a02bc08d0315015642a879b071a1cd49048220804b002c3a390fd0b0205dc2a28547002609cc00b80ff073200941a38085088e160c12080f50c3212bc02a815501be00bc0949143003219241c6807d00ae023c91287450361015e094817f03ce05642a6854b01f20efc02b904a848303fc096861884773cfc11d82411c9909fe2bb827da37e491a13cc0130e8d09ce83f8012821b0234044810c844b0844112426ba56a151c18642638aee47d212fc57b05e2354212dd1810b4d01ce32884b100e5045e08b81c884a7022c04680fc849f067c0c78166821f043c0c78164849b33441ec4245811a19248b783c68483109c72c423f9e9a3eec72a8e12847710cc30742398a8e47c2117cf8b1f32146478342178c0244c451941dd86ba478209ac1dd07b604d410b421d866a0cbc5e941dd87b6077421784211c9d07767228429200103de5a480f70247060c00f40f781ee07745a4859103ee048a0eecc1d1692005c091c17d1599045627484f10229045e0c780fd94e203f40c48a8e81fb060c4f7811703ba2a6c10e8a9301fa165430a8bdd0de62a2c321822f0aee2a541388afd07ba2a5c54688530b1a048c400907481fb087454981dd1536060c4f78117153a0ec42c782390c862aac1a485ab04ea12ec5298a89076a4a0407e423983ba1d3454d422fa582045a10ec53d022d0776484811681fb0ed481d85ab06be0d8407e826104c6135c18685450a924b7479a8945197903f614c81dd076a16ac5b1909309a60a7414c865d043a03f438e8239045e4df211cc5e1089e164c92382ce81fb087432e81a526fa03f4290421d8cba0ddc0ed80fd81fa1d3410e422f81fa08640be8643152503f654d817d15e500f607e803c844f199c1d283f90416427a0f1c18702fa067a0dfc10702fa066a0d9c10902fa06020cbc14b02fa045a081c05302fa045c0d7810881fb0a7400540b1831605f40864083a46e2c3491c91dd03c500f6005829f00460e5488e877700460e5488e92350366005c07e8ccf032e06d4005829f037e089c01e82fb035e0ca4156822f1cf202c42b6836502061f5c0498497024e2e3c041422f86924472048c091024e1862113c085011a42540814225813e0224567421d893a19143248c228437191454942198c86191457542158b8a2d22109ca9b0c922b32106c11f02422c92105c031005e13f2104cdd7019e395a103d04307b1080682185ac83f3128c2b041ef889a00d420240018002119208cc0010231007e000801e83db000475c41eb800208e20f3c0012745078600092a083bf000498441d5800235aa0e7c001143107260008a24837f00045b341b580022c120d9c0011731067e0008aae833b00045ef419b80022d3a0cbc001175506560008b5483230004541418b80022d1a0c3c001164506060008b1482ff0004598417b800229320bbc00117e905d60008b6a82df00045e2416b800228e20b4c00114c9059e0008a4282cb00045364161800228020abc00116e1052e0008af0826300045c0412980022dca092c001170d045e0008a98821f000456f410d80022b2a084c001154d041e0008ad0820700045d3410180022a8a07ec001175903e60008b9c81ef000460f40ef80022d72075c0cb20a103863a88bfc818f2a1c0c98b34818b01ec99640ad801e469a04ec57b20ca004a03fc6a70d461a64804900b22ea4032022c401243600d46e9402380020802009c0170036025c011853d0025008e08090b309d205bc87f934f018e0d7c04980c5028e2a4403f871300a214ba009c0010046011404b8b73071a2ef40b6801700362cc40ac800b181a02b402b8b9d02ca02ac101836b17ae0ab404e922d0cc6004a04ec001177a2fec37180f716e5025e00b801b0c2200040228023002e006c0ad8b73177a2fd404e809717f50276324808d07ba027442d40978afe032c8594045802e006c3088001002e006c12d8097008903460009332815b160434880af015a11841b9843e808b0004011804502da160422f80e109aa32e400b801b02ae165c0ad80a5017a36d407c818508ce13bc07586291946092c20d83df0312014a022c045012f00040c49332808b00040118189012e0112065c535021d031e0b6814d2346024c09340c58afe040427490ff0a360f8c058814f0256092a041c1751e010206246921a80ef12fc03b901f085e402203bc43323bd017e7108fab01963a0a02bc0011ab5014e00083e0807700041458b728047005c00d8611000211fc00b801b0c2200040118017003600ec070829b0212138431080530e2a4e52029c001002e006c09380b102a6034400c8051049a07e201dc0170036008c270862119d6049c1a680188047005c00d80230e121c041df805302121bec38284e120860e6c0b7815b022e00ec61882b900ae04ac5c780c7080203ba02bcc31010201da01dc0170036008c38484e10736081c093805722fa00ec81f814d0a8e08742968070807700ec0a4805e80af138400b801b040e049c01180530df61c1408b802d0e120e6c0a78153007601446a0821d0106151c19d8171045e1262029c017003618440054023802e006c1cd815b004630c4029805703aa05ac040854b07e204b40a280fd181a0efc06240fd802e006c011859700a6) (ReplayFast.packedGroup 6 0xa7c09880070316006c11382e7033905de484803c82c7135c20a8450827f04fc0cd8163142a02741208a7e82c704fc0cc8b2c82bb0e441a18b36827f04fc0d08b5102ba0e4c0b18a1515861d345a9416382ba06845a882950336063c53f92830c222ba45a99257169a2c8458081210b161bd40e1866502ed05760d08b51027e066c0b18a150e9a2d4c941815c82c706845a8813f15560d241518b37072a1d3456a413f827e058c5a186430355058e29e819a82bb063c53f413f833604fc59085ff067e2ba45a98a7f071e058c5768393210a0b4c1e88b0116a209d41d7866502b9058e629885b0f3e02242e585d9162104fe0cd816316a61654863819b250629fc629838f090e198c1db859505de4354849813f16a22c049bb829505b2070c1d382831f462d0c32b8aec82c7058c1c8834503422d440ff8b0105d22cda0ffc2950756066c33281c302ba0d3c1c7825914fe1ea4308886925662d320b1cb1102c606ae5a881a19212066a0b1c38903360a540b182191a3a14f45a1416385ba066a0aec19b05b206ac5a186ad0af24bac0f741498d7e068424d40a9988e49146a080a882830e3c1c680fc82773c6478a82151bf503c61a4802681170fc4927408782be05740a04047806a0882013c02705ba08aa017c59123c6110411c852a804f095c1168149004e01440388035005e011c1468087048205f417f834701e2022c73840f181e2064c5854087804e014403880870455011e013805100e208ac02380878aee4c7428d4047845a051c12b802704ee0144038802f006a011c53e81fd05fe400c74a80b509523b52023c27700a201c401a8189027607f417f90031e2a12a42f2402784ae08b411581470292096c05682710a2a09cc0b1827d04ee02b425d832500c20a3c0c4813b118a0bfc7798f151ffe089474a804701ba1fac01380cd010e1e5c7dc800303fe06943f086070476104a147ca7914fa0a4c17f8fb9034a09ac11d801a84fb0a3412082ff01163a520b1c27d02c60a3417f824182fa0902146c1930275058e77a81631d2d09f6804827705fe09e609d818914f909de55b818914fd09ce12b8271045a02b411581490a2a09cc13b821912122a1213bc3cf037e48fc74a427382fa08640c48909157909c611581490aee09f4115857704ae052401a931d0051096e2d5822a805315dc01442318a9208c212bc53d045509460c48245852a05c2120c193165908ee26e8ffe845b0274115c22b069208b401184a10e8d08b61a48278845708441a483470026067a112c43b0455086630f822a842b10c4115406780ce08aa0fec4c1045507be266822a83ab10b411541cd885608aa0e0c427045506fe211822a8377108411541b5881a08aa0d8c40b045504d6219822a813f027c09a401587520052039c59700e5067e0d88746825304e409440078492001a0cac5e303dd00fe2f1803e82ff184c138874702fe09c40c6c01321f9041e2b68575020d05fe0bf83470c2609c487e417f8c2615f40054171957a05f4599413b965605f455a40ff8b22096a042c2190429008e01185c7004603fc67a80250312052c147808480471d1c09d8343032e02c4011827b04064c3c36f9315001504ee31c8347032e08ac3a380b1004609140df40c9a20644ea02fc05f0192373209ac2251709039614980e48253056c87d40e5852a0a045cf40e381c6039406b41198a0a012206bc14d027501de03b845b0455032606b80c91d1501a6034822a81a3116411d822a8153115409a822a812b49a411540918cc606ea042c0910942005c0ca8241071a062c32490650ac605fc04281d5023241a2048c14b025202a407f8017032a09cc04a80908153052c094817f07821d1a042c0d10b06002a03ec00b15d2061c668819b0ada052c1c681b504060e5418883450b8e49d407783d3039e09d41b4832f00ca02140e1807d032a1b7408d81ad265e1b7c3769327261e18ec0c5801d02e21eac3b580a901b612ec2ed4171840614cc99581f4823707f42ea879b0f25042e0a5838d04060aec574818700a609dc19481c3010a17543cc879d0f4a1e540fa80bb03f90216042909500ad008e01e90f10045042675a84c71cf1023e09480fd021206bc1c2803d0406477413a80f507660cf40f58191075a023c7a680cf0baa1e643c087a50f86070408d812d0bf605e2047c03d032204a412482a309b2023a07ac109035e0e148ee824900c2350407a819f039a0f9c797408f807a092403a81290546042c8ee8f5502e24e440818e6909aa023a0b8c03d04923d5403a812905461aec1ca820b00e201440c692dd02e1063603a803d0252005c00d820b00e201440268395246a042c1d684bb04ea01840429361091e036c81f876f0ee205243d287b70a5e1bcc0c6822d051906360ab818d02e908b63cd8203071a095c0eb821e821700f403a8391068609247aa83ad02b204a40be85d907a635041b3935d26b606c40f1822d0406042c1c680f50f4e3af41288eac851b00f402580ab1d990a1e29e801e827704ec00f4285865e2eca118c5510b4d088620185250801079e985800a8363065c09485ac82ef04041ab8b3e82533b84005410da36e00f2080c3af05ea1d0207cc2f709aa08c2041ce911cf24884041872b1d1d03d60cf81c30201037e0cb81eb0206037c0c8819f05ce042206fc20302fa))) (q (q (ReplayFast.packedGroup 6 0x1c08640db894249d487e40d99c4638940df8e2a81ab07bc0fe80f6810b02340be808481a70d7492e40cf826a026c85b902a8173001420e40b7a056406c0e68e5a8163396c054d00b042a40aa050ce5b201631f480d409b846a402a046c21301fa191c10d407d8e8e00ec55585ac80e701cc07c407b800e2aaa022c249021601f40c0403b800e002a00ac015050e080400f4015850e07240b4807b072a073c022800107a2059c93a803b02d6005488d827b017101ee14385ac80bf44442af4045850e002a01ec737050e00ee01d81e721f900ee1438164804b3f347dc81bf1f7d00760118096802b018c87e4013802600548968024802b02c400a808d00be00741a5803d013602c404680a10076007c0348275019a03640cc8c19031e0114720807b015215ec1cc913b04be006c2eb8df881532adc17f8ab48137007404d80a9049a0d2a054c08d002a02c402f409b8162023400e801501360d2c02f409b8162007401d801f00d2005471b8577011a00ec82b809b2276006a04dc01d0076007c03480b104ea3c9c05b9169228e1c54302408d803a00ec00f808d09b600f600e90fc8077007401e82070075017e06980d91c6900f62699263007a03941028015016209d402f801d21f5017e11e809b00bd005600e83c3002a02a414a82810516293c5148a1f06a243ea046c183011902a600a83c3015215e414a832f226e2f6200ac01d019e0054377801f078602a413a829505020a2c1978b6d17b22e5c1cb820501aa12545314015803a007c034821d019e0c9405891090029035600e801f00d208740678325016212bc06a83ff002b0244197801481ab1bbc39186bd1cbd033e149821722620a12058c01d00e90236149808c8153004c0f040a181a6030406c8dde803b004c5b7809d12120072048c2ff1c8502262548088811f3b5476c81bf1db5023614a8b32811345a4253826c81073a8474a81bf1d31004e5b7801280af005c00d402188720e4c1b48242803305c40c4801880271d1c1498021002501561208276807b0a4c14a828b16e90096149801d00260274010c02520c900761288245052e00660c98a84802b0a4c5ea40118e9a2c9a003c00124c6014a000c03d0022080c14f8197053e0a7402980190002001c00a40118002005400c8053053e0a74003930b053a0a7c029801905760054008801d067a000401e827500420644055808f09aa3d3406780d51bb24c4c6e5402183be065c2ba8089057e39e49898eb501860c0a008c001002a006415d8053053e0a740038011003b13541844011853e00f400c80150002004415d829d04ea0d240108197003a1b7c983806700aa03d404480de80ab37f40e181e28043350451581ca803b0e240f183a707f9001e01e800700360aec2c091a901e6125c095839502e60d2408581b7051202ac7aa8eb68023056408581ea800300640d78015007a014c14f829d000202ac0cb800700362d8c84a8581235203cc125812b007a0ecc00883290386015c0b7401580a600742c091a9053e00741ca80190576014c2c08173007a0a7407480550392073c0558015010618b401080fb09ee2e42041c1cf02b206bc01e820307120c94207833f02cd005601e801d00aa073c0558019053e07240d78203072a0aec029858102e60a7403a806706a6376427b845f01420054574816680ab0a7c00e8019007a060c085401d80320e2415d803d00a60a7c13a930b021e0ebc00e8117035e135401e811704ea0c247a680cf018601541278083067e0422041c083079a4992041cf4d01aa380200ec3330392058410180890aea0afa00cc019003a020c1888165030603ba041c01d0bb200f41d7801d0032014c14f829d04ea16b42c0808302ce073c0e481c302b202ac2c78203071a07d43d387ab0f8a1e240bc81ed05fa040436e8090810716b40c1807c803b00640b581830301006600e803d000e006c029816d212a024c09391bb01e6006426a8597083644bc02bc04b036d00760d9805309aa00f494083b303c6070c14f819706860504029829d04ea007402a8f4d199605240548f8f1ef207ec70984af2461015610180cf0186087c95181f4803b00f414f9281032e080c1d981e306d20d9c1a1839100a609d40d6932f05c61b7c0828107003a176c31d932700aa02d420f401d8dd20072029c083053e02c4029825301460a7404680571996036c6e884db1ba6030c23a8dc9041241b484340db853e015c04192332462040c2f780db01e21c8a06dc0751a76138c028903c80af020c0468057053e02c402982530146372c06d8103853a44b47aa40db80ae0a7c02980a30106465426d8f4c810700f498581df04ea0a7c058805300ae07ac12980a3053a16b40cb8023040606cc1c285d50f3249443e181e3067a4c6c160808280af242402b408da25a019a02bc29f00a6204c00f80230205014e02992790079014e058927900a6007c667829f0046015c055800700360e5414e827506920dac2ac808d02ae04940ba81c306521b8c75e8f81215241b4882836f1cfa3ddc23d8f7e811b023498d83c70dbe1e84983876b03fa019c06d4057853e042c0c04053a4f20a7c14e82750306052c5748057030e01941c681c3065e046c03e805282df15641158ebc8263063c0c18a7c81632424058801f0306062a058c177053e242401180b102de) (ReplayFast.packedGroup 6 0x5540a98c4322e60082027c04f019e0d24555802d0212034c317404f809e110c046404f8c1a011494f81b6808b033c0228109069200b4903804501f2151c067810903a24762022c109008a00bc20480f90a8e4ad40a1812b01ea03c439186d300e2469c019804f072640ec1b381dd05c64282027c0cf008a018c07a80f1005e102407c8547256a04ac0388033108a048432e815d010a014a022c34902a60554031804f02121c842448044809f054c095806101560264274804f0221004604c801100c618e2075c0bb203901f6037807c81d330ac3ac8bfe807739cc01d8dd4819f012c04640bb8246404a059c0e9060100d60aa8035217902c603b8047081200ba053c06301d21452050c183031e42fc3218a7c813731646d182151ae1003608f800c807f0aa40e982a6800b001405b8005007e0282040c093003d00fe2f180a501e6042c03e4005800a00fc1f580b0807f03b401f84a91dba02ec01f84a9000a3b74039860d00960fac00380c104de38b400780a320c208dc04092650c5e074401683f1069204ba040c09900e600c201fce5b000a08d4810400780de024c95e400580c602040028db91af6178c08e40059b4e00fc25180050166001c08790b701521c62003d0a7197a001c1fa4005807e12a400280bb1dad00fe01f80050136401a01fc0050102369c01f80a7021e42dc0679024807f020401f80a7800e40aa01fc5490102369c81590b7007e03aa002c0811b4e391c7328c630bc6018c1ff84030132001483091f50946029a040c0811cb502ce02480a509461412054c093094645cc087848901ad0206054861d010232f42414081826a40846d48da70156020404c84e903f102060408ea3095202cc76e40a98c3a02a20a0c063198504f604c806f243504b67e681d51f71046e731902f042a404a081cfcd1c5207347df40c981923f9a032c0651f9903fe017807481d3026405340d3806e034c15485b50c12040c052807d01320ffc0698503006e046c25c801d01d2028407ec0190c86037a074c0f1015a0b6c1f48707072e0b3a01bc0d30c1216d42e08349023600741f48037014a040c25c80fd117602b407f403781a60d241f486090b6a17041a4815505c2054c08d80a5020612e407e88bb006e03a2085c06f07fd03fe16d80e982ba077494040db814a03ca069c6c3011903267f481bf1fc9031e063818902fa2afa027c15f048d010e38880fe806303a402a402f806200bc04640318156013402892b50a8e01f2017c0f1005e01b4018814f0086013c2938fe6809f1c8402780fe808703c40178031029e01b402185270e42013e306804b005a18ba021c0331e9201b406d8043066e075c0f48f67034a03fa021c033203200f60f88f48805f00bc038844f007900be055802f01a6142c8f1402f806a00bc2f88043019100be0ca8733006a03c40178f4b1e7a04b4038804f03ca3c92017c02f021504b6225808c82171ccc0788fe6805f0654399803503e200bc038804f027900be0f8819501561ccc035844b005e042c0968745027b075c7c6400380061e440e24127834a3ee2091c1bf205d038e27481228013002409b840101c600a2016c5e1005a1c72023c04720063ffc0e09008808f011c80a81bf203d011e0dd81d5203100060238000805f00bc000412584d60002045c08b000100a60148000824746bc00041218c22000208dc2310001045e16b800081ff03fc0004115a21a0002087c2630001043613f800081930324000410b84720002084c2dd0001027604e8000820f07dc000410383520002080c631000103f6313800081f728fc00040f9a49e000207acbdb000103ce923800081df4b0400040ed861a000206cd03d0001034e89e80008187440c00040a7814e000205ec661000102ae2c88000814b164c00040998aee000204ac4d70001024e2698000811b16ac000407d8b4e000203dc5a3000101ce2bd800080df15e400040659f72085471440638a7a0002030c0010a96154c2d3405f831e0232025c4db000101162938020807b058c0004023894e1ce2010c457012900764fc800080234bac000400b86a60b3462f4007a0c200148d5400180fa002c0118001155600740118007072a002c0008011041e0f540318369223a060c0228281030e410c0e1803d09b2008424a807501b2311c706403d83860a04031800724fe17f49718f69041601d4037804b018606f431681c6803b002c011800124e900460e7803d003e002c0b280110ea205ec0008015003a097403985b90e4e13bc030805f030a16042d640618016000432a8439013206f4069401182ca43f400a85ad003e16040ad858f001602947f6911b017a072413d80ab0cc603b2006c12100220832003c00700ae019400a400780c2001c31e8066800f01840038061212a024c8dd83950fae00343128066800f03bc1ca87d7237627e4003811480c327e4005806100f6007c18e806881df425404983950fae018411440e985fe037e146827881b70e9407888450836458449d405384aa076c0f985b5256d00ee09e8e7480431af4010401d8076014c00e8aaa80a7136c011401d89b61354029801d0422067c003818c803b135426d8053003a00ee26a8122803b00743a34023804606343a340238e8e001e003803b00ae0c6c011403ba1fa49d401d90fc800f128482190fd01b6)) (q (ReplayFast.packedGroup 6 0x7400886ff00060424000800c8007042400880db000e1bfc0bf8063000200140058002800f04248b980010012001c87d40118086002487d400f801203b404c807300de023404a80050062404a006c721001700b4067862e801302940798109006e00240318075000a00440348091030604fa004c0a5006e00f2003c04502a5001600090b700921c8a000c0410002001406880a7008d00160028037013a0094002804b008200041a3802123d20d0401b801900a2419c0a290b100b216d403183ff01ea0022002c01d21f60074003800100820094002925701260084025801f0016017c05b400b809602940d391b2800f00740498001008200940038103004243ec00283b5005e00ac02580a5094a12ac05781190e32453c84590bf0cba1692003c0010082009401090fb068a47a4002826120cd00160038035000e012c0408001008200dc002400780960004020813900ea00840768073013201bc24980a1016d001615380e502050006002800f0016000403a80070082005c009834b0eca012c0499093003e003408d40138952012c65e83b9094e00fc011400f8016000403a8005000e012c020833f002a046c099873b001b006c006813a801701040028007000201d465e8093214e419a000c00501e20d0402b8007197a010404980010146003c20e85b5105e002c11990668003001c2538093000a03c41a38341006e12a40258cbd00820004005802701b6046c008804d05fe019c721400b806e004c0324001812647a425380370952012c65e800101120aa401f81dd0916140c05c4001806e0a9c00980010071001e0318041000a00940598076800b0234003803700c6007c0258121067e0d1420480ff0082002c2e785232282427401486d901420012005c063000e04841a28037081203fc07680990226035a003c007081203fc055804100c6007c005807700f602f40088493027a012424480050b9e0dc423c803a8017001c020817f081203fc031801f0096128c0278069025200cc04c810f0196002c42887188067012438c8c5b0065013e031809b023600440348c5b0122043c026c0e90e9a0382003c04100c6013406780d50d4245a420480ff0162001c11f404d80c60104055804d214e013c0798048809f1a848b4840901fe1c64341800b0151013600e840901fe05fc08d8043806e033c00c874d018d010602080f1019e018c45d804f000901060678063117601d400280a5020e028400f403d80fa007a01ac0f1010100ce04980a90601005601b8014805f369462d81cd1b0d00ae6d18d85039a3162001c02100ea000c023805700420304066808f0106024c062400380420094064800300c201d2012c0f100e9000e0238035003600940258325007a3bec80c81b50362000c02380350042009402582a7005e4d7c13080848007402401580210aae00cc7c982a705520b6c03881a3049208cc047804d010601e478c80dd05e6000a01ec041007a0c94010803308a501060108075037e0c9401090bd006607c47a24035804200dc03a402f819200bc0f881e51e4a06fc791402f9e9e075c7c94027854e0ef401f400b801609a4132401780ee012c15380e500c9004600e80df006e007c00e8130800f47a40208ccb0be248641a391cb072e030c0828101193213b4958805b02a100060008011000e12a402e40119c5204d47e240078002187402981028003000403680068003000425d8017014e04b2003c001097603c400b8061217a001c00891e91e6603c403090bd0882000425d8017022a036413380e6802303c403090bd000212ec00b80070882004402280f1004e0c5c24c80632431009e00084bb01e2005c38f806306f1000600080951f89000600080931f890006078800100c200d2000c001002e009465e8045028e1422000c01700c200bc00084090049005e0308037002e006c031802f19861024071801d00aa010c20340178282009c00b8061006e3ee4031810d0061009e227808c800f01dc228808700d601b47e28037019e009c7d68fb91f9a14240f8861b1e6611242f580071f9e11d434e80f680c3050c022405b80b604da028c03700a205fc09280c70e9a0184022808d022e022c054811a80a3036c0228153029a04240284053812a0342028c3470ef6006c0288715241e4184339860503b220b411740518432019c72c404f806e033c07e80fb012d01160468095011a024c022805100a6424c05280f30a2a013c19080f10e41013e00e8037019e0064063804f0e9a02ea029c0cf011a029401b8045003600746788cc301e600640189013047601fc0934051806e03b4013808d029e014401b80cf004e053c04682a7008a006c87484a700a602b404f4051812a45847aa805125b902b62278222813f1c8c170849880a700dc06782a701ca02fa027c0311ffd011601780f908120aaa01bc08d012a00dc0318052806f2aac02780f1008a33c4016803723c9014e067804f014a0114029805701a612a405680b504a6027c07b874d01e6145407540b59556013c14c8f54815b013c06984a9008a015c05680a5016a020a069c04f008a015c05680f101a60214190872081a7029402780b581e61452042c08f016a020a029caab008a013c02b80f1144206e40778bdd258646840d2806f0726033c32e91dd010a076a027c10900c6013c1a487210e46) (ReplayFast.packedGroup 0 0x1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27668 : (runProg 6 (evenMask 217) (s27668,get4 s27668 0) p27668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h79 h80 h84 h103 h108 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27668 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z7735,(R u1 Z6 1)⟩,⟨Z1042,Z4916,Z1042,Z1042⟩,⟨Z1760,Z5738,Z1760,Z1760⟩,⟨(R u49 Z2587 49),Z6795,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4072,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R Z5067 u79 79),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1947,Z6058,Z1947,Z1947⟩,⟨(R u103 Z2832 103),Z6966,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z498,(R Z4211 u79 79),Z498,Z498⟩,⟨Z1381,(R Z5228 u79 79),Z1381,Z1381⟩,⟨Z2161,(R Z6397 u128 128),Z2161,Z2161⟩,⟨(R u124 Z3031 124),Z7309,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4487,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1502 29),Z5476,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6560,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,Z7585,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R Z7798 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1117,Z4956,Z1117,Z1117⟩,⟨Z1819,Z5810,Z1819,Z1819⟩,⟨(R Z2649 u60 60),Z6818,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z4102,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5109,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1976,(R Z6098 u128 128),Z1976,Z1976⟩,⟨Z2854,(R (R Z7016 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z522,(R Z4239 u79 79),Z522,Z522⟩,⟨Z1411,(R Z5251 u79 79),Z1411,Z1411⟩,⟨(R Z2213 u44 44),Z6430,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7490,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4535,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5541,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u44 44),Z6620,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3533,Z7624,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1144,Z4996,Z1144,Z1144⟩,⟨Z1848,Z5977,Z1848,Z1848⟩,⟨(R u62 Z2745 62),Z6840,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4139,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1311,Z5148,Z1311,Z1311⟩,⟨(R u8 Z2043 8),Z6152,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2882,(R Z7106 u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u16 Z576 16),Z4352,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1449 124),(R Z5276 u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2310 45),Z6470,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3237 u61 61),Z7517,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z936,Z4619,Z936,Z936⟩,⟨Z1606,Z5612,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6673,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3579,Z7654,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1180,Z5025,Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z6010,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u126 126),(R (R Z6867 u44 44) u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z5208 u79 79),Z1353,Z1353⟩,⟨Z2070,Z6349,Z2070,Z2070⟩,⟨(R u62 Z2952 62),(R Z7166 u128 128),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨(R u93 Z1486 93),Z5420,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6516,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3320,(R Z7565 u128 128),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z996 20),Z4706,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5676,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,(R Z7686 u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R (R Z7748 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R Z4923 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6803,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4078,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u20 Z1212 20),Z5088,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1954,Z6068,Z1954,Z1954⟩,⟨Z2841,Z6977,Z2841,Z2841⟩⟩,⟨⟨Z503,(R Z4216 u79 79),Z503,Z503⟩,⟨Z1385,(R Z5234 u79 79),Z1385,Z1385⟩,⟨Z2182,Z6404,Z2182,Z2182⟩,⟨(R u124 Z3035 124),Z7327,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4510,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5490,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2386 45),Z6580,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R Z7596 u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R Z7811 u128 128),(R u1 Z42 1)⟩,⟨Z1122,Z4968,Z1122,Z1122⟩,⟨Z1825,Z5846,Z1825,Z1825⟩,⟨(R u124 Z2665 124),(R (R Z6822 u44 44) u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z300,Z4107,Z300,Z300⟩,⟨(R (R Z1253 u72 72) u84 84),Z5123,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2010 103),Z6122,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2859,(R Z7030 u128 128),Z2859,Z2859⟩⟩,⟨⟨Z546,(R Z4252 u79 79),Z546,Z546⟩,⟨(R u20 Z1415 20),(R Z5258 u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2236 u108 108),Z6440,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7495,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4550,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5555,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6636 u44 44) u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3540,Z7633,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z5005,Z1148,Z1148⟩,⟨Z1856,Z5984,Z1856,Z1856⟩,⟨(R u62 Z2754 62),Z6845,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u8 Z365 8),Z4147,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1322,Z5159,Z1322,Z1322⟩,⟨Z2047,Z6185,Z2047,Z2047⟩,⟨Z2889,Z7112,Z2889,Z2889⟩⟩,⟨⟨Z605,Z4368,Z605,Z605⟩,⟨(R u124 Z1458 124),(R Z5281 u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z6478,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3261 u128 128),(R (R Z7532 u44 44) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z980,Z4655,Z980,Z980⟩,⟨Z1628,Z5634,Z1628,Z1628⟩,⟨(R u113 Z2516 113),Z6713,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,Z7662,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3884,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1195,Z5046,Z1195,Z1195⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨Z2815,Z6887,Z2815,Z2815⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨Z1357,(R Z5212 u79 79),Z1357,Z1357⟩,⟨(R u109 Z2110 109),Z6357,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2976 124),(R Z7214 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z715,Z4435,Z715,Z715⟩,⟨(R u93 Z1490 93),Z5436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6536,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3335,Z7570,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1000 20),Z4719,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5698,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6751,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3656,(R (R Z7712 u44 44) u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R (R Z7752 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1095,(R Z4927 u79 79),Z1095,Z1095⟩,⟨Z1789,Z5760,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z6808,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z4084,Z281,Z281⟩,⟨(R u8 Z1217 8),Z5092,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1966,Z6078,Z1966,Z1966⟩,⟨Z2845,(R Z6991 u128 128),Z2845,Z2845⟩⟩,⟨⟨Z507,(R Z4226 u79 79),Z507,Z507⟩,⟨Z1394,(R Z5240 u79 79),Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z6412,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3080 124),Z7341,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4516,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1527 93),Z5502,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z6596,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,(R Z7611 u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R (R Z7823 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1132,Z4979,Z1132,Z1132⟩,⟨Z1834,Z5865,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z6828 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4122 u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1286 93),Z5134,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2025 103),Z6130,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2866,Z7082,Z2866,Z2866⟩⟩,⟨⟨(R Z560 u79 79),Z4322,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u20 Z1424 20),(R Z5263 u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2240 u108 108),Z6450,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7501,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z908,Z4562,Z908,Z908⟩,⟨(R u29 Z1569 29),Z5580,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2496 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3566,Z7641,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z5011,Z1158,Z1158⟩,⟨(R Z1865 u108 108),Z5992,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2772,(R Z6855 u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z369 8),Z4155,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1329,Z5173,Z1329,Z1329⟩,⟨(R u103 Z2057 103),(R (R Z6206 u44 44) u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u49 Z2895 49),(R Z7127 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z615 u108 108),Z4384,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1471 29),(R Z5294 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R Z6490 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 Z3268 62),(R (R Z7547 u44 44) u108 108),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z986 u84 84),Z4675,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1654 u128 128),Z5649,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),Z6721,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3615,(R (R Z7669 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4051,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1199,(R Z5058 u79 79),Z1199,Z1199⟩,⟨Z1931,Z6032,Z1931,Z1931⟩,⟨(R u103 Z2819 103),Z6907,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z478,(R Z4198 u79 79),Z478,Z478⟩,⟨Z1363,(R Z5217 u79 79),Z1363,Z1363⟩,⟨(R u109 Z2122 109),Z6368,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u126 126),(R Z7237 u128 128),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z721 u80 80),Z4451,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),Z5449,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6542 u44 44) u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3393,Z7575,Z3393,Z3393⟩⟩,⟨⟨(R u20 Z1004 20),Z4907,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1735,Z5712,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6761,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3674,(R (R (R Z7717 u44 44) u108 108) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R (R Z7776 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1108,(R Z4932 u79 79),Z1108,Z1108⟩,⟨(R u103 Z1808 103),Z5797,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z6813,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z4094,Z292,Z292⟩,⟨Z1229,Z5097,Z1229,Z1229⟩,⟨Z1972,Z6086,Z1972,Z1972⟩,⟨Z2849,(R (R Z7002 u44 44) u108 108),Z2849,Z2849⟩⟩,⟨⟨Z511,(R Z4234 u79 79),Z511,Z511⟩,⟨Z1407,(R Z5246 u79 79),Z1407,Z1407⟩,⟨Z2209,(R (R Z6422 u44 44) u108 108),Z2209,Z2209⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z7377 u44 44) u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4527,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1532 93),Z5527,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z6606,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3527,(R (R Z7616 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R (R (R Z7831 u44 44) u108 108) u128 128),(R u65 Z67 65)⟩,⟨Z1137,Z4986,Z1137,Z1137⟩,⟨(R Z1843 u44 44),Z5960,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2731,Z6833,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z357 8),Z4131,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1304,Z5142,Z1304,Z1304⟩,⟨(R u103 Z2029 103),(R (R Z6142 u44 44) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2873,Z7089,Z2873,Z2873⟩⟩,⟨⟨Z565,Z4334,Z565,Z565⟩,⟨Z1442,(R Z5270 u79 79),Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z6460,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3216,Z7509,Z3216,Z3216⟩⟩,⟨⟨(R Z931 u84 84),Z4599,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),Z5594,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6656,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3574,(R (R Z7645 u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1170,Z5017,Z1170,Z1170⟩,⟨(R Z1869 u108 108),(R (R Z6002 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2781 u126 126),(R (R Z6863 u44 44) u108 108),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4167,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1336,Z5179,Z1336,Z1336⟩,⟨(R u103 Z2062 103),Z6226,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u113 Z2934 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4404,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1478 29),(R Z5302 u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2323 109),Z6502,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 Z3279 62),Z7552,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R u20 Z992 20),Z4691,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5659,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2525 49),Z6734,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,Z7673,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4062,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,(R Z5062 u79 79),Z1203,Z1203⟩,⟨Z1940,Z6050,Z1940,Z1940⟩,⟨(R u103 Z2823 103),Z6948,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z491,(R Z4204 u79 79),Z491,Z491⟩,⟨Z1374,(R Z5223 u79 79),Z1374,Z1374⟩,⟨(R Z2157 u44 44),Z6382,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3026 124),(R (R Z7265 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z750,Z4470,Z750,Z750⟩,⟨(R u93 Z1498 93),Z5468,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6550,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,Z7580,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z1008 20),Z4911,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1750,Z5724,Z1750,Z1750⟩,⟨(R u49 Z2577 49),Z6771,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3707,(R Z7726 u128 128),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R (R Z7741 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z4917,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z5739,Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R (R Z6799 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z4074,Z244,Z244⟩,⟨(R u20 Z1208 20),(R Z5068 u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1948,Z6062,Z1948,Z1948⟩,⟨(R u103 Z2833 103),Z6971,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z500,(R Z4212 u79 79),Z500,Z500⟩,⟨Z1382,(R Z5229 u79 79),Z1382,Z1382⟩,⟨(R Z2162 u44 44),(R Z6400 u128 128),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3032 124),(R (R Z7313 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4494,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5477,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2382,(R (R Z6573 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3462,(R Z7587 u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3767,(R (R (R Z7802 u44 44) u108 108) u128 128),Z35⟩,⟨Z1118,Z4960,Z1118,Z1118⟩,⟨Z1821,Z5813,Z1821,Z1821⟩,⟨(R u124 Z2659 124),Z6819,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z297 u72 72),Z4103,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5110,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2004 103),Z6114,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2855,(R (R Z7017 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z531,(R Z4240 u79 79),Z531,Z531⟩,⟨Z1412,(R Z5253 u79 79),Z1412,Z1412⟩,⟨Z2230,Z6432,Z2230,Z2230⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7491,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5546,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6630 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3534,(R Z7626 u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1145,Z4997,Z1145,Z1145⟩,⟨Z1850,Z5978,Z1850,Z1850⟩,⟨(R u62 Z2748 62),(R (R Z6841 u44 44) u108 108),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4142,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1316,Z5152,Z1316,Z1316⟩,⟨Z2044,Z6154,Z2044,Z2044⟩,⟨Z2885,Z7107,Z2885,Z2885⟩⟩,⟨⟨Z593,Z4354,Z593,Z593⟩,⟨Z1451,(R Z5278 u79 79),Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u61 61),Z6472,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3258 u128 128),(R Z7521 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u20 Z941 20),Z4620,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u16 Z1623 16),Z5613,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2513 113),Z6676,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R Z7659 u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z153 8) 20),Z3881,(R u20 (R u8 Z153 8) 20),(R u20 (R u8 Z153 8) 20)⟩,⟨Z1181,Z5038,Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z6012,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R (R (R Z6868 u44 44) u108 108) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4175,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z5209 u79 79),Z1354,Z1354⟩,⟨Z2073,Z6350,Z2073,Z2073⟩,⟨(R u62 Z2965 62),(R Z7169 u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u16 Z682 16),Z4426,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1487 93),Z5421,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6518,Z2329,Z2329⟩,⟨Z3326,Z7567,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z997 20),Z4707,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5688,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6742,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3649,(R Z7687 u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7749 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R Z4924 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1773,Z5749,Z1773,Z1773⟩,⟨(R u113 Z2603 113),(R Z6805 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4079,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5089,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z1962,Z6070,Z1962,Z1962⟩,⟨Z2842,Z6984,Z2842,Z2842⟩⟩,⟨⟨Z504,(R Z4218 u79 79),Z504,Z504⟩,⟨Z1386,(R Z5236 u79 79),Z1386,Z1386⟩,⟨(R Z2183 u108 108),Z6406,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3042,Z7332,Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4511,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6584,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3488,(R (R Z7598 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R (R Z7818 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1124,Z4969,Z1124,Z1124⟩,⟨Z1828,Z5849,Z1828,Z1828⟩,⟨(R u124 Z2668 124),Z6823,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z308 8),Z4118,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1254,Z5128,Z1254,Z1254⟩,⟨(R u103 Z2013 103),Z6124,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2862,Z7042,Z2862,Z2862⟩⟩,⟨⟨Z547,Z4314,Z547,Z547⟩,⟨Z1416,(R Z5259 u79 79),Z1416,Z1416⟩,⟨(R Z2237 u108 108),Z6444,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z3169 62),Z7496,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4551,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5567,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z6640 u44 44) u108 108),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3542,Z7635,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,Z5006,Z1152,Z1152⟩,⟨Z1857,Z5986,Z1857,Z1857⟩,⟨Z2757,Z6848,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z366 8),Z4148,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1323,Z5160,Z1323,Z1323⟩,⟨(R u8 Z2048 8),Z6190,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2890 u128 128),Z7113,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4370,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1460 u84 84),(R Z5284 u79 79),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),Z6480,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z7533,Z3263,Z3263⟩⟩,⟨⟨(R Z983 u84 84),Z4656,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1637,Z5638,Z1637,Z1637⟩,⟨(R u113 Z2517 113),Z6717,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,(R Z7666 u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z176,Z3885,Z176,Z176⟩,⟨Z1196,Z5047,Z1196,Z1196⟩,⟨Z1925,Z6024,Z1925,Z1925⟩,⟨(R u103 Z2816 103),Z6889,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z471,(R Z4194 u79 79),Z471,Z471⟩,⟨Z1358,(R Z5213 u79 79),Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z6358,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),Z7224,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4442,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),Z5438,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6538,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,(R (R Z7571 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z1001 20),Z4720,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6752,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3660,(R (R Z7713 u44 44) u108 108),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R (R (R Z7753 u44 44) u108 108) u128 128),(R u65 Z26 65)⟩,⟨Z1101,(R Z4928 u79 79),Z1101,Z1101⟩,⟨(R Z1791 u39 39),Z5779,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),Z6810,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z4086,Z282,Z282⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5093,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z1967,Z6080,Z1967,Z1967⟩,⟨Z2846,Z6993,Z2846,Z2846⟩⟩,⟨⟨Z508,(R Z4227 u79 79),Z508,Z508⟩,⟨Z1395,(R Z5241 u79 79),Z1395,Z1395⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,⟨(R u124 Z3082 124),(R Z7342 u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4518,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1528 93),Z5505,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6600 u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3509,(R (R Z7612 u44 44) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3814,(R (R Z7824 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1133,Z4980,Z1133,Z1133⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6829,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4123 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1287 93),Z5138,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2026 103),Z6132,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2867,Z7083,Z2867,Z2867⟩⟩,⟨⟨(R Z561 u79 79),Z4326,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u20 Z1427 20),(R Z5264 u79 79),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2297 45),Z6452,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7505 u44 44) u108 108),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z926,Z4567,Z926,Z926⟩,⟨(R u93 Z1580 93),Z5587,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3568,(R Z7642 u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,Z5012,Z1161,Z1161⟩,⟨(R Z1866 u108 108),Z5994,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2773,(R (R Z6856 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4162,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1330,Z5174,Z1330,Z1330⟩,⟨(R u103 Z2058 103),(R (R Z6208 u44 44) u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2921 113),Z7129,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4386,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),(R Z5297 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R Z6492 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3272,(R (R Z7549 u44 44) u108 108),Z3272,Z3272⟩⟩,⟨⟨Z988,Z4678,Z988,Z988⟩,⟨(R (R Z1655 u80 80) u128 128),Z5654,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2522,Z6723,Z2522,Z2522⟩,⟨Z3617,(R (R Z7670 u44 44) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4054 u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1200,(R Z5059 u79 79),Z1200,Z1200⟩,⟨Z1934,Z6034,Z1934,Z1934⟩,⟨Z2820,(R (R Z6910 u44 44) u108 108),Z2820,Z2820⟩⟩,⟨⟨Z486,(R Z4200 u79 79),Z486,Z486⟩,⟨Z1368,(R Z5218 u79 79),Z1368,Z1368⟩,⟨Z2133,(R (R Z6374 u44 44) u108 108),Z2133,Z2133⟩,⟨Z2999,(R (R Z7250 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z722,Z4452,Z722,Z722⟩,⟨(R u93 Z1495 93),Z5459,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3395,Z7576,Z3395,Z3395⟩⟩,⟨⟨(R u20 Z1005 20),Z4908,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1736,Z5719,Z1736,Z1736⟩,⟨Z2574,(R Z6763 u128 128),Z2574,Z2574⟩,⟨Z3675,Z7718,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R (R Z7777 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1111,(R Z4933 u79 79),Z1111,Z1111⟩,⟨(R u103 Z1809 103),Z5798,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z6814,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z293,Z4095,Z293,Z293⟩,⟨Z1231,Z5098,Z1231,Z1231⟩,⟨Z1973,Z6088,Z1973,Z1973⟩,⟨Z2851,Z7010,Z2851,Z2851⟩⟩,⟨⟨Z512,(R Z4235 u79 79),Z512,Z512⟩,⟨Z1408,(R Z5247 u79 79),Z1408,Z1408⟩,⟨(R Z2210 u44 44),(R (R Z6424 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7380 u44 44) u108 108),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4528,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1534 93),Z5536,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6608,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3528,(R (R (R Z7617 u44 44) u108 108) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7845 u128 128),(R u65 Z68 65)⟩,⟨Z1140,Z4987,Z1140,Z1140⟩,⟨(R Z1844 u44 44),Z5964,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2734,Z6834,Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4132,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1307,Z5143,Z1307,Z1307⟩,⟨Z2030,(R (R Z6144 u44 44) u108 108),Z2030,Z2030⟩,⟨Z2876,Z7095,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z566 16),Z4336,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 Z1443 124),(R Z5271 u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),Z6462,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3233 u61 61),(R Z7511 u128 128),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R Z932 u84 84),Z4603,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1592 93),Z5602,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6658,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,Z7646,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,Z5020,Z1171,Z1171⟩,⟨(R Z1870 u108 108),(R (R Z6004 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2782 u126 126),(R (R Z6864 u44 44) u108 108),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z376 8),Z4170,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1344,Z5182,Z1344,Z1344⟩,⟨(R u103 Z2064 103),Z6241,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u113 Z2939 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4406,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5303 u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),(R (R Z6506 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 Z3280 62),(R Z7556 u128 128),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u20 Z993 20),Z4694,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5666,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6735,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,(R Z7677 u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4066,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1204 8),(R Z5063 u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,⟨(R u103 Z2827 103),Z6959,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z492,(R Z4206 u79 79),Z492,Z492⟩,⟨Z1375,(R Z5224 u79 79),Z1375,Z1375⟩,⟨(R Z2158 u44 44),Z6384,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3028 124),(R (R Z7272 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z778 16),Z4471,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1499 93),Z5469,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6552,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R (R Z7581 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u20 Z1009 20),Z4912,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1755,Z5733,Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R (R Z6772 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3708,(R Z7729 u128 128),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7742,(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z4920,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5742,Z1762,Z1762⟩,⟨(R u49 Z2590 49),Z6800,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z4075,Z247,Z247⟩,⟨(R u8 Z1209 8),(R Z5069 u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1949,Z6064,Z1949,Z1949⟩,⟨Z2835,Z6974,Z2835,Z2835⟩⟩,⟨⟨Z501,(R Z4214 u79 79),Z501,Z501⟩,⟨Z1383,(R Z5230 u79 79),Z1383,Z1383⟩,⟨Z2170,Z6401,Z2170,Z2170⟩,⟨(R u124 Z3033 124),Z7320,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4495,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1505 29),Z5480,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z6574 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,(R (R Z7590 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7803,(R u1 Z39 1)⟩,⟨Z1119,Z4961,Z1119,Z1119⟩,⟨Z1822,Z5839,Z1822,Z1822⟩,⟨Z2660,Z6820,Z2660,Z2660⟩⟩,⟨⟨Z298,Z4104,Z298,Z298⟩,⟨(R Z1251 u72 72),Z5121,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2007 103),Z6118,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2856,(R (R (R Z7021 u44 44) u108 108) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z541,(R Z4250 u79 79),Z541,Z541⟩,⟨Z1413,(R Z5254 u79 79),Z1413,Z1413⟩,⟨Z2232,Z6434,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7492,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4538,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5547,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6632 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3536,(R Z7629 u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,Z4998,Z1146,Z1146⟩,⟨Z1851,Z5980,Z1851,Z1851⟩,⟨(R u62 Z2749 62),Z6842,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u8 Z363 8),Z4145,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1317,Z5153,Z1317,Z1317⟩,⟨(R u8 Z2045 8),Z6156,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2887 u128 128),Z7110,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z594,Z4356,Z594,Z594⟩,⟨(R u124 Z1452 124),(R Z5279 u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z6474,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3259 u128 128),(R (R Z7524 u44 44) u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z962,Z4651,Z962,Z962⟩,⟨(R u16 Z1625 16),Z5620,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2514 113),Z6680,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,(R (R Z7660 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3882,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1184,Z5042,Z1184,Z1184⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6014,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,Z6869,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z4186,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5210 u79 79),Z1355,Z1355⟩,⟨(R Z2082 u72 72),Z6352,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2970 u60 60),(R (R Z7181 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z696,Z4427,Z696,Z696⟩,⟨(R u93 Z1488 93),Z5422,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6520,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,Z7568,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z998 20),Z4708,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5689,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6743,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3652,(R (R Z7690 u44 44) u108 108),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R Z7750 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R Z4925 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1774,Z5756,Z1774,Z1774⟩,⟨(R u113 Z2604 113),Z6806,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4080,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u20 Z1214 20),Z5090,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1963,(R (R Z6074 u44 44) u108 108),Z1963,Z1963⟩,⟨Z2843,Z6987,Z2843,Z2843⟩⟩,⟨⟨Z505,(R Z4219 u79 79),Z505,Z505⟩,⟨Z1390,(R Z5237 u79 79),Z1390,Z1390⟩,⟨(R Z2184 u108 108),Z6408,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,(R (R Z7336 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z787 16),Z4514,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5495,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2395 45),Z6588,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3495,Z7599,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R (R Z7819 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1125,Z4973,Z1125,Z1125⟩,⟨Z1830,Z5853,Z1830,Z1830⟩,⟨(R u124 Z2671 124),Z6824,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4119,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),Z5132,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2022 103),Z6126,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2864,Z7055,Z2864,Z2864⟩⟩,⟨⟨Z548,Z4316,Z548,Z548⟩,⟨(R u20 Z1418 20),(R Z5261 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2238 u108 108),(R Z6445 u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7498,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z883,Z4552,Z883,Z883⟩,⟨(R u29 Z1567 29),Z5572,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z6641 u44 44) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3563,(R (R Z7636 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,Z5007,Z1154,Z1154⟩,⟨Z1860,Z5988,Z1860,Z1860⟩,⟨Z2763,(R (R Z6849 u44 44) u108 108),Z2763,Z2763⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4151,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1327,Z5161,Z1327,Z1327⟩,⟨(R u8 Z2049 8),Z6200,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2891 u128 128),(R (R Z7121 u44 44) u108 108),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4374,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),(R Z5292 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6488,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 Z3266 62),(R (R Z7539 u44 44) u108 108),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨(R Z984 u84 84),Z4659,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1643,Z5643,Z1643,Z1643⟩,⟨(R u113 Z2518 113),Z6719,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R (R Z7667 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z182,Z3886,Z182,Z182⟩,⟨Z1197,Z5050,Z1197,Z1197⟩,⟨Z1927,(R Z6028 u128 128),Z1927,Z1927⟩,⟨Z2817,Z6893,Z2817,Z2817⟩⟩,⟨⟨Z472,(R Z4195 u79 79),Z472,Z472⟩,⟨Z1359,(R Z5215 u79 79),Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z6362,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),(R (R Z7231 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4447,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1492 93),Z5443,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6540,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3339,Z7572,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4904 u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1723,Z5704,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3671,(R (R Z7714 u44 44) u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R (R Z7769 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1102,(R Z4930 u79 79),Z1102,Z1102⟩,⟨(R u103 Z1796 103),Z5782,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,Z4087,Z290,Z290⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5095,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z1969,Z6082,Z1969,Z1969⟩,⟨Z2847,(R (R Z6994 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z509,(R Z4228 u79 79),Z509,Z509⟩,⟨Z1401,(R Z5242 u79 79),Z1401,Z1401⟩,⟨(R Z2188 u108 108),Z6418,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3087 124),(R (R Z7355 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4519,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1529 93),Z5516,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),(R (R Z6601 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3510,(R (R Z7613 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R (R (R Z7826 u44 44) u108 108) u128 128),(R u65 Z65 65)⟩,⟨Z1134,Z4981,Z1134,Z1134⟩,⟨(R Z1839 u44 44),Z5956,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2713 113),Z6831,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z4124 u79 79),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u93 Z1292 93),Z5139,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),Z6136,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2870,Z7084,Z2870,Z2870⟩⟩,⟨⟨(R Z563 u79 79),Z4327,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u20 Z1430 20),(R Z5267 u79 79),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2298 45),Z6454,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7506,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z927,Z4588,Z927,Z927⟩,⟨(R u93 Z1581 93),Z5591,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6652 u44 44) u108 108) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3570,Z7643,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5015,Z1167,Z1167⟩,⟨Z1867,Z5996,Z1867,Z1867⟩,⟨Z2776,Z6857,Z2776,Z2776⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4163,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1332,Z5177,Z1332,Z1332⟩,⟨(R u103 Z2059 103),Z6216,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u113 Z2928 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4394,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R Z5298 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z6496,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3273,(R (R Z7550 u44 44) u108 108),Z3273,Z3273⟩⟩,⟨⟨(R u20 Z990 20),Z4679,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5656,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2523 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3619,(R (R Z7671 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z4055 u79 79),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1201,(R Z5060 u79 79),Z1201,Z1201⟩,⟨Z1936,Z6036,Z1936,Z1936⟩,⟨(R u103 Z2821 103),(R (R Z6925 u44 44) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z488,(R Z4202 u79 79),Z488,Z488⟩,⟨Z1369,(R Z5221 u79 79),Z1369,Z1369⟩,⟨Z2136,Z6378,Z2136,Z2136⟩,⟨Z3018,Z7251,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z729 16),Z4455,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1496 93),Z5460,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6546,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3397,(R Z7577 u128 128),Z3397,Z3397⟩⟩,⟨⟨(R u20 Z1006 20),Z4909,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1737,Z5720,Z1737,Z1737⟩,⟨Z2575,Z6765,Z2575,Z2575⟩,⟨Z3677,(R Z7722 u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R (R (R Z7781 u44 44) u108 108) u128 128),(R u65 Z31 65)⟩,⟨Z1114,(R Z4936 u79 79),Z1114,Z1114⟩,⟨Z1815,Z5803,Z1815,Z1815⟩,⟨Z2628,Z6815,Z2628,Z2628⟩⟩,⟨⟨(R Z294 u72 72),Z4096,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1236,Z5101,Z1236,Z1236⟩,⟨Z1974,Z6090,Z1974,Z1974⟩,⟨Z2852,Z7011,Z2852,Z2852⟩⟩,⟨⟨Z518,(R Z4236 u79 79),Z518,Z518⟩,⟨Z1409,(R Z5248 u79 79),Z1409,Z1409⟩,⟨(R Z2211 u44 44),Z6426,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R (R Z7382 u44 44) u108 108) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z796 16),Z4531,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨Z2435,Z6610,Z2435,Z2435⟩,⟨Z3530,Z7618,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,Z4991,Z1142,Z1142⟩,⟨Z1845,Z5974,Z1845,Z1845⟩,⟨(R u62 Z2736 62),(R Z6838 u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u8 Z359 8),Z4134,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1309,Z5144,Z1309,Z1309⟩,⟨Z2041,Z6146,Z2041,Z2041⟩,⟨Z2878,Z7096,Z2878,Z2878⟩⟩,⟨⟨Z567,Z4350,Z567,Z567⟩,⟨Z1445,(R Z5272 u79 79),Z1445,Z1445⟩,⟨(R u45 Z2305 45),(R (R Z6466 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3234 u61 61),Z7513,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z933 u84 84),Z4606,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1594 93),Z5603,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6664,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3577,(R Z7651 u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1172,Z5023,Z1172,Z1172⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R Z2784 u126 126),(R (R Z6865 u44 44) u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4171,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5183,Z1347,Z1347⟩,⟨Z2067,(R (R Z6268 u44 44) u108 108),Z2067,Z2067⟩,⟨Z2942,(R (R Z7153 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4418,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5306 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,Z7558,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z994 20),Z4695,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5667,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6737,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,Z7679,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4070,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1205,(R Z5064 u79 79),Z1205,Z1205⟩,⟨Z1945,Z6054,Z1945,Z1945⟩,⟨(R u103 Z2829 103),Z6960,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z496,(R Z4207 u79 79),Z496,Z496⟩,⟨Z1376,(R Z5225 u79 79),Z1376,Z1376⟩,⟨(R Z2159 u44 44),Z6386,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3029 124),(R (R Z7275 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4476,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1500,Z5472,Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6554,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,Z7582,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z1010 20),Z4914,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1756,Z5734,Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6793,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3710,Z7733,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3721,Z7743,(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z4922 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z5743,Z1763,Z1763⟩,⟨(R u49 Z2591 49),Z6801,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z251 8),Z4076,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u8 Z1211 8),(R Z5072 u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1950,Z6066,Z1950,Z1950⟩,⟨Z2840,Z6976,Z2840,Z2840⟩⟩,⟨⟨Z502,(R Z4215 u79 79),Z502,Z502⟩,⟨Z1384,(R Z5231 u79 79),Z1384,Z1384⟩,⟨Z2179,Z6402,Z2179,Z2179⟩,⟨(R u124 Z3034 124),(R (R Z7325 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4496,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1506 29),Z5489,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3464,Z7594,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R Z7807 u128 128),(R u1 Z40 1)⟩,⟨Z1121,Z4962,Z1121,Z1121⟩,⟨Z1824,Z5843,Z1824,Z1824⟩,⟨(R u124 Z2662 124),Z6821,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z299 u72 72),Z4106,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5122,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2009 103),Z6120,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2858,Z7027,Z2858,Z2858⟩⟩,⟨⟨Z542,(R Z4251 u79 79),Z542,Z542⟩,⟨Z1414,(R Z5257 u79 79),Z1414,Z1414⟩,⟨Z2235,Z6436,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7494 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4539,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z6634 u44 44) u108 108),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3538,(R Z7631 u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,Z5003,Z1147,Z1147⟩,⟨Z1854,Z5982,Z1854,Z1854⟩,⟨Z2750,Z6843,Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4146,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1321,Z5156,Z1321,Z1321⟩,⟨(R u8 Z2046 8),Z6184,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2888 u128 128),(R (R Z7111 u44 44) u108 108),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z599,Z4366,Z599,Z599⟩,⟨(R u124 Z1455 124),(R Z5280 u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6476,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3260 u128 128),Z7528,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z979,Z4654,Z979,Z979⟩,⟨(R u16 Z1626 16),Z5621,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2515 113),(R Z6688 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3593,Z7661,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3883,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1193,Z5043,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6016,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),(R Z6873 u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z455,Z4187,Z455,Z455⟩,⟨Z1356,(R Z5211 u79 79),Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z6354,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),Z7212,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z714,Z4428,Z714,Z714⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6528,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3333,Z7569,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z999 20),Z4718,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6750,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3653,(R (R Z7698 u44 44) u108 108),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R (R Z7751 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1091,(R Z4926 u79 79),Z1091,Z1091⟩,⟨(R Z1788 u39 39),Z5757,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),Z6807,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z4082,Z267,Z267⟩,⟨(R u8 Z1215 8),Z5091,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1965,(R (R Z6076 u44 44) u108 108),Z1965,Z1965⟩,⟨Z2844,Z6989,Z2844,Z2844⟩⟩,⟨⟨Z506,(R Z4220 u79 79),Z506,Z506⟩,⟨Z1393,(R Z5238 u79 79),Z1393,Z1393⟩,⟨(R Z2185 u108 108),Z6410,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,Z7338,Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4515,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5499,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2398 45),Z6592,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3496,Z7606,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R (R (R Z7822 u44 44) u108 108) u128 128),(R u65 Z62 65)⟩,⟨Z1127,Z4974,Z1127,Z1127⟩,⟨Z1831,Z5859,Z1831,Z1831⟩,⟨(R Z2677 u84 84),Z6826,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 Z345 103),Z4120,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z5133,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2024 103),Z6128,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2865,Z7056,Z2865,Z2865⟩⟩,⟨⟨(R Z559 u79 79),Z4318,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u20 Z1421 20),(R Z5262 u79 79),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2239 u108 108),(R Z6448 u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z7500 u128 128),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u20 Z894 20),Z4556,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1568 29),Z5577,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3564,Z7637,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,Z5008,Z1155,Z1155⟩,⟨Z1863,Z5990,Z1863,Z1863⟩,⟨Z2764,Z6850,Z2764,Z2764⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4152,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1328,Z5164,Z1328,Z1328⟩,⟨(R u8 Z2050 8),Z6202,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2892 u128 128),Z7122,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4378,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),(R Z5293 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z6489 u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 Z3267 62),(R (R Z7546 u44 44) u108 108),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R Z985 u84 84),Z4671,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1653 u80 80),Z5646,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2519 113),Z6720,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,(R (R Z7668 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4050,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1198,Z5053,Z1198,Z1198⟩,⟨Z1930,Z6030,Z1930,Z1930⟩,⟨Z2818,Z6896,Z2818,Z2818⟩⟩,⟨⟨Z475,(R Z4196 u79 79),Z475,Z475⟩,⟨Z1360,(R Z5216 u79 79),Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z6366,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),Z7233,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4450,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),Z5444,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R (R Z6541 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3392,Z7573,Z3392,Z3392⟩⟩,⟨⟨(R u20 Z1003 20),Z4906,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1733,Z5711,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6759,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3672,(R (R Z7715 u44 44) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,Z7770,(R u65 Z28 65)⟩,⟨Z1107,(R Z4931 u79 79),Z1107,Z1107⟩,⟨(R u103 Z1797 103),Z5785,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2615 113),Z6812,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z291,Z4088,Z291,Z291⟩,⟨(R u8 Z1221 8),Z5096,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1971,Z6084,Z1971,Z1971⟩,⟨Z2848,Z6995,Z2848,Z2848⟩⟩,⟨⟨Z510,(R Z4231 u79 79),Z510,Z510⟩,⟨Z1406,(R Z5243 u79 79),Z1406,Z1406⟩,⟨Z2189,Z6420,Z2189,Z2189⟩,⟨(R u124 Z3093 124),(R (R Z7370 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4526,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1531 93),Z5521,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6604 u44 44) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3515,(R (R Z7615 u44 44) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R (R (R Z7829 u44 44) u108 108) u128 128),(R u65 Z66 65)⟩,⟨Z1135,Z4985,Z1135,Z1135⟩,⟨(R Z1840 u44 44),Z5958,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2720 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4130,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1293 93),Z5141,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2028 103),Z6138,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2872,(R (R Z7088 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R Z564 u79 79),Z4332,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1440,(R Z5268 u79 79),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6456,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,Z7507,Z3211,Z3211⟩⟩,⟨⟨(R Z930 u84 84),Z4595,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1583 93),Z5593,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z6654,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,Z7644,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1169,Z5016,Z1169,Z1169⟩,⟨(R Z1868 u108 108),Z5998,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2779,Z6858,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z372 8),Z4164,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1335,Z5178,Z1335,Z1335⟩,⟨(R u103 Z2061 103),Z6218,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2933 113),Z7132,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5299 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6500,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3278 62),(R (R (R Z7551 u44 44) u108 108) u128 128),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨(R u20 Z991 20),Z4680,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5658,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),Z6726,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,(R (R (R Z7672 u44 44) u108 108) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z4056 u79 79),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u20 Z1202 20),(R Z5061 u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨Z2822,Z6947,Z2822,Z2822⟩⟩,⟨⟨Z489,(R Z4203 u79 79),Z489,Z489⟩,⟨Z1370,(R Z5222 u79 79),Z1370,Z1370⟩,⟨Z2156,Z6380,Z2156,Z2156⟩,⟨(R Z3023 u60 60),(R (R Z7258 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z733 16),Z4466,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u93 Z1497 93),Z5467,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6548,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,Z7578,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z1007 20),Z4910,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1749,Z5721,Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z6766,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3679,Z7724,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R (R Z7797 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1116,Z4955,Z1116,Z1116⟩,⟨Z1818,Z5807,Z1818,Z1818⟩,⟨(R u20 Z2647 20),(R Z6817 u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z295 u72 72),Z4099,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1242,Z5105,Z1242,Z1242⟩,⟨Z1975,Z6094,Z1975,Z1975⟩,⟨Z2853,Z7012,Z2853,Z2853⟩⟩,⟨⟨Z519,(R Z4238 u79 79),Z519,Z519⟩,⟨Z1410,(R Z5249 u79 79),Z1410,Z1410⟩,⟨(R Z2212 u44 44),Z6428,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7489,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4534,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1554 29),Z5538,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2455 16),Z6618,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3531,(R Z7622 u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1143,Z4992,Z1143,Z1143⟩,⟨Z1847,Z5976,Z1847,Z1847⟩,⟨(R u62 Z2742 62),Z6839,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u8 Z360 8),Z4138,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1310,Z5147,Z1310,Z1310⟩,⟨Z2042,Z6148,Z2042,Z2042⟩,⟨Z2879,Z7101,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z570 16),Z4351,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 Z1446 124),(R Z5273 u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2306 45),(R (R Z6468 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3235 u61 61),Z7516,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z934,Z4608,Z934,Z934⟩,⟨(R Z1604 u79 79),Z5604,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2511 113),(R Z6672 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3578,(R (R Z7653 u44 44) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z1173,Z5024,Z1173,Z1173⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6008,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2785 u126 126),(R (R Z6866 u44 44) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5186,Z1348,Z1348⟩,⟨Z2068,Z6272,Z2068,Z2068⟩,⟨Z2946,(R (R (R Z7157 u44 44) u108 108) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4420,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5309 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6512,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,(R Z7560 u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z995 20),Z4696,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5675,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6740,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,(R Z7681 u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4071,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1206 20),(R Z5066 u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1946,Z6056,Z1946,Z1946⟩,⟨(R u103 Z2830 103),Z6963,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z497,(R Z4210 u79 79),Z497,Z497⟩,⟨Z1380,(R Z5226 u79 79),Z1380,Z1380⟩,⟨(R Z2160 u44 44),Z6388,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z3030 124),(R (R (R Z7277 u44 44) u108 108) u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4479,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1501 29),Z5475,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6556,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z1014 20),Z4915,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1759,Z5737,Z1759,Z1759⟩,⟨(R u49 Z2586 49),Z6794,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3715,(R (R Z7734 u44 44) u108 108),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27668 ok27668)
