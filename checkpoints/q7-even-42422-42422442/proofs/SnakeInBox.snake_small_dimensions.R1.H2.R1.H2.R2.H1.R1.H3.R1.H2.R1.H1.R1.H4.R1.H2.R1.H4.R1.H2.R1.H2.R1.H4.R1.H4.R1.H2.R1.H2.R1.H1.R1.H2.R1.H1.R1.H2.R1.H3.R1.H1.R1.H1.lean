import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s21794 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7527136367765052981292) (lf 155653) (lf 155653)) (node (lf 11611234469) (lf 1153022668803866632) (lf 11611234469) (lf 11611234469)) (node (lf 7449747527) (lf 9076870049835984470086) (lf 7449747527) (lf 7449747527)) (lf 139104664461525)) (node (node (lf 1006739467) (lf 127553751810056) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 1071938082556870676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076798002144061571222) (lf 3211529)) (node (node (lf 954862087049461892) (lf 1130517866685792292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056383) (lf 936856480001851424) (lf 2056383) (lf 2056383)) (lf 1826911) (lf 3391835)) (node (node (lf 972878684850667668) (lf 127557845606488) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 126457260597382) (lf 1099005863434027044) (lf 126457260597382) (lf 126457260597382)) (lf 16040911047) (lf 105563719991326))) (node (node (node (lf 2483134469) (lf 100067638165556) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 8781713103371979554824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206733) (lf 1108013066178445400) (lf 15101206733) (lf 15101206733)) (lf 135805928259766)) (node (node (lf 918828891447050372) (lf 1062934733606715404) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 9076861015148939018260) (lf 105015777091751) (lf 105015777091751)) (lf 123709622509781) (lf 3473695)) (node (node (lf 118208171548823) (lf 1130534359494672422) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 127557845057568) (lf 12685058221) (lf 12685058221)) (lf 12986944728738332016672) (lf 3457393)) (node (node (lf 999903581552459926) (lf 17181769883) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 110514274869385) (lf 1044953871946547238) (lf 110514274869385) (lf 110514274869385)) (lf 15772246187) (lf 105564793733166))) (node (node (node (lf 1006706695) (lf 7896107283534492270646) (lf 1006706695) (lf 1006706695)) (node (lf 1581229) (lf 891790796242812942) (lf 1581229) (lf 1581229)) (node (lf 119311307530437) (lf 1153056760509939822) (lf 119311307530437) (lf 119311307530437)) (lf 14020088513050675347548)) (node (node (lf 1155209) (lf 882790749048438804) (lf 1155209) (lf 1155209)) (node (lf 4362543159) (lf 8781532967083465801750) (lf 4362543159) (lf 4362543159)) (lf 761939) (lf 3359031)) (node (node (lf 18143619768341) (lf 1130537659237564472) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 140753863868448) (lf 1581121) (lf 1581121)) (lf 1892581) (lf 3539325)) (node (node (lf 125356406571173) (lf 6789068426640514777096) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107668906121) (lf 1108013064030961720) (lf 128107668906121) (lf 128107668906121)) (lf 1135037413930401964) (lf 117660629778496))) (node (node (node (lf 11208417415) (lf 117661435084876) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740197) (lf 8781587005880947834894) (lf 101716973740197) (lf 101716973740197)) (lf 1761367) (lf 17249042656)) (node (node (lf 46732801155093) (lf 140747891458070) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717040857240) (lf 127554354970656) (lf 101717040857240) (lf 101717040857240)) (lf 2056395) (lf 3342661)) (node (node (lf 48930482233353) (lf 1062958374113345606) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840344261) (lf 7674737337554715590692) (lf 125907840344261) (lf 125907840344261)) (lf 16443613413) (lf 94568200896536)) (node (node (lf 3825524745) (lf 127552475889672) (lf 3825524745) (lf 3825524745)) (node (lf 59928820162573) (lf 9076861041537218084932) (lf 59928820162573) (lf 59928820162573)) (lf 7852679251) (lf 138552827412566)))) (node (node (node (node (lf 1138821) (lf 112161729380396) (lf 1138821) (lf 1138821)) (node (lf 12684992677) (lf 1044943974328483848) (lf 12684992677) (lf 12684992677)) (node (lf 7449665551) (lf 1062977069367787600) (lf 7449665551) (lf 7449665551)) (lf 1135041812513980628)) (node (node (lf 11476787339) (lf 1071941932593037320) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 7969822183543728963604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332287348821) (lf 3178765)) (node (node (lf 47830836387863) (lf 1062939682415673380) (lf 47830836387863) (lf 47830836387863)) (node (lf 1400987) (lf 1107993268392067104) (lf 1400987) (lf 1400987)) (lf 778327) (lf 3440993)) (node (node (lf 253979) (lf 1130534362850115672) (lf 253979) (lf 253979)) (node (lf 44535120453701) (lf 1153051257985663012) (lf 44535120453701) (lf 44535120453701)) (lf 15503777959) (lf 123155906297886))) (node (node (node (lf 9463472261) (lf 9298023803242437673012) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 1153052355618258952) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1071986469256413292) (lf 14430150867) (lf 14430150867)) (lf 7986913369)) (node (node (lf 3154370575) (lf 828747553117241358) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 972859988789952534) (lf 135802102669479) (lf 135802102669479)) (lf 123709622509721) (lf 3195173)) (node (node (lf 100615985488019) (lf 1130538757541249062) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592303) (lf 140751984590880) (lf 4362592303) (lf 4362592303)) (lf 141302345490641) (lf 3309943)) (node (node (lf 53328528793625) (lf 1099008061853302892) (lf 53328528793625) (lf 53328528793625)) (node (lf 128107668906183) (lf 9076861025044543668262) (lf 128107668906183) (lf 128107668906183)) (lf 8389501005) (lf 105565196386356))) (node (node (node (lf 1543626759) (lf 7527172407557188288576) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 140747018076174) (lf 12282405043) (lf 12282405043)) (lf 134705007239381) (lf 114852565098911132447113276)) (node (node (lf 114358739894408) (lf 127553751908372) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362543157) (lf 8781587010278994346006) (lf 4362543157) (lf 4362543157)) (lf 1827037) (lf 3375425)) (node (node (lf 18143619768329) (lf 1130522266879852612) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047669792) (lf 1044926384021225508) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 1990887) (lf 105563317338136)) (node (node (lf 1368103) (lf 1153002877594271752) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 8707755023276515573828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040935654) (lf 112163608428616))) (node (node (node (lf 1122313) (lf 698136016694919176) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 1071984264193359886) (lf 134702322573477) (lf 134702322573477)) (lf 65426781003847) (lf 17248813248)) (node (node (lf 10182981059645284720644) (lf 15570526240) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 499755) (lf 828753594659684384) (lf 499755) (lf 499755)) (lf 6510321749) (lf 3293511)) (node (node (lf 84122774184073) (lf 1130537660177088582) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377182341) (lf 9002902910864219226148) (lf 125908377182341) (lf 125908377182341)) (lf 16443547813) (lf 7896017195049270280216)) (node (node (lf 3154468875) (lf 7674584199774221926408) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082885) (lf 8781587036667273412678) (lf 114912724082885) (lf 114912724082885)) (lf 16577880275) (lf 95668115193886)))) (node (node (node (node (lf 1204363) (lf 98967723868206) (lf 1204363) (lf 1204363)) (node (lf 15906349229) (lf 8781587002582412951560) (lf 15906349229) (lf 15906349229)) (node (lf 663629) (lf 140753059315792) (lf 663629) (lf 663629)) (lf 1135041811574325428)) (node (node (lf 1207006482449645572) (lf 1107970729612066824) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 65424633159703) (lf 1044942875622146068) (lf 65424633159703) (lf 65424633159703)) (lf 53332287348761) (lf 3162383)) (node (node (lf 84023517438318590189256710) (lf 828753601303609382) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575925) (lf 1107994367903711264) (lf 4362575925) (lf 4362575925)) (lf 15101321375) (lf 3539297)) (node (node (lf 1302559) (lf 129757942603884) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 8781478932684030279718) (lf 44535120453641) (lf 44535120453641)) (lf 128108541542600) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 109963242962996) (lf 10000375941) (lf 10000375941)) (node (lf 12819226767) (lf 1062926485121400844) (lf 12819226767) (lf 12819226767)) (node (lf 14430134419) (lf 140753462165614) (lf 14430134419) (lf 14430134419)) (lf 1693418338862694456)) (node (node (lf 10671480967) (lf 1130517865209397262) (lf 10671480967) (lf 10671480967)) (node (lf 135801968320663) (lf 7305649325995941199894) (lf 135801968320663) (lf 135801968320663)) (lf 119311307448473) (lf 3309863)) (node (node (lf 118209782210711) (lf 1130517868027969592) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 17181769760) (lf 4228243487) (lf 4228243487)) (lf 1013431976714764496) (lf 3506553)) (node (node (lf 1297089471455674392) (lf 1130537662861443182) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 128107132035269) (lf 8781541992974418231352) (lf 128107132035269) (lf 128107132035269)) (lf 139104127639725) (lf 138550545711156))) (node (node (node (lf 4765048839) (lf 117660629778496) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 1044925283033186318) (lf 16308953267) (lf 16308953267)) (lf 134705007206597) (lf 141304224653501)) (node (node (lf 5570224147) (lf 1130534358286712852) (lf 5570224147) (lf 5570224147)) (node (lf 532537) (lf 1108013061749260310) (lf 532537) (lf 532537)) (lf 1810587) (lf 3506497)) (node (node (lf 48929945346057) (lf 1130533261996294212) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248559289) (lf 7674674287159932289060) (lf 17248559289) (lf 17248559289)) (lf 7852630117) (lf 1245208)) (node (node (lf 10847144912193109417990) (lf 1044917586049024008) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 630859) (lf 1044953873959813188) (lf 630859) (lf 630859)) (lf 16040902830) (lf 1638472))) (node (node (node (lf 10268778631) (lf 1130494775062216712) (lf 10268778631) (lf 10268778631)) (node (lf 101716973625493) (lf 1153052356020912142) (lf 101716973625493) (lf 101716973625493)) (lf 122610110881943) (lf 3195139)) (node (node (lf 99516071190661) (lf 138004682096672) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 1107976775717404704) (lf 1564861) (lf 1564861)) (lf 8389369941) (lf 3408207)) (node (node (lf 119307280507017) (lf 127557308735568) (lf 119307280507017) (lf 119307280507017)) (node (lf 1026937276696404100) (lf 8707800041680603316260) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449927719) (lf 109961363914776)) (node (node (lf 15772000427) (lf 7674593206973476683784) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 9076770970644182138950) (lf 130306960629957) (lf 130306960629957)) (lf 8389566579) (lf 7379562407478526738462)))) (node (node (node (node (lf 1409359877) (lf 105564793733166) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 1062977064535949320) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1153052360450097232) (lf 5436448841) (lf 5436448841)) (lf 13798700558169410289718)) (node (node (lf 13758472331) (lf 85221546655756) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407757334) (lf 1044949472692011028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5973385289) (lf 3277079)) (node (node (lf 100615582834835) (lf 127554490163238) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107765) (lf 1062963868517138464) (lf 8389107765) (lf 8389107765)) (lf 53332287299617) (lf 3285391)) (node (node (lf 86441664369572064459407374) (lf 134155989114996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933166948361) (lf 8781532975879558823974) (lf 48933166948361) (lf 48933166948361)) (lf 7449976939) (lf 116559775957036))) (node (node (node (lf 13221666949) (lf 7379562420672666271798) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 7674584201973245181964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 9076870070726705397868) (lf 64327403610181) (lf 64327403610181)) (lf 2072827)) (node (node (lf 1171597) (lf 1071941932995690510) (lf 1171597) (lf 1171597)) (node (lf 9076653868811560468630) (lf 1044936278686498838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 977398781112287384) (lf 3359023)) (node (node (lf 7896026202252887867526) (lf 1062950677531951160) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292335) (lf 1099009158747635744) (lf 12819292335) (lf 12819292335)) (lf 1153045214430691536) (lf 3391869)) (node (node (lf 10773348927599370608644) (lf 8781280757807751200776) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 128106595131529) (lf 8781623057767711047736) (lf 128106595131529) (lf 128106595131529)) (lf 139104127393965) (lf 1490998))) (node (node (node (lf 13355786375) (lf 116561655005256) (lf 13355786375) (lf 13355786375)) (node (lf 31339638464533) (lf 1044936278149627918) (lf 31339638464533) (lf 31339638464533)) (lf 9003002018649834406036) (lf 9445872513900345000124)) (node (node (lf 14161207443) (lf 127553751924758) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974297) (lf 747687700647411744) (lf 101717107974297) (lf 101717107974297)) (lf 1826971) (lf 3195205)) (node (node (lf 31337759285257) (lf 1130517868967493702) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953868503918762827780) (lf 7305793448880598712356) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15906709733) (lf 8264852997332330070040)) (node (node (lf 126455515504774) (lf 747672307484590088) (lf 126455515504774) (lf 126455515504774)) (node (lf 128656552321162) (lf 1071984267817238596) (lf 128656552321162) (lf 128656552321162)) (lf 202317522370640) (lf 1671244))) (node (node (node (lf 110511187370117) (lf 1130512367248523272) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702859460773) (lf 1153003977911222292) (lf 134702859460773) (lf 134702859460773)) (lf 122609976533143) (lf 3449251)) (node (node (lf 810731505810817156) (lf 17181138976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2056381) (lf 127555697311776) (lf 2056381) (lf 2056381)) (lf 16980386013) (lf 3359063)) (node (node (lf 119309428007061) (lf 1130534362313244752) (lf 119309428007061) (lf 119309428007061)) (node (lf 12027736550504451858438) (lf 1153035864822644772) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577798375) (lf 138548666662936)) (node (node (lf 1053937981860438154) (lf 7674674271766769500168) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707800064226900869260) (lf 1108013064970485830) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 112434676543674628493180980) (lf 112160789856286))))) (node (node (node (node (node (lf 155659) (lf 7896071249239915102252) (lf 155659) (lf 155659)) (node (lf 11611234445) (lf 1044942874816839688) (lf 11611234445) (lf 11611234445)) (node (lf 5436399631) (lf 1153052359779008582) (lf 5436399631) (lf 5436399631)) (lf 139104664461493)) (node (node (lf 9597722763) (lf 138004279656456) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 1107966880112705556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076770979996205891734) (lf 3227913)) (node (node (lf 954862087250813060) (lf 972867689868099620) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1466539) (lf 127556502716448) (lf 1466539) (lf 1466539)) (lf 6510338135) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 138004280311896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1035945575462789254) (lf 1108013062688784420) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040911015) (lf 112160789856286))) (node (node (node (lf 4630618117) (lf 7527136372163099492404) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 9076861008551869251592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101206729) (lf 8781713147352444665944) (lf 15101206729) (lf 15101206729)) (lf 135805928128694)) (node (node (lf 1171471) (lf 1130534357749841932) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 1153052356423565332) (lf 105015777091735) (lf 105015777091735)) (lf 119311441764553) (lf 3522847)) (node (node (lf 100615582834823) (lf 1098969578946330662) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091061) (lf 1062968266563715104) (lf 16980091061) (lf 16980091061)) (lf 12986944727638820388896) (lf 3482023)) (node (node (lf 999903581552459918) (lf 17181925608) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 119311039013063) (lf 1062977066549215270) (lf 119311039013063) (lf 119311039013063)) (lf 9224444023324234301610) (lf 112161863598126))) (node (node (node (lf 1543577607) (lf 109963377180726) (lf 1543577607) (lf 1543577607)) (node (lf 12886327468) (lf 127552878542862) (lf 12886327468) (lf 12886327468)) (lf 134704738771155) (lf 14020088513050675347516)) (node (node (lf 14026907785) (lf 891797948303196180) (lf 14026907785) (lf 14026907785)) (node (lf 466999) (lf 1044943975268007958) (lf 466999) (lf 466999)) (lf 761931) (lf 3506487)) (node (node (lf 13745439023113) (lf 1130538758749208632) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702584) (lf 140753998102560) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925349) (lf 3383707)) (node (node (lf 125355869642884) (lf 7969660047360073564168) (lf 125355869642884) (lf 125355869642884)) (node (lf 8560262142083443769540) (lf 140753059119160) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1135037413527748780) (lf 123158187999296))) (node (node (node (lf 13355901063) (lf 123158993305676) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 9076734911060837531662) (lf 101716973740181) (lf 101716973740181)) (lf 65426915254343) (lf 17249042624)) (node (node (lf 10182981044251920580612) (lf 90170355646496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105565532897432) (lf 1071946878649925664) (lf 105565532897432) (lf 105565532897432)) (lf 1663131) (lf 3162439)) (node (node (lf 48932092911641) (lf 1130533262130511942) (lf 48932092911641) (lf 48932092911641)) (node (lf 112713432342661) (lf 7969885242734605287460) (lf 112713432342661) (lf 112713432342661)) (lf 15906676933) (lf 7895990173451506008088)) (node (node (lf 3825508361) (lf 1071931485487104008) (lf 3825508361) (lf 3825508361)) (node (lf 59928551661581) (lf 1153051260133146692) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691) (lf 1753174)))) (node (node (node (node (lf 1204357) (lf 117659287601196) (lf 1204357) (lf 1204357)) (node (lf 11611185293) (lf 8707754990291166740488) (lf 11611185293) (lf 11611185293)) (node (lf 12322920488879407054862) (lf 1071984268622544976) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1135041812513980596)) (node (node (lf 13624270987) (lf 1130534357481406472) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 1044936278552281108) (lf 1499191) (lf 1499191)) (lf 5973401685) (lf 3195149)) (node (node (lf 47830836371475) (lf 1098968479434702884) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056363) (lf 936857579513495584) (lf 2056363) (lf 2056363)) (lf 6376054815) (lf 3473761)) (node (node (lf 1302683) (lf 140751984590875) (lf 1302683) (lf 1302683)) (node (lf 48933166964805) (lf 1153052357497307172) (lf 48933166964805) (lf 48933166964805)) (lf 9076870068535266164902) (lf 138549069316126))) (node (node (node (lf 10000343173) (lf 105565196386356) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 882782497342226444) (lf 12819226791) (lf 12819226791)) (node (lf 16309199059) (lf 1099008067020685420) (lf 16309199059) (lf 16309199059)) (lf 7986913337)) (node (node (lf 9961448981879698046982) (lf 1130511268139532302) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802102669463) (lf 127553415413782) (lf 135802102669463) (lf 135802102669463)) (lf 119311441666201) (lf 3309861)) (node (node (lf 118208171532435) (lf 140748629696550) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 130857453862944) (lf 4362592287) (lf 4362592287)) (lf 123709890961617) (lf 3375481)) (node (node (lf 53330676293663) (lf 1130537662727225452) (lf 53330676293663) (lf 53330676293663)) (node (lf 119310502125705) (lf 1153052357631524902) (lf 119310502125705) (lf 119310502125705)) (lf 8389500973) (lf 109963242962996))) (node (node (node (lf 2617368583) (lf 109964048269376) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 7305649321597894688782) (lf 12148170899) (lf 12148170899)) (lf 134704738771141) (lf 141304224719085)) (node (node (lf 1204243) (lf 138004279754772) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 1044953870872805398) (lf 3825639449) (lf 3825639449)) (lf 1810643) (lf 3408193)) (node (node (lf 31338296188951) (lf 127556503429188) (lf 31338296188951) (lf 31338296188951)) (node (lf 1441187618913452064) (lf 8781397866791225835556) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 1990891) (lf 112160387203096)) (node (node (lf 3691372583) (lf 675614713043927048) (lf 3691372583) (lf 3691372583)) (node (lf 8560262142083443769480) (lf 8781541999571487998020) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 131407344877742) (lf 116561655005256))) (node (node (node (lf 1677795333) (lf 698140414741495816) (lf 1677795333) (lf 1677795333)) (node (lf 134702322573461) (lf 1108013061212389390) (lf 134702322573461) (lf 134702322573461)) (lf 65426780905495) (lf 141304157438144)) (node (node (lf 99516071190675) (lf 16846225440) (lf 99516071190675) (lf 99516071190675)) (node (lf 516147) (lf 891803990382395424) (lf 516147) (lf 516147)) (lf 6510321741) (lf 3342663)) (node (node (lf 101715094462613) (lf 1130538759688732742) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026937276964864197) (lf 9076689887159191650340) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15369543845) (lf 100065759117336)) (node (node (lf 7181033515) (lf 1044925282630533128) (lf 7181033515) (lf 7181033515)) (node (lf 112713566560397) (lf 9076734941847163109446) (lf 112713566560397) (lf 112713566560397)) (lf 16309182643) (lf 6715425577628246376478)))) (node (node (node (node (lf 80273610948740) (lf 100067235512366) (lf 80273610948740) (lf 80273610948740)) (node (lf 15906218125) (lf 1044953869933281288) (lf 15906218125) (lf 15906218125)) (node (lf 663625) (lf 8781713142954398154832) (lf 663625) (lf 663625)) (lf 2023543)) (node (node (lf 9887797121270128132100) (lf 1130538755527983112) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855654) (lf 8781532965983954173972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5973401673) (lf 3195157)) (node (node (lf 84023517546404981246148614) (lf 1130517866820010022) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 140750776483872) (lf 4362575917) (lf 4362575917)) (lf 14967038111) (lf 3162467)) (node (node (lf 18144022421519) (lf 138004548878444) (lf 18144022421519) (lf 18144022421519)) (node (lf 48933166964745) (lf 9076626837863919976486) (lf 48933166964745) (lf 48933166964745)) (lf 128108541542600) (lf 100067101294636))) (node (node (node (lf 11074117765) (lf 7822338320538517733428) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 1071933684510359564) (lf 16040583343) (lf 16040583343)) (node (lf 16309182611) (lf 1108019664321953908) (lf 16309182611) (lf 16309182611)) (lf 206716105588792)) (node (node (lf 11745222791) (lf 127553751859214) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 7674584207470803320854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709622395033) (lf 3326247)) (node (node (lf 6715326495144419672198) (lf 1130522266074546232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575607) (lf 1071986461069115424) (lf 12953575607) (lf 12953575607)) (lf 1153045214564942040) (lf 3539321)) (node (node (lf 10625756967207516225560) (lf 1130538762373087342) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 114912455598217) (lf 1044949475107930168) (lf 114912455598217) (lf 114912455598217)) (lf 130307900154029) (lf 1474612))) (node (node (node (lf 9597689991) (lf 138551351017536) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 8781388847497343172622) (lf 16308920467) (lf 16308920467)) (lf 134704470204565) (lf 139104664527037)) (node (node (lf 10134659219) (lf 1130537656821645332) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 140753058840598) (lf 4362543129) (lf 4362543129)) (lf 1827027) (lf 3522881)) (node (node (lf 18143619751945) (lf 1130534361507938372) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231151800) (lf 1044936279626022948) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315693637) (lf 7084261376612771282968)) (node (node (lf 100617059360903) (lf 8781325793804024987656) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 8707836088069808390212) (lf 15772262603) (lf 15772262603)) (lf 131407344877742) (lf 116561923440716))) (node (node (node (lf 13490004103) (lf 828747552714588168) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025317) (lf 675621310113693716) (lf 134702591025317) (lf 134702591025317)) (lf 135804250415303) (lf 3260675)) (node (node (lf 117108257235077) (lf 134150821412896) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548467) (lf 140748628738080) (lf 1548467) (lf 1548467)) (lf 8389369933) (lf 3457359)) (node (node (lf 119309428007063) (lf 138004280246352) (lf 119309428007063) (lf 119309428007063)) (node (lf 1026937276964839556) (lf 8781587017975575740452) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7986798663) (lf 112160387203096)) (node (node (lf 11745452171) (lf 1044926382142177288) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 1153040265150922822) (lf 130305886822541) (lf 130305886822541)) (lf 8389566549) (lf 7527136360068471586846)))) (node (node (node (node (lf 2483101701) (lf 109962840309806) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 1071984263790706696) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 1062977069904658520) (lf 6510223437) (lf 6510223437)) (lf 135805995245751)) (node (node (lf 11610988677) (lf 1130517865075179532) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957927) (lf 8781587009179482718228) (lf 101717107957927) (lf 101717107957927)) (lf 6510288969) (lf 3424537)) (node (node (lf 118207768879251) (lf 138004279902246) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107757) (lf 1071971067906097184) (lf 8389107757) (lf 8389107757)) (lf 12986944728738600517712) (lf 3375473)) (node (node (lf 105014031999119) (lf 138005085749364) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933703852041) (lf 1044943976341749798) (lf 48933703852041) (lf 48933703852041)) (lf 16040960235) (lf 117659287601196))) (node (node (node (lf 13221798021) (lf 7527136373262611120182) (lf 13221798021) (lf 13221798021)) (node (lf 12953444525) (lf 1044949472155140108) (lf 12953444525) (lf 12953444525)) (node (lf 48933972254741) (lf 9076897092324469669996) (lf 48933972254741) (lf 48933972254741)) (lf 2056435)) (node (node (lf 1171593) (lf 1130534357884059662) (lf 1171593) (lf 1171593)) (node (lf 1515577) (lf 8781478923887937257494) (lf 1515577) (lf 1515577)) (lf 1008925627905540248) (lf 3506479)) (node (node (lf 7896026205551489900678) (lf 1130533261190987832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819292319) (lf 1108016358136594464) (lf 12819292319) (lf 12819292319)) (lf 843877) (lf 3416479)) (node (node (lf 99517413499013) (lf 1044913188002447368) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668971721) (lf 1062977067757174840) (lf 128107668971721) (lf 128107668971721)) (lf 1135037413930598604) (lf 109964048269376))) (node (node (node (lf 10134610055) (lf 117661166649416) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864357) (lf 1044942875219492878) (lf 64325255864357) (lf 64325255864357)) (lf 9002984002601856041108) (lf 9445872513899808129212)) (node (node (lf 7748434236364146507923) (lf 138004279771158) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719513) (lf 828752495148040224) (lf 106115288719513) (lf 106115288719513)) (lf 1728715) (lf 3227973)) (node (node (lf 48929945329673) (lf 1130522267014070342) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940561512800755716) (lf 7674728330355460833316) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16443580645) (lf 9297870665461944008728)) (node (node (lf 126456052375686) (lf 828737101985218568) (lf 126456052375686) (lf 126456052375686)) (node (lf 1679437) (lf 1099005865581510724) (lf 1679437) (lf 1679437)) (lf 24696963152) (lf 117661971955796))) (node (node (node (lf 13490135177) (lf 936833943771676680) (lf 13490135177) (lf 13490135177)) (node (lf 134702859460757) (lf 828743699054985236) (lf 134702859460757) (lf 134702859460757)) (lf 135804116066455) (lf 3482023)) (node (node (lf 954846693886673028) (lf 747687708499165220) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564851) (lf 1071957873766367264) (lf 1564851) (lf 1564851)) (lf 14832804045) (lf 3424599)) (node (node (lf 119309428007049) (lf 1130537660848177232) (lf 119309428007049) (lf 119309428007049)) (node (lf 118210990497927) (lf 1044953871812329508) (lf 118210990497927) (lf 118210990497927)) (lf 15638257863) (lf 95668115193886)) (node (node (lf 1417261) (lf 7969822176946659196936) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 140753059233862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576213) (lf 7896161313535881281566))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105564659515436) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15906218155) (lf 8707745983091911983112) (lf 15906218155) (lf 15906218155)) (node (lf 7449747471) (lf 1044953874765119568) (lf 7449747471) (lf 7449747471)) (lf 139104664330421)) (node (node (lf 11476770955) (lf 1062934733338279944) (lf 11476770955) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 7305649324896429572116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076798002144061472918) (lf 3293449)) (node (node (lf 1237015) (lf 127554355945508) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 1062957271447273504) (lf 1466523) (lf 1466523)) (lf 794719) (lf 3375457)) (node (node (lf 972878684850667656) (lf 1062968269717995608) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 126458200121478) (lf 140753058955300) (lf 126458200121478) (lf 126458200121478)) (lf 16577781959) (lf 116558836432926))) (node (node (node (lf 4630683653) (lf 7822284277342989189172) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 1153051256106614792) (lf 11745452199) (lf 11745452199)) (node (lf 123159329734856) (lf 9076861052532334362712) (lf 123159329734856) (lf 123159329734856)) (lf 1112522164304265398)) (node (node (lf 2080497675) (lf 698139315632504846) (lf 2080497675) (lf 2080497675)) (node (lf 135802505339063) (lf 828744798566613014) (lf 135802505339063) (lf 135802505339063)) (lf 119311441764505) (lf 3178785)) (node (node (lf 118207768879239) (lf 1130537658029604902) (lf 118207768879239) (lf 118207768879239)) (node (lf 16980091053) (lf 1071975465952673824) (lf 16980091053) (lf 16980091053)) (lf 123710025179345) (lf 3277173)) (node (node (lf 8191210140077751713934) (lf 1071986464089030764) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 1071984265803972646) (lf 128107132035271) (lf 128107132035271)) (lf 1941613) (lf 116559910174766))) (node (node (node (lf 2617319431) (lf 112162400469046) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 1071934784021987342) (lf 1466419) (lf 1466419)) (lf 134704470319301) (lf 14020088513050675216444)) (node (node (lf 1712269) (lf 1130512368053829652) (lf 1712269) (lf 1712269)) (node (lf 4362543157) (lf 8781541974282720559126) (lf 4362543157) (lf 4362543157)) (lf 1007709) (lf 3359035)) (node (node (lf 31337759301653) (lf 1130512371275055172) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806208975238779568160) (lf 7305658340891777351716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1990885) (lf 86871619387416)) (node (node (lf 125356406513796) (lf 1044916486537379848) (lf 125356406513796) (lf 125356406513796)) (node (lf 7969930299079227113608) (lf 9076861034940148318264) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 909359) (lf 138551351017536))) (node (node (node (lf 13356032135) (lf 138552156323916) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025331) (lf 1044953870335934478) (lf 134702591025331) (lf 134702591025331)) (lf 48934106488855) (lf 141304157438144)) (node (node (lf 10182981059645284720658) (lf 107762541953056) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 105565532881048) (lf 1107975676205760544) (lf 105565532881048) (lf 105565532881048)) (lf 9224371956932425629850) (lf 3211591)) (node (node (lf 48932092846089) (lf 1071965573368102982) (lf 48932092846089) (lf 48932092846089)) (node (lf 117111478853765) (lf 1044943976207532068) (lf 117111478853765) (lf 117111478853765)) (lf 15906676901) (lf 95667712540696)) (node (node (lf 1333096278577676296) (lf 1107960283042938888) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 100344827939109294114947140) (lf 1153052359644790852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662547) (lf 1835104)))) (node (node (node (node (lf 1138823) (lf 138550008840236) (lf 1138823) (lf 1138823)) (node (lf 15906218149) (lf 8781541966586139164680) (lf 15906218149) (lf 15906218149)) (node (lf 1712209) (lf 1099005866386817104) (lf 1712209) (lf 1712209)) (lf 1135041812513849524)) (node (node (lf 7453250302387237781643) (lf 1098963530357309448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508519) (lf 8781478922788425629716) (lf 65424767508519) (lf 65424767508519)) (lf 53332287348809) (lf 3244301)) (node (node (lf 47832447049751) (lf 1107975678689460260) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 127556636950560) (lf 2056347) (lf 2056347)) (lf 778271) (lf 3490145)) (node (node (lf 1269907) (lf 140751984877656) (lf 1269907) (lf 1269907)) (node (lf 40136939708425) (lf 7674674288259443916838) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542600) (lf 1294366))) (node (node (node (lf 11074084997) (lf 7822320306140008218676) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 936825693675978764) (lf 11745419407) (lf 11745419407)) (node (lf 14295916691) (lf 1108015266275442796) (lf 14295916691) (lf 14295916691)) (lf 7986683961)) (node (node (lf 10671480971) (lf 891797947900542990) (lf 10671480971) (lf 10671480971)) (node (lf 100617327796375) (lf 1071939182068498454) (lf 100617327796375) (lf 100617327796375)) (lf 123709622493385) (lf 3162407)) (node (node (lf 100615985488007) (lf 1130512370469748792) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309039) (lf 134155988795424) (lf 4228309039) (lf 4228309039)) (lf 141302345474265) (lf 3424633)) (node (node (lf 53330676293657) (lf 1108015261108060268) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147913) (lf 1044942878038065208) (lf 128106595147913) (lf 128106595147913)) (lf 7315497005) (lf 116560312827956))) (node (node (node (lf 4764852231) (lf 112163071557696) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 7674584203072756809742) (lf 16308936883) (lf 16308936883)) (lf 119311307415701) (lf 141304224719037)) (node (node (lf 1543675923) (lf 1062934734143586324) (lf 1543675923) (lf 1543675923)) (node (lf 466997) (lf 8781623039076013375510) (lf 466997) (lf 466997)) (lf 1810635) (lf 3440961)) (node (node (lf 48930482233367) (lf 138004280148036) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575609) (lf 1153012775078117412) (lf 12953575609) (lf 12953575609)) (lf 133056612319460) (lf 123155503644696)) (node (node (lf 3154436103) (lf 6789077433839769534472) (lf 3154436103) (lf 3154436103)) (node (lf 8560262142083443753096) (lf 1044949475913236548) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 131407344877742) (lf 117661166649416))) (node (node (node (lf 4899151881) (lf 738675560167014408) (lf 4899151881) (lf 4899151881)) (node (lf 103916265447573) (lf 9076861011850404134926) (lf 103916265447573) (lf 103916265447573)) (lf 103367511432038939215151126) (lf 3162371)) (node (node (lf 117108257235091) (lf 129752774836256) (lf 117108257235091) (lf 117108257235091)) (node (lf 516139) (lf 127554489204768) (lf 516139) (lf 516139)) (lf 8389402717) (lf 3391821)) (node (node (lf 119307280507029) (lf 140754334302278) (lf 119307280507029) (lf 119307280507029)) (node (lf 954875284611965060) (lf 7969930278730879074340) (lf 954875284611965060) (lf 954875284611965060)) (lf 1892455) (lf 9298023787849274884120)) (node (node (lf 11745468587) (lf 8781388844198808289288) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1044953874094030918) (lf 130306155323589) (lf 130306155323589)) (lf 9224480056519836713138) (lf 8264952079822667284510)))) (node (node (node (node (lf 1089541) (lf 7379562416274619760686) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 8707836055084459556872) (lf 130303739076749) (lf 130303739076749)) (node (lf 794705) (lf 9076861048134287851600) (lf 794705) (lf 794705)) (lf 7986896983)) (node (node (lf 1207006484530044932) (lf 140747891343368) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 93696104730989123407855638) (lf 1044943975133790228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53332287332425) (lf 3277077)) (node (node (lf 84023517546408279848181766) (lf 972868789379727398) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8389140541) (lf 972891874627551264) (lf 8389140541) (lf 8389140541)) (lf 1843297) (lf 3195235)) (node (node (lf 86441664369572614550798358) (lf 130857454231662) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 48933703852101) (lf 1153022670817132582) (lf 48933703852101) (lf 48933703852101)) (lf 15638249672) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (node (lf 16040452239) (lf 1107962482066194444) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771796639890) (lf 140753864818804) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 206715971371064)) (node (node (lf 11745353871) (lf 138004279705614) (lf 11745353871) (lf 11745353871)) (node (lf 9076653869361651925158) (lf 7969732112650693017622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1008925627905638600) (lf 3457321)) (node (node (lf 7895918115861830975622) (lf 127555698122808) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575599) (lf 1108015258624950304) (lf 12953575599) (lf 12953575599)) (lf 1153045214564942032) (lf 3187075)) (node (node (lf 1351717) (lf 1130538762775740532) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 8781587028970692018232) (lf 128107668906181) (lf 128107668906181)) (lf 139104127590605) (lf 105565330604086))) (node (node (node (lf 10134560903) (lf 112163608428616) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177462849682) (lf 9002749776382260445198) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 9003002018649834406084) (lf 9445872513900345131228)) (node (node (lf 12013707411) (lf 85222217744406) (lf 12013707411) (lf 12013707411)) (node (lf 466969) (lf 9076861016248450646038) (lf 466969) (lf 466969)) (lf 1827019) (lf 3547567)) (node (node (lf 31338296188949) (lf 1130537660042870852) (lf 31338296188949) (lf 31338296188949)) (node (lf 1613893) (lf 8781478931584518651940) (lf 1613893) (lf 1613893)) (lf 7852564549) (lf 7526983234382605828120)) (node (node (lf 100067236438150) (lf 1153003977105915912) (lf 100067236438150) (lf 100067236438150)) (node (lf 13758980235) (lf 8781623064364780814404) (lf 13758980235) (lf 13758980235)) (lf 7449976913) (lf 123158993305676))) (node (node (node (lf 10268778629) (lf 1130504670667014152) (lf 10268778629) (lf 10268778629)) (node (lf 134702591025301) (lf 6789077440436839301140) (lf 134702591025301) (lf 134702591025301)) (lf 119311441649815) (lf 3293443)) (node (node (lf 117110136316053) (lf 135250333057056) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548459) (lf 891813885987192864) (lf 1548459) (lf 1548459)) (lf 15101305045) (lf 3490127)) (node (node (lf 101715094446217) (lf 1062963871671484496) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630279) (lf 9002947946860493013028) (lf 1630279) (lf 1630279)) (lf 6912794663) (lf 7896161310237346398232)) (node (node (lf 15772016811) (lf 8781397851398063046664) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132676) (lf 1062977068696698950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389566517) (lf 7896071241543333707806)))) (node (node (node (node (lf 4630585349) (lf 112161863598126) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 1108013060809736200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223433) (lf 1071984269159415896) (lf 6510223433) (lf 6510223433)) (lf 135805189939383)) (node (node (lf 13758472325) (lf 127553751842828) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957911) (lf 8781623037976501747732) (lf 101717107957911) (lf 101717107957911)) (lf 6510288921) (lf 3359007)) (node (node (lf 87421443301511) (lf 1062940781927301158) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 1107999865461932064) (lf 12953559221) (lf 12953559221)) (lf 12986944728738600517664) (lf 3408241)) (node (node (lf 855771350710796430) (lf 135255500742774) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 119310502125765) (lf 1044949473899970598) (lf 119310502125765) (lf 119310502125765)) (lf 15906726091) (lf 138550008840236))) (node (node (node (lf 7231862348606289805445) (lf 7822284278442500816950) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433773) (lf 9076861010750892507148) (lf 1433773) (lf 1433773)) (node (lf 64327403610133) (lf 1153055660864077932) (lf 64327403610133) (lf 64327403610133)) (lf 2056427)) (node (node (lf 14026924169) (lf 698140415546802196) (lf 14026924169) (lf 14026924169)) (node (lf 35737953558581) (lf 1153022669743390742) (lf 35737953558581) (lf 35737953558581)) (lf 1008925627771322520) (lf 3522863)) (node (node (lf 7896026205551422750854) (lf 1071957876786708536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 140753461166112) (lf 12819226783) (lf 12819226783)) (lf 942181) (lf 3441021)) (node (node (lf 125906229436549) (lf 5534689829625983565832) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013001) (lf 1071984267011932216) (lf 119311039013001) (lf 119311039013001)) (lf 1135037413930598572) (lf 112163071557696))) (node (node (node (lf 11208351879) (lf 8265096220299510841420) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 1044943974731137038) (lf 64324987297813) (lf 64324987297813)) (lf 9003002017000365523092) (lf 9335178535360133824700)) (node (node (lf 1220629) (lf 1062934734277804054) (lf 1220629) (lf 1220629)) (node (lf 106115288703129) (lf 891802890870751264) (lf 106115288703129) (lf 106115288703129)) (lf 2056403) (lf 3260741)) (node (node (lf 48932092846101) (lf 127556637646918) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953940565910847266820) (lf 1044942876695887908) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638241477) (lf 86871619387416)) (node (node (lf 3825524773) (lf 891787497707929608) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162629) (lf 1108013064836268100) (lf 59928820162629) (lf 59928820162629)) (lf 24696946768) (lf 138552693194836))) (node (node (node (lf 900803497552822404) (lf 972862740790706184) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702322458773) (lf 972858889278324756) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061571270) (lf 3547567)) (node (node (lf 954862087250813074) (lf 828752501791981604) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564843) (lf 1107986671322202144) (lf 1564843) (lf 1564843)) (lf 16980353237) (lf 3490135)) (node (node (lf 828746454143238280) (lf 1130538760359821392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 126458200129735) (lf 1062977066414997540) (lf 126458200129735) (lf 126458200129735)) (lf 15638257831) (lf 98966650126366)) (node (node (lf 59926403915789) (lf 1044936277746974728) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 9076861042636729712710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576181) (lf 116558836432926))))) (node (node (node (node (node (lf 1106053) (lf 7896107278036934131756) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 8781532959386884407304) (lf 130303739125901) (lf 130303739125901)) (node (lf 5033746447) (lf 8781623070961850581072) (lf 5033746447) (lf 5033746447)) (lf 134705544077493)) (node (node (lf 13624254603) (lf 1130533257969762312) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 7674584206371291693076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1777753) (lf 3326217)) (node (node (lf 30238650343447) (lf 138004279885860) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056371) (lf 1071964470836232224) (lf 2056371) (lf 2056371)) (lf 6510338079) (lf 3408225)) (node (node (lf 972878684850651272) (lf 1130533263338471512) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1646665) (lf 9076861023945032040484) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 117658348077086))) (node (node (node (lf 4630814725) (lf 7896071253637961613364) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 9076870015751124008968) (lf 11745452175) (lf 11745452175)) (node (lf 5839167571) (lf 1153056759033544792) (lf 5839167571) (lf 5839167571)) (lf 135805122822326)) (node (node (lf 2080497671) (lf 698140415144149006) (lf 2080497671) (lf 2080497671)) (node (lf 101717107859607) (lf 891795194289324054) (lf 101717107859607) (lf 101717107859607)) (lf 123709622509769) (lf 3244321)) (node (node (lf 118209782161559) (lf 1107976778201088038) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592311) (lf 1108004263508508704) (lf 4362592311) (lf 4362592311)) (lf 141302345490649) (lf 3252619)) (node (node (lf 35736342749209) (lf 1130534364192292972) (lf 35736342749209) (lf 35736342749209)) (node (lf 114912455614601) (lf 140753058971686) (lf 114912455614601) (lf 114912455614601)) (lf 8389501035) (lf 1425454))) (node (node (node (lf 4764803079) (lf 117659958689846) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 1107963581577822222) (lf 3691421747) (lf 3691421747)) (lf 117112149942421) (lf 14020088513050138345532)) (node (node (lf 1712265) (lf 936833944576983060) (lf 1712265) (lf 1712265)) (node (lf 35737953542169) (lf 1044949472826228758) (lf 35737953542169) (lf 35737953542169)) (lf 104576584825608356753915930) (lf 3350935)) (node (node (lf 48929945346069) (lf 1130517868833275972) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047702560) (lf 7674593222366639472676) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1925351) (lf 95667712540696)) (node (node (lf 1026919682631049348) (lf 8781316786604770230280) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8560226109437932765320) (lf 1044943978355015748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960495) (lf 1572928))) (node (node (node (lf 7305658333200028598407) (lf 138552693194836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 1153040261392826382) (lf 99517816152213) (lf 99517816152213)) (lf 65426915254295) (lf 141304157438144)) (node (node (lf 83418980840614172431630340) (lf 114359611818016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516157) (lf 140748494503968) (lf 516157) (lf 516157)) (lf 1810525) (lf 3260743)) (node (node (lf 84628054252200188107210772) (lf 1130534361642156102) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 117111747289221) (lf 8781541981979301953572) (lf 117111747289221) (lf 117111747289221)) (lf 16443547845) (lf 7084360455804573614104)) (node (node (lf 3154485291) (lf 140746615422984) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1044949476047454278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662515) (lf 2064508)))) (node (node (node (node (lf 1204359) (lf 7084360467899201519662) (lf 1204359) (lf 1204359)) (node (lf 12684992653) (lf 1044949471886704648) (lf 12684992653) (lf 12684992653)) (node (lf 6510223437) (lf 1108013065641574480) (lf 6510223437) (lf 6510223437)) (lf 1103514964915290292)) (node (node (lf 1155085) (lf 1130537656016338952) (lf 1155085) (lf 1155085)) (node (lf 65424767508503) (lf 1153022669609173012) (lf 65424767508503) (lf 65424767508503)) (lf 6510288983) (lf 3260685)) (node (node (lf 84022336846697872777953286) (lf 140748495478820) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150015983770) (lf 1071965570347876384) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15101321431) (lf 3514795)) (node (node (lf 1269899) (lf 140754334449752) (lf 1269899) (lf 1269899)) (node (lf 48933703852103) (lf 1044936279760240678) (lf 48933703852103) (lf 48933703852103)) (lf 15638249700) (lf 95669054717996))) (node (node (node (lf 13221568645) (lf 7896107282434980642868) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 127552744325132) (lf 16040452263) (lf 16040452263)) (node (lf 16309215443) (lf 1108016365787070574) (lf 16309215443) (lf 16309215443)) (lf 7852466233)) (node (node (lf 11745222795) (lf 936833944174329870) (lf 11745222795) (lf 11745222795)) (node (lf 105015642742935) (lf 1107967979624333334) (lf 105015642742935) (lf 105015642742935)) (lf 123709622493337) (lf 3211559)) (node (node (lf 118208171532423) (lf 936849887965347896) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309023) (lf 135255500439584) (lf 4228309023) (lf 4228309023)) (lf 141302345441489) (lf 3449251)) (node (node (lf 1297071879269629976) (lf 1130538762238869612) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 119311039013061) (lf 8781532985775163473976) (lf 119311039013061) (lf 119311039013061)) (lf 68726792233005) (lf 123157382692916))) (node (node (node (lf 4764917767) (lf 9298113881832055013440) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 7969732108252646506510) (lf 12282388627) (lf 12282388627)) (lf 134704738771093) (lf 141304224653533)) (node (node (lf 3422740499) (lf 1071941933398343700) (lf 3422740499) (lf 3422740499)) (node (lf 4362543129) (lf 1071984264730230806) (lf 4362543129) (lf 4362543129)) (lf 2056413) (lf 3473729)) (node (node (lf 31337759301641) (lf 1062957274601717828) (lf 31337759301641) (lf 31337759301641)) (node (lf 17248559293) (lf 7305739405685070168100) (lf 17248559293) (lf 17248559293)) (lf 1876069) (lf 138548666662936)) (node (node (lf 6912598055) (lf 7969669054559328321544) (lf 6912598055) (lf 6912598055)) (node (lf 1663051) (lf 8781587035567761784900) (lf 1663051) (lf 1663051)) (lf 16040935598) (lf 138551887888456))) (node (node (node (lf 9740205143286557491204) (lf 747682759421771784) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702859493557) (lf 9076870019049658892302) (lf 134702859493557) (lf 134702859493557)) (lf 119311441748119) (lf 3187075)) (node (node (lf 117110136283283) (lf 130852286480416) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558540946620442) (lf 1071947978161569824) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6241820749) (lf 3359055)) (node (node (lf 101715094462601) (lf 1130522267685158992) (lf 101715094462601) (lf 101715094462601)) (node (lf 1026932878649892996) (lf 1044949473765752868) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449927751) (lf 105563317338136)) (node (node (lf 11611234443) (lf 1153011673687425032) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 8707836089169320017990) (lf 114912724033677) (lf 114912724033677)) (lf 2007157) (lf 100066161770526)))) (node (node (node (node (lf 872488965) (lf 7527136368864564609070) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 8781623031379431981064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 9076870055333542608976) (lf 53331750395977) (lf 53331750395977)) (lf 7986667575)) (node (node (lf 11610988683) (lf 1130484879725854732) (lf 11610988683) (lf 11610988683)) (node (lf 93696104703966975552176150) (lf 8781541973183208931348) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6510288981) (lf 3162391)) (node (node (lf 87421443301523) (lf 1130522264866586662) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074925) (lf 127557308121120) (lf 4094074925) (lf 4094074925)) (lf 53332555800657) (lf 3309923)) (node (node (lf 86441664369572614550798350) (lf 138004683096174) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 44535120437257) (lf 1044942876830105638) (lf 44535120437257) (lf 44535120437257)) (lf 15638233288) (lf 112161729380396))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 7305649320498383061004) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 140753999036534) (lf 1744981) (lf 1744981)) (lf 1024123)) (node (node (lf 783713206178758790) (lf 1062934733740933134) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 7969741119849947774998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1008925627905638552) (lf 3457325)) (node (node (lf 7896026205551489900690) (lf 138004280049720) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953575583) (lf 140753326932000) (lf 12953575583) (lf 12953575583)) (lf 1153045214564909264) (lf 3219847)) (node (node (lf 3557138469) (lf 140754334679156) (lf 3557138469) (lf 3557138469)) (node (lf 119310502109321) (lf 1044953873154506808) (lf 119310502109321) (lf 119310502109321)) (lf 139104127590573) (lf 138550679928886))) (node (node (node (lf 11208302727) (lf 9298113886230101524552) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 9076536752677232869390) (lf 1482805) (lf 1482805)) (lf 8117540287063797563540) (lf 9445872513900345131196)) (node (node (lf 12013723795) (lf 891797948437413910) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 1153052356557783062) (lf 106115288719541) (lf 106115288719541)) (lf 2056415) (lf 3178821)) (node (node (lf 48930482233365) (lf 1130538759554515012) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734412161093) (lf 1153022670682914852) (lf 46734412161093) (lf 46734412161093)) (lf 6778560549) (lf 7895918115857467949080)) (node (node (lf 126456052433063) (lf 738665108095631368) (lf 126456052433063) (lf 126456052433063)) (node (lf 15772246155) (lf 1062977068562481220) (lf 15772246155) (lf 15772246155)) (lf 24696963180) (lf 138552156323916))) (node (node (node (lf 13490004101) (lf 891797947497889800) (lf 13490004101) (lf 13490004101)) (node (lf 103915996881045) (lf 7969669061156398088212) (lf 103915996881045) (lf 103915996881045)) (lf 135804116164759) (lf 3416479)) (node (node (lf 117110136283269) (lf 138005219033120) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548443) (lf 972878680487821344) (lf 1548443) (lf 1548443)) (lf 15101305037) (lf 3539279)) (node (node (lf 119307280490633) (lf 1130533262801600592) (lf 119307280490633) (lf 119307280490633)) (node (lf 5839069255) (lf 9076734923155465437220) (lf 5839069255) (lf 5839069255)) (lf 16040927463) (lf 116558433779736)) (node (node (lf 15771984011) (lf 1153012773199069192) (lf 15771984011) (lf 15771984011)) (node (lf 8117504253868195217548) (lf 1071984267951456326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852433461) (lf 105563719991326)))) (node (node (node (node (lf 1409392645) (lf 117659421818926) (lf 1409392645) (lf 1409392645)) (node (lf 11142328842320922066958) (lf 140753058725896) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027432137) (lf 1099005866923688024) (lf 14027432137) (lf 14027432137)) (lf 135805928259798)) (node (node (lf 13758734477) (lf 138004279689228) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669491) (lf 1071984264596013076) (lf 135802102669491) (lf 135802102669491)) (lf 5973286937) (lf 3440927)) (node (node (lf 100615985504407) (lf 1130533259983028262) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980123837) (lf 140751447654432) (lf 16980123837) (lf 16980123837)) (lf 12986944728738600452128) (lf 3441009)) (node (node (lf 999886538786652302) (lf 138005219967094) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147973) (lf 8781587019075087368230) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 1409068))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (node (lf 1581231) (lf 1153052355886694412) (lf 1581231) (lf 1581231)) (node (lf 64327135043605) (lf 1153055660998295662) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 1712271) (lf 85222083526676) (lf 1712271) (lf 1712271)) (node (lf 3825655861) (lf 1044942875756363798) (lf 3825655861) (lf 3825655861)) (lf 778333) (lf 3473717)) (node (node (lf 1253401) (lf 1130534360702631992) (lf 1253401) (lf 1253401)) (node (lf 864796144030826654) (lf 1108019656671526944) (lf 864796144030826654) (lf 864796144030826654)) (lf 1594336947366314084) (lf 3506557)) (node (node (lf 98967590576260) (lf 666607513789169672) (lf 98967590576260) (lf 98967590576260)) (node (lf 128107132035209) (lf 1099005864776204344) (lf 128107132035209) (lf 128107132035209)) (lf 1067481769849749676) (lf 116561118134336))) (node (node (node (lf 13355835527) (lf 116561923440716) (lf 13355835527) (lf 13355835527)) (node (lf 93091568007182266614972436) (lf 1044949472289357838) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 9003002018649834291348) (lf 141304224555201)) (node (node (lf 46730922074131) (lf 1071941933532561430) (lf 46730922074131) (lf 46730922074131)) (node (lf 105565532897460) (lf 936838887815544864) (lf 105565532897460) (lf 105565532897460)) (lf 1728667) (lf 3293509)) (node (node (lf 31338296188937) (lf 138004280164422) (lf 31338296188937) (lf 31338296188937)) (node (lf 117111747322053) (lf 8781532974780047196196) (lf 117111747322053) (lf 117111747322053)) (lf 15638241445) (lf 9297933715856727310360)) (node (node (lf 2617548809) (lf 972852292208558088) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 140753059217476) (lf 44535388872717) (lf 44535388872717)) (lf 7986913395) (lf 1736788))) (node (node (node (lf 1138699) (lf 1130522262853320712) (lf 1138699) (lf 1138699)) (node (lf 6936804533563976614036) (lf 127553281196052) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8191327264458147414166) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 936838892849070116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564827) (lf 140749836845088) (lf 1564827) (lf 1564827)) (lf 16980353229) (lf 3359067)) (node (node (lf 972861642219094152) (lf 140754334384208) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117661167575174) (lf 1071984265669754916) (lf 117661167575174) (lf 117661167575174)) (lf 16577847527) (lf 100066161770526)) (node (node (lf 11068532865973856059428) (lf 8781478916191355863048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898083468) (lf 1153051260267364422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 134706483601589) (lf 100067101294636))))))
set_option maxRecDepth 524288 in
private def p21794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2140094d878a7e18541bc4d858aea1abc0e8821b017229326c1c2ab1b0334cc559410b9aa635f45a38575008e01bc34086870d0a19fc34187370d8e1c0c39a87270e2a1b6433886eb0d621a5c353837908c2042c6aa862516ee34bc559817305c604dc6ab8341032214540d98ade9aab15142c7410b8516074410c810b15660aac5bb858f0a86156c2e68b7516e6177c2cc853e821711846aa80cd02162a1c0bc8d570a2a06c456f4d7d808e15f422881db15660a2c1548b771a5e11ac37186e70e6a1c6433f86991afa2db40a88d7f80de00040894d7d808e354c699806e9a972d840f08b470afa352c0ec4d7b8af635e62ac858e9aef166c2df4d758552076a652c16b194935ce2bc858e9a7334e42dd4d718ab23572313c01d06ba121421d862716ea09d45434d6f83ea0c3a674cce90db135b600e84848c4f00741ae8485086e2dd42ad86269ac318bc6b04d6b8af60ea41c04d6983262b7a6b3c7390b1d355e25b84bb086e0ed46ab4d4b9a9608b45b98d65881229326b1c5e30c3d35865ba8d5f8ab635762be858e9ab715f42284d59886e11346abc35d16b535560878005032201fc05280b71499354e00a801d00322a1c5ad844d0aba0ed41b84d518c5a18bc5bb8b751a9f15e46584d4d8ae6118c1bc4d4b845e32ca6a4c28b16ee11843114d47800e159c22583709a8b113407d4d43841e080c1874d4198ea1b9269fc35116f1348609f817b02ea2db45438465019a3482238c4d507e911be238846f09c934f61558b769a77058456f4d398a961822242c55508720d72241c48309a6121269bc065191134d62528429090133962b3844b19c934ce0a48ade9a63006c00b8a389a430de40888d210dcd34be2b9846b06f134b60b8805500f934ae2c28059070534a623a83829a4f001c09a4d258a9208b4691c05d03b1348638c86988513017c1c0428585120bcc1424d1f89ea347628785308df3019437c4d1b8242144c2404d198762345e2ae858c95ef04ec53d815b15ed04ee0ac816514f904de09d800f026d34564f08ae103c62be2689c033037d3446195850719851d9e16a82d10ecd343e06980f88c2313d4306c4ad0a61170e30885450c1917062e185430b811ade39186b6909f17d42fb884e9a1b198c29b4d0b83ce08820e3c56b038d172e2cd85ca83470bdc17885110345342627c86629a0f0a9414f830e9a0b0ce41594d0381a604d2313c5e30c1d188e31185490c4d31760c58c5d09c914e627a84f706e514de29c84c90a6d1dae30b876a8bdb1444298442b885617b2680c26301f133fe0f78012911b2234314887c810f021c1ec4cfd8aee172267dc2190b9933e611985ca99ef16042e44cf580a20de2679c2350b9d1c9638c872499e309241874cef850e0b925dbc62b0c522eda676c03901f533ae06c846f086933a639b868099cf1b8c39a867e989b18dc6264ce5876e00bc1b845e98a9a18ec2f484e499c70ed42c64ce18aee163a66fc4ad0cd5337619483428e5b1cf431886798cf21cb266dc7350dc5336626884e307ed29d60a9814902be29d2320c6370c8122f60a981491179335e2bb858c99a318ec6684cd584ca0c3a669c205061d33462f284e4999f181432c4ccd81a603ea389c33b0e25330e661851c999706241978107032933260c483310152065a654c3291951331e30085fb0a9916be18d85af0c8d331628f8cc3868e3306386870f0da106860c581a0892b13a424a851a997f13cc2d48c4c997b11b437d869e8cb713fc32d41038c72196432d85e30ac2153207ec0fd0016040a65dc569197309cc0e24cb780720db2397c063196d1a6e397869a996f11ec2c28384996b15741b54451854e076a222c44508a21392659c57d03b132c62ad858e995f09441874cad89f60fea655c249056932a618a8346994f004409a4ca581a604e2651c03b0025328621484e4993f0e7c64a43f18ac60fc41b948b9917622e42724c9d8ad600ec1b74c9b8e061b7a354c7370d51326623a83a306fd325e1d28c958af60e02649c47507460e0a648c0d5061d323e009808d831e0232646c22b044a0c3a641c01102791a76641869c8d4319ec3504c8b8b361722644c5890701321e2c381da990b034c0994c838e861c12640c0ed01e6004a63fc4fb08ad31f62c4838498f71b6c346c7270d191bbe3a186ee8d2b1c6434a4c7989ee0fda63bc6390cb531d639b86d88df316240ed46f38e861be233dc67b0de51bf638786fc8df719e437d46c38dfa1c3c3614c738dbe1c0c3554c718bea0c643224c6f8af21632636c5410c41165e57c862f164116562ca85410b2d31ae2a4854b0b911ce62a085430b9119de39c85ab0cee1c742ee4c698bb21c8633d872098cf0ae4632c3030471318e31c83250b721972630c6291641317e62c834298bb03640d04c4b9896177262dc24903db07b4190830e8c8718dc16485f50686190c62ccc490d950a56123829498af03d40c347138316047c0d046d38ab61632356c56706e1174639a86ac8b9f173c2a385d08cfb19f436946bd8cfa1af2337c66f0e2614fa62ac3350cc51ae63a186b898a7034c0094c518316068a627c42908b131362ec864718971c74624c73b0e71311e3648c458e861a721a5c4c308150d2620a85050a3d0b9e1a582e70691310e0c4850706560652291c5c50bb5148629184bf0a41) (q (ReplayFast.packedGroup 6 0x1b1c3758d4d1a7d05e65b080a5168e27a40d7803f156605e44f48b610aea2db409f823799f20a445bb85790dd105e609f8d5300de05e45438ab3027e1a0434387370d8e1a4c3758d2f16ee038e2bc80cd1aa6038c2c7855d0ab614ec5ad40a593d206bc01f806100ba117c0308ab30bc62db402e8a4d035e15f45b0803f08ca054448088ff014a2a1c2b982e105c6075c131826d066a0c3c11b840916e515ce14582a90ae62dda2f1c061156634cc0d78d5300ba29340308ab30afa2d8401f890111fe01bc34386c70dd634bc2048b7716e60aa417082e303ae0c7419a8237061e098c1268a870c4a1184052445f949a2acc2be89e916c2117c37440a580320334052806e88bf04fc6a98179150e033403780a508c211ac5bb82a90c4506be66f81ae83630f042ca41af96a227a40d889e9035e2db46b08b50835f2d440d78061036307845a341af96a207845a38b511566053c6a9803f00ba293456f819300de1a0c39386a7035e06c41a085150cd22de2088cb711ab1029633f87350d2e1a0439b867102220294002445b8aba156c5ad868516e901ae2f18620809b01ac4f48b6f009a097e2bd83ad070107960b4807c819f116c265845e809b2d8403589e916de337c02681e51566356c5a3859507820ee45b68b5b0aea014409f807715be055c54380d3019e0de437287370db2030451c8023090a2dd413a8d0e83cb07941e08b6d029a2b7a0f2c13f00fa00ac543814115bd033e23084631a7a04e2026cb6f00d627a45b08cdf0b2a0ee45ad83c116da030451c8023019e356c5a380bb1a762dcc2bb858f0a86156c5ba848519f60132067cb6f00d627a45b08cdf0b2a0ee45ad80c11472008c03b807b07822db4559804f08ca033c2ba83790dca1b9c39b87190db21a4c34c848516ea0794543827505c20a2c08980cb01f1079601180cd0876038a067cb6116da2acc232804f16de01ac15d8b470afa076c14582a916ee120c69786e703ca18a438c86b516ea1a6439181130d7e033c066825f150e09d43b4404d8aea293402686df0dae1c0c39a86b10dc607441bc8d4d1a9134fe3118b769a7702ec6b24cdf96a216541e08cde9a531cd434b453d806a14f25b8c44d089e34ec5ad472984ea113c30746e98b1e16542ae83c48d5f0ea42ca46278af60ea46944619845a32ca29ec3f306dd14ee21f8b7480d72dbc035854f0d66352c5bb8d3f168e07845a880450a9e14ec0348b610a7a35e42a485950d5e07845a8853d0b2a153c1da8b5b0aaa2dd430c8b788113089c102808903f118661a886268a7b2ddc022853d0a762dc42a8855316ea2d6c6c38b6d1a9a118c37486e30e061cd4394867f0c322ddc022828b0522355c559806f00322a1c13a816b05c1352e69f8b4703c22d442a7853b0af2021c2c98b710aa2154c5ba8b5b0bc60ed41cf8b6d16c236143104d3f8a9e357269dc55516e934c60238d4c8bcf179c1874cdf9aa22db2035c06b16dd1a160a880431a9515ce0a8857319f101ae03585590d0a1ace2bd858e8d0b01ac0438b770ab201a45b080470ae635e42a3857d0aee2d1c0f08b510b2a1a14357cb6d078a353437486e30e061cd4358867f0d5e34fc16f82e3027e01bc00a80191a622a1c1f980f506e51abe5b6828b03a2086469f8243042634c469d468583c22d445bb86af0d0a0a4455981731b051a166ab86848d5f16541da8b5b1aa62ddc2b980470ab2240447f828b0d0a337c10c833903a21abc35987370d8e1b64375835b1a5e0f6c55985bf053a334e1088cd299bf337c5bc47158e6e1c5429f46538b7616fc3298cd299bf04fc48088ff06a2090c1728211040a092418782a31b011a166a98b7316ee15cc0238d5500de1a1438186b10b8e0742313c64b19be1822043c5591ae501ae035857b010e2db43138b770b1e156c3148b748c4f345c5ad801d16da35ac5a3804503c22d4431386d90e6e1a0469dcd3b00dd35ae2bd8d6b03b5345e2bd839f1a2d35ae5b682a905622d445598165008635742ae855b16b62dd46a5c01d19d31214085cce900dd021e6b5806b96c2011c5b88d4b16a235f45a3810b0a9215042bb857916e616646bf813f00d6355c0438d3b16d9355e09f8d82810f2dc42bb8b730aea0a2c04386e50dd21cdc38186d90d62074410d8a4d1b0e2d6c1ad83e3017228e2043c5770af2151c2a4857506f211846c38b5b16e62ddc6978ab305162de42ca8575010e1b7c38186b10b8a0742043c90111fe355c1ad84ad0a4e14b41ed83e319d613940438a389b0f0ed42ca4d7f96ee15d40238d5516da353437286e30e6e1cd438a867f0a7e01bc2ef801d00322dd45ad8a8708a609d43074d5596ee15d40238d5300de1a0434387370d8e1c543758d868217042c5b68d3b008e35fc6be8b470aea36146aa86209b0b34ec145804719f22acc1558d7f96ee353437187350cfe01bc00e8b5b0aba163a67cc04708ca0de437186e70e6a1c6433f86991afd042e5b8810b027e33e46c1cd3f05c533e65b8810b027e354c6be8b470aea011c1458d8316ee163c2a1855d0ab62d6c5ba85df19f21b7c38187170d6214fc0e885991b1133e65bb8b750bbe0a2c5a3857516e20d6c1ae83e3087e28e45438cf90a7e1c5439b86af1b0a07446c4ccfb16e533e65b8890111fe16645b98b79006233e41a882e5049209b415c830f01a6) (ReplayFast.packedGroup 6 0x2b741ff8a23008a26bc03745938af60ea42c94add87fe288c0a1815b15aa116c61249af8d0231d464b8c95182a0ea41ef835918491a4e30c8a6d08122b745fe468998721a2451e869307fe288c6528c2d135e2e1c0ef81e317522f1436f8b3515a926be1ff8a23135e26b42af81c503860c846648ad519be2ea40f08bc50402334266fc061150933466648ad5027e26bc4d68261061e0d3415182e299930ffc511814f02862f141388aa0994b0ffc5118017194a2ff46648a6d008201bc340868b185a0ffc511808119a22e1c0ef8ba900ca2b762028adc99a315ec1ff8a23002e157c0e181fb01260f6c6678be107be30541d28590999f0e7c1b74cc987fe288c00b8c2d0c322ea40ef804503c22e1c0378bc50abe1a040e28c7504e630ec2bd85931a2e0ea45f08485184932fe2c481d8994b100460a8c7b881202fc5364c6b84020c3a344c3ff14461a245c381df175230b430c8a6d187203142028c1496d70ffc5118b3582922cd2344cc2d04160122336c66d0d12024a5b4c56903892d8e1248339056d2d66264848096a315041c04b4f813e0fe25a3c0f5189d08de08d80da815700b402b8a848093157c0e14003809208dc694800301552d16269853095bb325c60a4ab188760d72542c57d0abe1a9e0ed81d9038a1a9c0e14a578ad6071252ac56b0385292e10581c28e6f00b40df4693870e165461643ff87fe031c60a43ff985a02ec536840317fa097e02c825e87f30fe426683fe86b300941ac45cd81a61ad468143c38b9a0f0c026869314962d8439b4207840e167c3a14a51849209fa527c58703b10946128842a946f07d42a649e988a60dca431c5470b751d0e04281f88b9b01341e180570e6a17345a346938786173602b8c7c8a9f15dc6bc43c3878627a42a78a4f078229422a7c3c3009a153c5258a510e6e33842a2855b14aa18a43498a568a9f27a41d68a50878701344f483c3075a153c2018b448a9f0134201804b13d20f0c1dc83ad07820e1c0268add16c62d645a88b69169e32fc03980c1146e020401183df150a1d0c5588193168e15dc670854f0a860d6c2e686d7043208dc0554743809a2d6451b83df1a061d0c65282a318a2132426a83f710c52da6317862d16d2353c5b543c3878627a46648b7b07562d921e1c9e9090e332463d835507860164635804c9993100c0264cbf80f627a263dcb5d13d20e845b2435988760d62542ca3700462a1421d809118f60d6264cc4f90ca9324e14e8138991f09d422a4c878b020e12638c4f707e931ae20283850b022dfa633c0ef01b52dce2aa835c93d327a45b94c6385e20ae262dc02f0aba0dba621c4d50a692de602b807c96ef0cdc0ce4b75849e036a5b9c59514a12dc6336868896df115c26d83f696db13dc1fb8b6789aa14c25b0c0570e6927a62ca89e8950f067c2698a8696b714440cf49e9809a2acc4f44b5196c6146456e4b47880a100c5b34adf88a61ab2559c05906fd1c3e02c870e950f06740cf82fb05fa135406d8c8e94a70f540464a4d8672319a51cc3df06b527a62018b64920309ec22a48ff8ac60dba3b4cc6b0d251d0e0698d0302720cec39dc51118a11cde201840114a51cd6117858303b1001634a80048e2f16241c1470f8af60e0a386c1ab1a211c0e31b8cbe8b2f165c596470181aa340209dc15f027516be31b85ae8dff18e466741978312065a324c6370c9106660c48198832b06240ca46d58c6e31c2322c6370c89191e31b86468d471b5435146f58e1e1c32363c70f0de91a1e36386868ceb1c0c33a46738e7619ca376c73b0dd9131e3a184c68d831d0c360468b8e6e1a2a336c7350cd914fe38b853e898f1bfc26346738e02131a002c673000919b633680048ceb19d400247278b020df2391c4a11a3d1c661c98d30885718ec215465b8c72196a375c50d19911ba60318c988dcf018c64940db831a036a371c1ab1885168e31e85a28cb318e432c46578c72195a32ac6390ca9067e0c5819e834b062c0d2419d8316067232ec6390cb90ac603082b0866b161419a46df80c2356a30cc05d0c311b6627f8c628d8b0fbc1b746bf822e004a35ac0ad002509ae135830e8d6316041c046af875611cc695453d8ac614f2353c33918b51a661ea83fa8d2f0a6c18746938afe187a329c5610ca51a4601783b71a590ac61588c868d0b334427280d908691a0e00881008ce3019463e40898b3e0222313c323061d189615382e28bc70a9c37c457380be0e1229dc5871ae9117e2ce84e4822b05d408a404d96de06c4026445b80c6189a19ac06308f60e0a177c4fb08b109b62bd826380b20e0211bc7350d2106c61c38594835f004405b417982ee0456015807c821f112c25c40038006043a052c7430d8a0bba026cb6f009a029402c89e900c62acc2bd86af16da116c2c740a5809a00fc5b78b61035e029402a805700a62acc5a38a4d0aea05e40d88b6d08ca0de437387190d322b7c0c9814d022a0a2c6c141799ad23482052cb6f014a0132088c5470b1d038e6a180c8814b029402d8a4d16c210245b985771acd02964f48ab31a6602945598b4701c62d842ba8b6d046e27a2071c9e91aa62acc0bc8b61007e001c007806f0d021a1c39b86c70db21a4c3758d2f16ee038c543811101f505e609f8b6113d206bc01f817902e60494091816b16da2a1c00c806f0d0e))) (q (ReplayFast.packedGroup 6 0xdd445b84870792157c442891d0cfd23764508991011e25d41dd8985192e157c0e28273127218b446e4c97811e25d44508991077e22141d28961116e253c1dd89850abe0e1c4d48d6d0dae247666d871911bb35cc4d648b7811e25d445083b1132122860478975123a1f4446e88b700be014c45048dd8fa224740478975192e237402a8063114322144b083931141325e0478975192e031c4424c9799c6041448e80a300d2019c64b8e0a99c71f4464b894f123a019402b8961110a0e4c4c889850aba15f46714c978fa2023c4ba8c97110a0e64450c8a11321325e04780c712e9247648e899094ab159c6f649a58896183a48ec08f12ea031c4428c9712c21f441c988a195ba2612047ca55116e023c2018960811f023c45080c1110a269448481df03c624744c88e111271295604780b91141269604788a1081a082c01984e309a2063c0508a5507e9023e04788b71c1a2694701891c934b269444280451c26023c45b81e1132224e42af8e1500be25842008e089c2b384c53688cd0abe26944428017031a063c651894f07be23b40a9806f0d0231d43458b73012a26a40fd8dd89c27384c4c84e03845a380a709c08f116e384c30c891c9c2724244d281df110938364d28e0d1109269604780bb116d023e0478885080a100c4d289610b0201641c083ad132120ce12e843f1065384636f857d09b2137c032853b07020e141d484809c1f018415381d49c1b0e441cb89611c17264468b894e997332e40e2827108b1023e03480a3011e10340644e0999c22692703c4b309520df2702c007016d380e0c7818b1c03017405b4dff9232086c4ca4965880a100c4b24dfd831a063c3e88077002532fe0328cbe8d6f1adc36748ad89c6136426884df115e22e420088ac9a8b0ae417140e7831a3512002c00501cd37ee2ac85909bf3252c6fc895c9bc3158c01783b31bc137e61c589809bef06340c7802f002537d61c4894a9be731bc2404ded875e37b26f8c5591a7e16fa6f7c387071a1ac44ae4deb8ac637aa6f6c44b06d537ae1f68d7686f3011c1bc4c8f831a134426f80fb191e03e26f4c2a90c41379e0c987449bcb06340c584750269378e2b183af1bc30fb41b74ddf831a063c009490b8c52242a6e1c5071b85377623982b69bb70cac1a246ff89fa0c8c37f46a78b1201943534dd984e607026ebc5630ac21152097c12b025e004a6eac5fd0c0615326e9c33b0a2604c40d04dd18a9215043074dcf879a0f142bd83849b9b0cec08f819c9b97144c090819e9b93144c09081a09b8f0cec096819c9b8b1a742904dc3832e370634e851c9b7f2f34507838d17cd36f61cb8a1e8b5f13ac6aa85ae9b7710846864db98cc614ca6dbc50f095214c242bc5f50bee215a6d0c4f91b4136d627686d49b6706dc166835116a536c618f865f192936be18f8c769b5b0c7416e83529b5701740ea4da98b8a206a6d3c1e70152088219ac3350e2e0ad26d2c565038534ae19885c50a1a0f440548d2a9b4702a4690c2211a42102a5d4c65f0cb231dc2b08ba90b7d368632f8c769b3f13cc3234d9d80c207526cdc565038134c627a8d309b3313a424b851a9b2f07042b485650cb90f9e1e883e69b2b109c245846c9b27143c29a4d9183a63412395c72b0c65363e05d808c9b1b108427b85309b17026c6c542c5858a0d0a6c5c0970025362612482829b0b108404f85b91ab1360e26a83fa9b030fdc6bfc56306e135f61a18d7598b2191a1f2c3d107c935ae2b3836e9aa71c543724c5f98be354a6b4c42d01b51cce33e87329acf14340548198989716a462586409acb10a423f429383960a4a6b0c50f095214ca6adc3d1081535665b383fa9aaf03d41414d558e7e1bd428d4d5389e21b526a8c6a10815353628887129a670cf46994d4b891e14826a4c58506f934ae695840a9a7f151c2c64d3d866e02fc39d4d3b86ee30025f8c49317e1110e22184e49a63143c6984d33816a1cea698c4a10a6534ae35081989a431af437b42638b0a098a68fc56903811cf639e86790c6934465328b2103262b2a680c3d909c933ee01c88fe99f31584305854b0b75334601b81be999f108c2ca4cc98abe0702652c06306fd325619982db06a531ee0b48d0298a7157c61dc02d03851c3e1d6870e985b016c62946278c1e1824124862697fb035412a41af80b606bc09e4b73887e2dca362c56b075e1b125d4c54b0c1d2e1e00c839915612dae2b5803b0385288e01981c286bb0d7461643ff8ad62daa1aecbfd17520ffc511835d03be2e1a1aec35d0abe3382536c03714d930e62898c508007064c00146a78ad600ec353445180c21142612c03506d911e623c8384982b15ac01d837297fb0d7411785cf06b92f862a585430c1d03fe069827101fd2f1601b827d16d12dae01d8370966b113465b4adf80762a1256ac03915bd1b1601a86c4954315746674a6d8abe28f613881c49473155c1ad49af8aae28e2369c3d30b451a4e12482b68d1315ec1cf86d286bb30e41ff8a230d12005461681b10d2628f401a803300622f845c38aa103be078c2ab8ba9178a15f430c86df14da2b540208b6b00de10243408bfd18ea0d74558843f184a30ec1d486d28d2730b400a800707fe288c3498ba903be2e1c01d803717c22a844d78bfd166a100460a4b358d262ea44d78c7b17f92b761dd8594935f) (q (ReplayFast.packedGroup 6 0xd443d2c8950eb3243c0ef892a8e53039c00388a1082e00a40c780a10a7a166c2e5c559022114f602e80c881cf105c014818d05ee0bfc2688305031e1e9407388a1041a00cc6518dd9106604442df85c10a8e19641a880c91c0614f41c08385095611d42398d448a7b0f1c440897112ba11461c887d0822304443ac40e78f4a105c014818f0316039c2ca858f076a151c6ef88330b7e08f41098113816e0322073c4170052166c0738cbf1bbe00a42cd8e030192114401a83c681cf105c014859b1c061e9411e80e70a8e377c2df809d0191039e11f80290b36105c70182f7060a044c06486690cc6192c22884b3094e0b941c28287078e00e40734451805214f42e541138052166c20b8e03031a063c0898013006a0322089c18d031e004c014859b03b60a2c228823d04321cd420b8e030f4a0bdc2688015106616fc2e0854b0cb21ca42e58387078e0e14230888511d2236445e804300de19fc694800302260334452488590f621a420288888f4b105c01485410a86158c2ac85651bbe20cc2cd81d90f4a08f446e459b8b362202419c4e309a202741fb47a5847e172c1e38669094e0e12018c0310191172e4428880882f20cc2e584170776107c21187a50b3622642a0854303b208fc11e866911b922662e58417077620cc3d2859b005201e449a8423083e0ebc06282f709a2226411e824103b215242a38ddf0b7600f4394889d8cd2196244cc5cb082e0eec41987a50b3600a403c89350846107c1d780c5031a0bdc268818f0b7e1704009854b0a8e00f439481d90cb208fc33447a5882e107c1d183bb017e15941068d77116625742048994882f172c41980bf11321594450820d006e2b743e8818f031a328c18482ff09a2137c4a588c9116637bc1c6895d082e24d46ec8d3708ba26646ff8239087e1e9244cc5cb106602fc56e859b0e6a26544598d3708122572442c7d10b36252c69b838d12b9172e41980071142378c2e58add0b3601941d387d08b9720cc00388a1017e0eec1d1859b0b0725742c18995081222ca2c1c583045e172a419c02915ba22021d0c3a112691d563aa81e303c223ea3aac91103be23f22cdc91903be241220bc2ff060a0aec0f089190b121be403286e71bba0e0a1d3c95d071a252a1d0c1e1123101e644081e3120900a61d087d100f2015c6fb8215005216241d34029805201e402b83a10fa208542cd8df703b60e9c02b82ff060a105c63e459b80ae37dc6448df8842b15f46fd4079874208542c8859500f1105e23a8ddc842b00a410a80bb1151085601489350ab2031c10a8cd707430e1c0398dfc842b24bc202893c8267159410a81c280f324140ee8918805300a40b7817b09b2137c03c81330ab20eb46f9870e826700a40bd89810266252c03d80c70fa20e544b84133826637da03cc13300520e842ca80791bbd0e86014807b005205ec3e88df91bc225744c0838f12e104ce0388029826600a4029805900aa229c46b88d90a9e102446f41338052136426f84170eaa04cc46c82ab074211f4348859b070e37f22cdc7d1074f031c4b88df512b90e86014859b082e23640608de513020e8403e87d1018e00bc4b8839512950e8644e898109c6136426883a707420fdc298897112960f7c28c87d4826706340c5813311b11d560c6818b026a236220bc18d05fe0c140c585591ae6105c09a858f0eaa15f415c475585c60d44470459b805206340c588d500aa04d409982ab082e23a22c8c02d1141105e2ca84d909be0eb41e0847c8053233400a802f005a00a401588850a86151c2cd841703f616cc2d887551132238c4728557018e239c1ef883303721aac64d8a39070e16444744833917e095c12e8cf911e51d560638007005600bc03b87d10b2202ec1c08df9115a22dc4b28754882f233444285470a8620cc0638007005200ac016802f118201dc3e885910176105c1c08df890672334014802b005a00bc06384e309a20fdc2e082f7060a137c44c88e311ca22fc47383df11f2192c143845d106623ca442c8cd110a138c01784d1005200ac06383f7005a0bdc18288af11b9230627182f709b2134418283f70a6a22be1a885c105ca192c14347598ab216fa20bc4e309a20fdc3e888b702821d542ca84168eab05040c58de7115d105e0c588b303261d6420b8754916f23044638389118623242ac8592910b2334014802b005a00bc27184d909a2031c03b80bb04820fdc47685410b76242432585350b2a0b9417186ff097a22dc2c28884916f041417f8305116d242617b830519dd22de15c8589116d23b6466802b005a0bdc18288ed0ac233ba476c2f7060a16ec6778dd505c923364668dde91bb0bdc26885c10b7e158432c48cd80b202ec06380730b2a22de4b8895d080622ca442c4df09a2115c26c810508fe23244a5895d110a2602450c20d1b492216232843b028e1dd2047c8a1011e25d445b8885077e264245bc8a1011e25d446e88b7129e22841c388cd0d0231d433f8cdb123a25840348985079235b438c89a91a9e26b2466c91d12c2011c45b894f119a242401388a1070e023c4ba806f13222b744768984923b2284047891d12e923b60b088ec919b22840478975119a258448ec3a513212336450808f12ea23344c288dd87762642466c8dd005a22140238037119a0054450838702b601bc46e88a1005a) (ReplayFast.packedGroup 6 0x27da2ffc4ed09d61f5a215c5ff085511265b5845704fa1152221c4490885021e0438b8f0f02021e0d68086971f06a43a44b738ac60daa454c5631151230601588c100f92d4e078803c969b0c4c18a879c95b3127456c4b498a0e37040ca4ad9891e125c3ba4ab182fe09c40c249fd956227f40ee81e313e527f65c781df13f92ac65a98b4903c227aa52bcb7b1426077c5d04a4b864200d401c88ac94730c0c17a82869447092c07580da93ef327413980ce93d322cc18749858a92150430449158a0e0cac34ec51f0d3a065a149c32d0525231e48a88c689a3003c0038100843b079c10e401589a2261400a460b8ad2182a4eccd1f1b3619524ebc1d5114e01840be49af98b233724d6c5951661190e2d5864293530c441a3499d862a191a2f4c5850bd10a66192829893330c9418749958aca16ea318c617091618c24c8c367007926162d28dae91f315ec2a6446d8b8a102a176c33b08d90bae6e6811f11f20baa111c55f0389087e11182ed043d25d62d285dc911b0cbc44649718076295a4b2c55b0c1507fe18981fe92c3001c07d48bd864622f432e494f807209fa49ec3230c0a13f432e4939926a00b413f48af8afe22bc00944a3894610a41af8c7e837b06f4142493584fe24540e1492f8aca16f2495c63d1add249e21484a309f60d7c22a49238a8e16f2096c12d0252004a48ec4fb194117c62f8866e8d370c4c1a341678d3e1a6c0b34919922a288c13f491584fe15a4141489584922252324c4f30b52192245ec2810aca22f20fcc1f9061d244601580fa921f0f74435446d8a2604c40d244278c2e109c245810d08d923e647c82b691fb23f452782b6921b1374267845691db23b457c490b8cd21bfa29ec50b0a7924263348c76920b048c6c84903801a075247ec249056523ee0d0805b18a123e62c38d2291e723cc0f181e115b123ce4ec81dd13ad23b657681e113c123a6133830e91cf2e544fb81e31699239602b81da848b091414348e3800e0752470c3150c89237e07a828490f70c8443d827e81d30bf410b40e5806a115a000c0e90002039246ec2d105cd23662648d8291af18f40f8830e8d7f047435f48d589560612466c6c70da1232603081d8918f182414148a589f62292461c28516d6033a460c0eb002522fe0d08c5d027122f61408283006e070a45bc7210d9d22ce1258012910b13ec1af888508a907e61e983d503f122be0f98238806700cc02448ad90f60a1a130c32104c231aa454c03506e5229e02b81d4914b0d7c1fa46d383e21b4a44cc67d068d225619d830e912300cc525488d821a142c0ca488589b60fd243ec5a91b3d21ee181821690ef13e46c24873804226ba437c025156121b606b8c9290d7009c51c486980c63792419c5691bb11e961cc8d6c8eb300945b944798b0211e23aac05518f5013e0278d2e8e8b0cdc39d4643862a190a1d0c56707411ca618f8da08e2f0ee462d46b380ca1c5a0e3c03b038d1a2619b8dc88cb713ac20d851e8bc7144425785328b07141c247810d08da1b8c2608dc0882f105420b454f85a60b9a29eccbd03290016040801f000914ee28581090329105e0d684910a410bae08f833b05650a662dc865a852f0a641758296874300e44f4426d877209b21acc5611a7104462978660811f2204088854f011d04ce02d80b6822304cc444811110ee100405f887a826722240888877081221a2088cd7b011d021e0d5874480530fb464e401b806604ca00ac08f0052005400d8d71022214f40438759060b192c17fc3510cc5021e04380e7003635c408882ff060a077c4918629124d0c16485890c85ff24540ef89028223156410688a100f200cc6bc85470b7e336420f8594803715646ae8029003621ac43780e710fa156426c82ff060a137c6b98481057222441488467108d006e014801b022214f401b88a08223039c2ac818d09b2137c0c58d7302d604446478007026a1acc23e411180521564088401b8052039c2ac801b022335cc448888d00521a242ca854f10ee0ec4444840110f501e601d88a08037039c26884df08ae006c01485590b1e1524304864b1129006e01480e70ab235cc4468890802b023c073802900f2006c2b288a1041a00dc6ec80150076070412b8881130223244cc894b02b610ec2aa8b870dba1a54074401b80522204014859b0b06039c03c80290b36044446c8905003626040a8804309b2137c29d899d09020d6433f806f070e0e4c38b895c86b3336c38c8c7d12b904460c684d909be062c03082b1054e178c23e813c80f300a408880791269044601480e70aca228410680370066005401d81c1022202fc44088b30082260449a894b11920e640b2806f0d0e1b841ac83db0b820bdc18282830c962682088c3a11c060322073c02909c6134420b80e70e521594450820d006600ec1fb81110742380c3aa43a1874222023aac4170e522284019802901911ca601480e70a7a1ca46b889348e5300a4073853d1ae201e229ec75510da21bc0ee887281cf039c00388a1082e00a43948213048214f42ac8d730b2a163c2be87a505fe0c1433480c90966016c6a2453d8e52084c07380071142105c014853d0b351ca60738007114200a4394859b0b07019402e85828e531ca407380071142105c01484e306120bfc26885590a9e16542c783b50afa0fdc05c82390486)))) (q (q (ReplayFast.packedGroup 6 0x1441e4802d132e157c06189a707ba154c00288911146008c08886db0dc21a3434384851116011c03784031176186449081e1127e29b4468815311e112162af88911146138426b84cf09ba314c0fd80bb11720204049443b8186264a1e4c051005a18f431c894d0abe0f244a68051128e18f42ea8cfd12a50f262dd8950877b12b4330897e861718f431c85ba8223008c6eb40c38c7a18e44ca405181862534088848706ea031c1e48005099e18e426e830b08aa266c42b862f087218a44168937133e09c402888ca855300141de41d1818e220a028c94d0aaa10ec48d80510aea133c31c84dd01ba10fc3ac845d0dae174466d82a915d215fc23089970c460a2c0e885c70be2219a21dc63b0b0e37a2154c63b0c3e188423082a915d2246a185c56906150ef61de87d0861b00dc51e4111818604444c140c38bd20eec2af87890b1e15e418580c31356261c314835c818717a41dd84dd099e157c1858455061a1e24670858f0af212142b680c30b3210ec4aa894912ae154438c85df1aa510ee2af8d5d0c7210ec4c789170cc60d440f089328877157c2c785791aba1a3c492843b14da07844a0468f8c7210e442f85a910cd10ee26b837509ba11f40348639136a26dc46984630cc610ec0ad877506a2061a185c63b0c722f141854485800a254c4c489a7136600742a987190dca31d4242886f13622f1446845e9800a1f42186c30d07eb0efc2ca430d8abe0c3444785950b1e0eec2bc887f0c52224a186c55f0c7618e45e28add0617243430441c5838a25b2002c1b100090716297804a81871384267878900660ff2025c6390cc100b627084cf07ee006c1fa4005805a00141c38d9f1106257c5b58971193a0ffc1c9839103f6095c1ed8437130625cc362844d113e232c44b800191d6054c04a80010d2a1a3a016c02d00a60e1c06380c30196012c2af8cd7038a0e24458840912f10716455840912a5032e10d8c9c818700141c3859512bd02f64af804b929a0e244b9402d870e00b403e830b09c20be418381c5017a030c186804b12e1030e270830b070e00b40e280bd002201f400282f9060e032c0bc817b0186362c48c81be818713841858d8f038902f606180bd011907160168387060e137400985e903890c361c380050b2a260c4b9838f12bd0716002838709c2133c2c880c701820fec64e80cb819607144ad838912dd07161ca838b12b1032e4a28947071e2522002c387000a071418680ca8bd334b40bc80da80973394025430d91f2253464e80c70435071600288f9070e253464e81c504371384267807919ea0fea0e2c8f9000a253426b84cf0c7a1384186856b0bd2267c454891b12e207144c1821b0c52266a10dc27303c224da0e2c8f9022318e408889a2819723e4441404b82f205ec141400591f20e1c10d888300b22d4447c821b11060e1c02c802d0616138418384dd1152070c0e2891b000a25cc1ca89831a5a05e406d80131b16363a002c25700fa04fc18584e1060e137405e80c3116a227c046804b0026230406580db11960014696843b130523e62af88f884370e641cb838712e6260c239899f0dd2236c6f386f912360a443e180bf116a246c1858301132e08e410d88129bcf11cc18083071a6e0ae26eec93706020c1c6ee8de583c2246a6eec6f91bba1aca6f0c3cd070122a631e863b115132f61ff844d197903fe01b80fe88e718ec2c284730c3d174e31e85d29bbf18ec31c82730c1523e631e863b11f1225e00b8019112d37663c489629baf0f8c1ad4dd5889618223c4c63d0c721e223e1c63d19ed1e26106892e8e9b021c3a68789034e1f0a6e0c4751949174e2c085d29b5f150430f4da18c7a18ec2b5854c9b3f257c4a6838d110535d618f8d749b23157c10681c09b0b0d441214031805600c26c1c50709da1a724f7c511066e06820f2c05500560792473c8e703c207744f74cf584162daa019c20b00652ba62ba8cf495b72b6c57481df13b506e601381b893e307744f84d7b8a1e35926bcc05703b1258600789609aef12742904107820e0cbc5a44d758cbe1962627c4f50942313a22fcdd70b7618f422f4d5784920b646ab48e18e5a23826b8c3150b5635d434d4d6f8bb235b6390870a9aa30d1466085208e630af41a146fd8dfa1cc26a7c5150cd135162da86010cb934e60548d509a5f145433482989a53140c247851c9a4701746594cf9837e0704003854103b5109e28584269943069c65045e389ea178a23cc06308f12ea627c8ba88b9b016c2e645838c2e160a19ac063066933be19483271025191618d864499c7003400380a0846f03ac11b4cd98ace0dca65ec44b05053286195853a992f01846814c93867e0c3a647c063070522a62c4854c8ee3127424d877087e70fcc45442b1856211f2644c1df173907de0fb85a29497292c1b64c7f8862284a5d0cba108b931f6191865c98f7148466082e6945b0f8c51649f789620f2a216c4ed0f9d10ae21689f6849b0934215489583162252463c3ff04160fe2218cbd1071a2fb211bc431046d10ce21988c698d732741b58cb70ace0a12633c55b0abe0a0262ec0390509316e27584e90fa5292e01d8a4a8ff7123c24b87fa98b30c8c6ea865c9877115c22c860706dd2e8664e8284971f027400949f78496319a2b2c565187508de1258236868f0cac1a347d784e2) (q (ReplayFast.packedGroup 6 0x336066805900a62c2c5868a4119ae101458740cd80fa004c2158237194a1654586403f91da32ec0e8401f993a0f541f58b6b07fe25c4348844d0856328c01f805307b607ec5558a4314fe28bc040801f019a19b2131c0371509096e017836c84b3293c15b81d48303098c23f40298b2a00a20bcc5590b7902f602b8178805300044838029126e02f40f18882817b00a40c0825916f2031c69b802f017a1f4212cc001120e24dc0ee891a830300a406389730002241c49b82f909ae133c18388eb030205a40b8827f1196260c29882590a321eba0c0c30111d6135c3e881a111b600a406389730002241c49b82f9099e0c1c1aa894d051e260c29881810a322b54140899b04b620b43f6428f8052031c4b98001120e24dc17c830702ee09fc4658259051e257c05d8484851f236c49b8301060e1abc4cf82b7051e20821aac8db12e60004483893705f20c041838355072a02f44c186af02ee267c15b827f11960a3c12c87eb105b064c05d88b485ff18ec31c85671ba900a617f80288f87171440f47898852128422a430386060bd413f477581322e3a38cc719154a276c0a18a7a8e3329d44e08141139900c601880f88e2b002c69346e7830e0a740bf46c585b22d8a162c31105891a5e05a8dcc8d2b0c4416383448d1f0c4c6ed4647862a1c3231ec5130519187e26784d70a691856247851a8bd30ccc2f4460d85ae32aa2f8c49d0a3517a616b86928ba7287c0ef8ba6886310c457345d1880629122e3c49d0a3916ee04f83f68b5f02d4176428d816a0a322ccc3df07ba28c22c4c32b0d35160661a8c370c562f0a2bfcb01145a2c622bbcd6f0a4115c66de8bde874f0e9c440456f862a21f22b6cca1188e376a2b4c32b19820d122a8c2d706a50f9e20883e689bb185c5c94473871a278221ec31d05ba36b417d8241126910ee18c8c5e887301ec0c34437881e16ba218c9e703be2bca1f7c8f315b50f26287847e877b0cdc61c43b38c72198a1d1c33d1b910c2e218839307322f1a154c38b14050a3619e8c5084370f8458241c585421a5a088c5410a8e16fa065c0570229030e3028d5680970c6c2d584ed0c8d011e0258047164101e603c8aa708ce2c4203cc46508c62aba028c4571ad61162025c04b00a22b0c0c98a5c80a30e3c688404b958e064c52f4047962e0e3c586402d89ea14c2002c4f91ae900060288047000225bc0168da112e2012c498827312f618a4002404b8c5a00164be857912e500060008005009600a62ca89a2800b00b41d880c3000300b44b8800104e600142108c9d07620ecc6d089370c5a267c44185871bc90016002842100a200b464e83b113050016028804b131d0006016897116d607ec02880050ad60c3426784dd08b20ffc1d983b1182a0f6c1f782571196266c4c18883113e10f400c8000800b00b400283b1126e00b400283b100a201e44cd400580a2032c0168029018e01446d0856d000a23e42bb8579022221d4496893b126624fc4a185990e321b944a085510bbe1c52088c307060215e42be82b50222135c26e847d10e2224c43c887f051a118c42041118afa15e40f089170c5a24a2065c99b126e01e6317898280a300b44b882f9060e01e402883af197901e603c802d076a2b740654079805a25c45b58cf50ad60c34023825703f625cc465889f075e0aa400f8c9d07fe220c1ed84370001014601680470c72032c10d83bd1829011e0888051005a011c1dc807913250446028802d1b4201e44438111127607844c9857d123d0446028802d00f2103410d8c15019607141da899280a30144206802d1b42032c08883b90aee17544454111805a103410d8c150196135c267860d018718e40614051822201a4206802d1b42032c10d8c15038a175418583cb0b020142185c5770af226cc4c4862d127d074618682ee838b00b42b5803b099e137465c4111881a00b431c8047076a086c60a84ad018719844d140518baa265a023c40d019600b6028802d11f2011c65f80650e6a08b40e24047822200b447c80c300d20144002894d123600742a983dd06b61b5c0f089371bbe266c3e18997038a15c402341c5916a10144cb4047929a154c206805f008e265c2cc866f0bbe267c2c284731bc1011e11a85d2805b011c4af80470059030e0e2804711f200b6028840d005a18f406189630baa0c2a0e2c04712be0714028840d005a10ea0e2c051081a00b4002863d0c76133c26e81c5110625344cb83dd0b0215342b4899b03a2260c22a84391306103426b84cf11d614c428c885c83a30eac3e841c58baa01460238051038a074447c80c710f107160288111008e00141d1894512be154c2af81c514da377c46289690eb21b5c2c7856d0aee15e44b3896b0b32177c33741c5808e24b40e2895b079215e4316896a8793157c31e863b0a990e8e02888f9129a0f2449b81e1123616241d188f9197e08b445a8041115215a44cd8937003a00140b28ce8879323e44d182ff8c720bfa1d1c98307461b9c6ee4111808e04446ec430b99fa259a088c8f90f12264a028c04712b223e44b9404780a2011c4b98051005a157c185855f008e0f2402880050c7a18ec4bb857f12f215bc2cc854d0af215f44be8913022200cc44d41118aa6044436b8cdb0cde1854574457f8c7a33f2023c63d008e33f40238cf3090b100c45a40478802) (ReplayFast.packedGroup 6 0x1be4158404389fe1972018c4a71a39009e15782ad061d00961ef838910d63504027401980322cba00fc64b06b1006e2a585be803300644f28595077e0eb458e8b110806007a00cc0191612006c1cc8397004e2c9a00dc01b15e2009457e803114da010a018c03100322c2402b835d0aa62a0c5c386e10d0e006c578804500322c2400e803102b601ba02bc031004a2bf400d8af1008a0064584801d03be2b945368d91150609cc0ad8b3f02161d62029c2731b2100c600d8af10062010e0ef8ae480632c9c2af85931622157c56e8b1d19c2100459d402795ba2c72012c05d003701fc018802713ca0064584801b1506009430c8a470082010c3408c7504c5010e0d8806e8063009c4f2801b150605640a18afd0dbe2aba013c0191612006c541802511ea02ac57280c1146a1864523808107ea2c741ef8b611676009c04981fd06ba08541d6839e804f1a3436d85d510e60d741c38214803715f400c88f511ee009c23080530036279405e805711ca00ac3878b2719660ce403c80d302d21d5415680130b9a31440f984d309920c3c01889011999006e0298b1d00322c2400e839700ca2abc021806915ca29b45e28afd167e053c2aa806f0d0231d41ad83dd07be0d7400d8a3480d3014c58e80690afa23d447b81e315fa1864523822f03ae0a8414d8b4301c63612032c6df15fa15f40f688c880a7009c2be805313ca032c1dd83a500ca2c9a065c0cb15ba2c9a065c05313ca009c23086b30afa019603c86df00ca2322029c02708c202f41df870f164e079403c402780a629b4572807f004e27941df80ca804f006458480270dbe2abc02182630dc21a1c56e8b2707320544037426380322c2456e8d5f164e1e9459f407f963a01fc6918cbf04c501fe03f8b1d045f08bc2028b3a80a7014c2ca406583da2bf2029c06513ca2bf40298b1103da32fa029c06513ca2bf42be837504da348c65988c903ae291c5578dc7029e014c1dd818509061d8c054875684db2bf403289e503db23d447b81e315ca00dc02482230456099c0f6406580ae00ac659806503ca034c1df83ad002602bc58e82639622100c523406580ae32cc2be88e516c601941df83ad163a2c44201807f8c32291a032c057196623d40558ae5017a2c9c00c8b09047a01941ba838b090620bc0db880680332cbc00c89e5017601fa00fc0bb148d006600c8b2f04da2b945368afd11ea00e400f8aaf0f1201760f08af0803f0064597826d15ca29b457e88f5020a0784578826300ba007a136cb2f04da345c588426d965e077c57886190afa291c68c8052846b15ac186401980322cba032cd371621006600c806513ca01fe523826d162215741dc807e80cb00640328a470aba08d41d88cd71a2e2cec1cfc409162108d65238b1d0806228a032c019148e019455780631622014c2ae83b100ff335c2048b3a80cb0064082801f15ca01940ef8af080cb291c2be80651a322c44029c4031639007e00380690066007c033857d1a32032200fc03311420dd42bd839f154234641ff801f19590066541807f00b6014c02f805d155e27945888af1028600646c38b270e5a0e4c4558ce715d101fe03f8d87164d01fe47b88f511522b9464f8b1111362bc401d8a830176279400c815b07262284019804904460d7451a81fb0412080445586810cfe1a2c66d8ae900f222bc58e840107c22cec049823500fe02dc0cd89e8915f0ec42ca48ab808a01ba454c8a90c322bc2454c0bb03be2792451cc9f16211cb602d805f00f11b5627685f50e5a1b5244fc00b000e04e22b2c4a50ac9098e00082629137000456f47898002337a306c3330c191b4e27a8788817b0f0405e40c38646030a07fc16b01fd155e27f8d448373155c0dc40ab800202aa2d9c5b30da5226647d88be912f161c4574893863e2ea2447cb731495221e10688c6910706ac48a4261800209822c1c1ab0b0521fe19484bf0986102c69086f705d2226243cc639133121d62578d0c90e3108c25985ec85530aa4504486f818e14da433c4210d5d217e33185e290bb0c8410b485789e217cc24588e09083129c29b482d8a0e332a3f6cc491b690d161a287eb8e6618ca308c4230c2104ee09d815702c2058c4e0413b827627ec0aa89c2827704ec0a98a888f5f1ebc3f5814902a629da3f5c7af138605044e747af82ae05840a689bc8d5f13dc6ac46a793c22bb40ef8ae08cdb10641ab8bcc8adb10446ad45658c0a2d1a28cc57b0ae50a5608682bf0c2e0cbc14a4355801a001c1aa44cf86ee2fc2242c51103910fae084849116910fa619e80b503390d5628886bf0162067a1a3c4910a390656288873b185a06820b3c16703290c1e0d3856c85f334e437542ef884614da15bcb6b0aca0fe2147c05f06fd074618a8346839313dc210853481df04640918774819b00d41f98373007f159c32e401f803e033468b81c9193a0fac1f4803f0192186457540cd839232741ea83ff12e207440778ca3161a32741f483eb019907460e483ff193a138c26d897100020bbc1398b0d0d4e23b20e4cc9d07aa0ffc4b8803b0b2a072403e8013085608dc6528b0c83930164586401f8392165400f41c987fe32741ea83e907d625c42ca8b0d1b8210ac65180cd80be032201fc1c9193a0f541f484db00760ffc4b8856b019a00fc68b89dd03c22bd45368cbb05dd))) (q (ReplayFast.packedGroup 6 0x19723aecbcd180a0e6450747478b6e032a370c3cd0af60f12083c32f0982041a36ac6170da9153e2a787d8865f0cbc30b853c868f140c1a3469d8642225225bc515096d0c0e10083028bb307cc2f8454f810e17643f184eb0a0612440d6854f0a391a3e11e87a68817102c385460785ae092445e45d98c0e1f1c248850309d6106c2ec851a842b08543dc45d98e161c8411f87a70bb219ee120879e8c0f021c3f144c7847e1e9a234c469098d0fae19883ea897f06b447d4087810e1f62045c7ed0e0d021e0438513051a022a043c4bf010e1d7225fc4bf0356021c045823f0edd12fe25f8507010e022c3b7865b0e2219f42c4823d0ec117c619c8cf08b8f02bc0598012810f1e342e384bf010d171e11e808a810f141c04384eb0b8e1c4433e87c70f3e0b4c34787c689870b9457f82cb85961d9a25fc23f0115102e39085dc874b16b42ee410b8b8a042a10ec32d0439022e04587d8843b072c10e408b81161e9a17cc1e706620f442e28da28117022c1d2875103521e341de80a30a0a17142b6867b0e16103c28284eb0be1022e045881d01160e9430382f9077a028c25f84c3082a1714205867b0e161dcc29042f9897e130c20a85c505f21fe2303c415074a181c34e83bd0b9e171405f8b1a8d3b022c3fc46078662105434e408b8836181c04583a50a2a1984474878c8c0f181c370849d0e8d1b8604585150cc22c7c5948add1661181e28384eb0a3e1c142d0cc450dd515de2d083d880cf019c6c541bd8c0e03dc0de431986321df225ec5a90b5a1d7a045c5770ee215dc2078515084a18e41d284bd09fa10a404587a70dc21e323b2c6eb0f19022e0c5851309ca0ef404583d9162e150c69f44bd881e145425e4577883624344578765093a173c0628907164a15dc51983af07c62c1a457c90d115e0e922d0c5a1061d1d963b287050a0a196a486c5cf1636241e2e287a68ecb31143b286eb0eb923a658f88af817e0ef22ecc4110bb106c601c88e882bb06ac0d8413b8276057213bc277115d04b619d812c8fdf0cac3f743eb83520faa481c32906561fa20fec4ed062a07f21d2c7d9081e0e92480c5a9133907c60f781f107b1017664e805c8a9f1c4433e854e91f712741698d5091f30ca434d43a591f221ac1d287508bb317142ec48f99032173c28a866910d6171459e45d98b5a176247bc31319b921ae3e381ad0ea120362d4880c83ef0f5c0fb412f9b5604ba2a8c3330aa10bb60178372825f0bb4481812e890721ac55e442f885e120a18dc333063523d60b7816b007a21f2479c4df061d193e32785b11a0111c6264847091db0f2c1e2855d19c1238e2a28c6c825f0bb4471812e885f10bc31046018c02115a035c58500d51806300836e91d707bc04648e991fe2b5432e48e789da19fa2d1c4fd100e19742d18cc691c313a43ef48db809a236c4fc81df1719236e0f189f091a72be457081dd15d923460178cd880ff01fc5e14863809a2ecc0ee8b9c80ff01fc5c2415d95ee26fc4ed815d13bd20f62a0886290770634648469d81521a722b2c4fd0ac920e641e883b06ae20e2465c5850af20f2a447c36b0ace223a463c5a318b11dce24e87728fdf0c9c3f744bd897a2c523e7c4ff18b11f2e24d84970f9519fe24d87ce820719fc08148c589da1f1245fc4e90f7d22ee240847d024a1ac2144c1210a260a2468d4473960611cc58648b9805e00e40bf484f87fe35fc10b48298aba0dca34ec5070d39209642788290be6209245ac4cb16b122c612482b8915f000447448ab92e22da422a437586ea287a454c1f1042d074633e81d091471c4433e89a890fb049443e4777892e12743bb489b85fa23ec67f488389da141443fc5c50a3635b42ed487d8236004a00dc545003521ae0a18a8e896f2b6425b41f5847207d42df482f8b8a342a403c5b70b6215323d2c5c50ad91e26257802c8ec70d8c1fc46758dea366229fc6750a7d1d6616686348aff0804104830e863718ec657429381b6004a055c0ab0afd091e123829282170c6c085475784920baa396cdab03aa01845bb470f935e21f2041c33b025a020c39d46e18a1a171405486eb0d4215b225bc4b716510e9616983a48db70ca466246b5866210540548d8280cb06fc68f80648a47104c291468d86c6373a343c4fb0eea0d9c5b741838962060a33fc59d18ed06962e283311b4d04be289812f034915a62b48520886f141421b466b882a146a322c0b10d69179e6e685990d69174e33e869a8b3302c46e3429783960a5a2b8c4210bd90c361868a550ca9100627c865f0a650fd6640801306ce115a1f0c37d06fe1504003836e851311fc2c28288877f129c01883bb9a1214da10ac62304290ee632f82ee876301ec0bf418380f6060a1d6c5ef0c890e9624e8c7a873f2f0c50f81e1174d0dd65ef838d17f5032e27c865c815702ac065412d8a2204b40d0430d87da2dca158c31306850a86060829b83e60232111c037044509b617d8c64820f06a408342638bce1962117c03b1975086e6c08866842b185c00c41fd893a330a0f6cb7d1746077c50c41d78646183a085c5ab021506c620a85c5015221fc441410b882a13b462640cb8b3228aa05ec571182102ae2bf85990435024e4738b9516ae077c500407f83ba2e9a03cc5d3170901a63358b3680cb2dac02ec037019d015e6408c84808b) (q (ReplayFast.packedGroup 6 0x8a61248905045203aa134c56501ea24f4302817d050a24946d24229831e176206ec06901ba059e1f4828d09aa02d403a82a10d7d037614684d7099208fc0c5851501ba059c19186690cb20994139822882cf01a41f480dd02e61a5c19e8dc90c46006414684d7047e062c28a866502ce0994139826f0453323421841678a2a199459486291681037606e832300d20fa408e828d09ae132411f833d031614540b3818701d607cc043889c82cf03741918069051a135c26483e9067a02d411f818b0a2a05b433489e715fe059c32c40dd80d208fc28a866515fe1a5c19e8dc90c46006406e862d16510376034823f0a2a19944f380b515fe1a5c19e8dc90c46006414684d707d2062c0b680dd02cf1304524827904d20c3c48c80c904521ba459e84091625037657f862b1681021e13d826a80d3095c06e823d07d6021c2a785c10a2a1d2c25e84ab00d1021e1f580870956059a25bc6d10dea34a21f5c4b7135a12dc1f543d58dc20f342c7855b0ab2221204cc1f3015e0f5404c808c86171f8444687b6839f15042a181ce855331fc18582a8837b305462e415987222fb20a2c1590289024e0158ccc80930e7c024809281ef1324269833d031603dc0de845d007a16f4134892a8983078c57344b78a2a19a4255c257047e0372217c42f08fd0fae20f8415163d0d1e0f98a5285af07f416b80dc865f106c48042d78ea206a43c642c389da1d3a06ec0dd0ea104d6446810d188a1c146a58d290982145c1974107863a154206ec19705861e9c0fe8491063a11843c6833102120fac260853d0c26041c199824905ae03742f4860d0e2a018409a818d04fe00042bf8934820f1e3408387b88587065c3d381fd09560d1c25b84dd091e0b0c3a744dd8652140c4a1875a896f1d4c35a876c868f12dc0ae86c7068e1c4433e8ca90f1512de46283eb0f0112ae0cb846102cf145433484aa81bb0374198850308c20fac08484c102ce14f415d86130d26325c6554197832e1f8a255c6ff096d065e25587a709c213740cb467582161f9a26ec2410f3e0c7416e85150ee219841208dad05f6137433a47718cf615943abc3310a0e1f7c24b80a9105e10542e2821c8ceb0cc428389330216105435d86750fb9065e270819703521d420cbc4e10f4e1ad40cb43d1866202a46e141978152065c1e8849d0ef10f46043877707a21dc20cbc3310a0e15e40cb4749882a148226ec4a501ea137233bc67700951c7e03a891a8dd706ac3e346c789da1e2a323c4ed0fc112ae0fe84ab0f8e18ce0d5878c804702a401144ab8f4e1384255815d0f8112ae3d384e1095605743d386b50f8912ae27084ab0c0f05743d344ab8f4e13842ed849d092e12ac3a445db8dd615e620a8dc489c307f43c644dd9272315a083c109093a041a241c31309d21c32161c4ed0c8d07f63d381fd0f6505662418159029e29e20a2c9d5140205144e4421d86961aea0ffc2c30c6507f60fe821d03fe1f1c34482dd0e5a13742e788470f860b0c0e58b9086971bd4363834b0a35137616e8689066e1d5c39686230f720b0c0e584dc895715943df421d83fa1d443e3854f093a0b542e284150bb6220c38d871f0fce1ae433c84ff048218d43cf85ef043a181c3dc41f989c207e2160c2c110ad07f63d987a7068214540fe81ff0cd21ee425587e30c46185c2e785c5188112ae2bc85cf095617144a3c59518611f6e24784970fb521864308617108907fe19d81fe83fb25240fe83410a2a19a414c894683fb1d440d68505065207f23b1c41f016219143ba87629293153c3a849478682145427f83450ea21e7c2d281ad11f21b3c20a85c518d115e62bc80f10af2048403a817e90af185c42b494586261e7a4a1c4ed062a250a0fec7e703fa1d424a1c48f198524066aa890092830cc46b343f589f60fd249dc0ef0a7e1dd2149c07502ea0a4a49bcd1305d124ce054882e92632354509492d809a0e6c4f5492985e6318a492c00b000e04f2484cbbb1746078450c48d58eba0e541cd8a02914f016c65381328f9f29f45398151137d1d86004800702251bc60048e0480e701dc03980128d87034c67642b39b56229c064425984b20aca35bcb730ec11a8e0f884e48ce7061413a817e8c93048c08c8d8a8c6f2fe45ee8c0f0c430e243e845e180c206122bccdcb046e19122b6c93902f9039667180a11902039229fc24f01da35a215cc61d0571109e03d84b1030d006e00d862087cf0f9c0af814b13a50f9e4ff814915750f9616b824918ce163c6ae85790c190f463028926868b0c8c48442e9838e366c1fe428980f6107c06441ff85b21d5a0f5c4930c6507a62498344839f16d43e741cd83ce23e435b81fe833301ec46a40d18512372a011c5c508220f442d484f30c6e062428683310ada348437886f705d207a40f586ed189219cc35186bd07ce0f943248199043e008c2aa85e101a207340e7853e852f185c161810d084e1b0c14b49219ba232c248fc31509e635f248dc07100251cae20883e48de7185c213848b0de61caa48bc0a90f49245616482b092270b2466e40eb81d603c4009490d850a192c43d48fb975a280c0f18b5c91d313e432f853491a70b4415848af881a17723fcc2c911ed0be6208850d05f11fb617188d28ee70924143476f88460efa3b3c01918c22cb23b0cc15042d1d7e19285b70ab6) (ReplayFast.packedGroup 6 0x47c26a80ad127614fc49b8013190201d44c8406b8a260484252842908fe346c0e8806b124d03de3f38167009602d408e81fd0a2a07340b6811d0b9e040c344831f0f86211c40585570e5a070407b41038cd2040c428416d839a012c05a811d0b9e07f428a816d063e155c39681c103221e7a0b6c4610c4619a40b6883e839b012c05a811d0a2a0d0433481cd0fc6040e31c84fb0316040a0e6c5cf08c2188c28a83410cd21ee40b6c5c50c2e31020b3c0b5009604743d341038a26372409084a5085211fc68d891d05e21614081411d89f60a341f481670132073426a811d022e1afc0b6877506ce0ba401e41d1885203420e6c28d07d20264269811d022e0fd20d5c5f70355065e19487a681cb123c0cb40b58fbe02d462d80e50d121f8c244810d8a0a1f64086879e836b185c3dc40e5816a316c0da80e51ba61f8c389850100961ecc24487d90f3e1f1c3d3840f0a361c4433e87f881cb02d462d81b50a0a012c3d984970fb21e7c3dc87c70f4e0af420780e511ed06d602580b50f660e8c34b87e30912141462d84150a361c4433e879f0f721f1c15e8327056102d647080b483570afc3184197857e1b5205ac0b5098e062411f81fd0096145427f831f0f3e173c6cb819709fe08fc34483370e26373416d811f09aa02fc05d80b905d606141fb824f096a0d8c2f341978e5a06463dc85c501ef06dc0e58b4a81cb330428d40b5816a03946e68dd301461f1c28287df0f3e1e9c3f181e7082a0ca42e28489043a0882072c0b50fbe1f1c0fe831119de14143cf87b90f4e105415e83430d921b4435c86f5105e146c05184891b961f8a05ac3a302ce0fa405a86970132047408b86bf0eea0644064840d0a0a012c07280f70fbd039607287c681ef146c24a84890f990396388867d0f721ecc061c3270589012e12b80c305ae08fc02580c301ca13b407b82c3035a1f1207bc53d11c20392061c0e5018613ac3ec40c384ae03dc0fe80c281ef012c072823f01ee13a42768515032e06ac45f890b1189065e3c5890b0f0903de04c823f0a2a059c14683e9023a045c3ba88e1121603da0c8c09d083e01dc06440e581ca012c052886a81cb030c12b81fd07d2045c08e828d09921a5c05a8167067a3724052851501ca02643ba86bf01d60a240648ca5081a19a40c880f70fb6141428d81970e0903de08e80eb0d7e045c26a84c909a60fd41b3817308ba0ff45a9827901ed065e31185050a2a12d4613898d1316299c5f987e3080e11a20c8c6690646242c1a28659096a0fb40c3827316a5039612b80c303fa0a3426b84c909a602d41f48167067a37240c585150322121c3ed80f518ae115c22c826504de0c3c0f986bf01ca0d9421280c88323095c06181fd0d2e0cf41f4811d051a132428280b5014a14540c887e7032e10dc3ec4197900a0cbc3cb41918cd20c8c1a286590222322c2fe8603146e076c11c40c381861e320c1c92519c6320c05040a584ae029412b818301860b7412b823f032e06442308487091a1fec62b807b0fa1064612b823f032e140c3d3841510fd060e11f81fc8187030c0c141898cea1e7a061c04b03521d4406182570a2a08fc0cb84610f4e0b7418e81910cc232546d682fb03121f7c07a843d124a15b20c4c2970f71030e06181838dd6012a061c257014a064416e81830c0a24f4061826883071e7c09ac23f0eae1e9a086c5ad0836102c28d40a5847e0b5a025c257009607f43c682570096065c24781f9021a029402587a7118a0fac47c85a10d91043612b804b032e123c12b806905ba0c740f480a501ea012c0cb846103f213b40c1824906662944213856d085a24e45b5833507ca11ca052c2570096065c052848f0219029612b806903d209ac49e85a501861814191804b0f4e0cc40c480f5032e118426281d1026a079c47c8313039a1b2405281b5048904d609a8792821b095c03481e904d6030c02587a70662065c281851d16921c44086867d061623e43da430b80d207a4061879284d7095c03481e9018624f4302804b03fa0b74134c8df0b2209a20fcc04b07a21e9a0f4c04b11c2095c0cb87a708c21f6c28181fd0a3a1c14622876481bb138c0fc404b809603720c1c7b7026a1f82025c069097a03d402584dd065609ac06182d9169a0c2c34d86c9188a1b8c08286c50306184c1d68647085a0b440f443ad897a01a413582d901ea1374195804b01860c2c34d86c9188a1b8c08281830d96312425584870cfe0eb4461430b87d61e6c25b88dc84d71374195804b09ce09ac34d86c9188a147c185426b89ba012c13544e7897a08fc29e426b8f2609ac3cd44dd809601a425e823f09ce030c46284dd1a521f0226ec4bd00d208fc27380c3100a1c1c62484dc89cf012c11f81d18f6a04d43e0404b80d212f407a85650096139c0e8451f89da35c2273c32b0852129434d86cd0da219e437a834909ce17fc22c82d1094617bc473863483a30fac3ce834903a21c42025c069097a08fc2b287950f8a012c39f86f5047e231428384150a3d145e195851689bb08fc26e453d9a9e1bfa28bc5d30e211386406880889bb012c42944bd8f3e12f406ec0dd0f1912f626084bd0fbd130611f87c6897b13a424b84ab86261c32218c4970f310fae276879c85430a04000822884f717cc3df426b911a1a7c37d858283c7287c5e181e31709))))) (q (q (q (ReplayFast.packedGroup 6 0x19627c81fb095e042c0d287a703f2108404c87890a6e134c26a81ab07ea03dc2ca80650fa201c409180b3125a34420fcc7d908220e920d6c7e303f206b43f341f984c606b433181f91a9a178c12841f98f3e06b43d9878d0a1609a443a842103f21f62134c78d06560b2421d87de84c7005c3f242518fbe0b043dc424789ee16ea10ac4231a1906b63cf81ad0f6507f641088110b9e20c430b85c51a7507e63478269119a245a0d6c1ad0fc61a3c00b87e504d21b3c39085090a4607e43e884b310ed07e613486c90dde1e3448b87d8835b005c3f284f906aa353411e88710c460dfc0d684af03f2216c40f8523116e09a20fcc1f91026073440d41f9859209a436486cf0d821c840fc8523108507e630b8246839b185c26741ad8fc6030e3dc80c30fbd06ae1af88a50c9611520d4c1a9183e2efc3168c3283532edc610862f1781065e498826f0eba0e5c5e84189959e29a40c98b2a82db143c2548db8818706ac39980c282432f842e4411f906a0b0441040a58b5616a4400406997fa324a00bc069002e06b40b64017823e005c3e3823f09da01a43a881a9024207f4052412189da07e40e68db4823f04843dc811f002e01a43e387510fc606a43c6863d077a1e9c051832d002e1d4420a85c50a0a12741a586bb105e19ea090c121023f047c00b80690f8e1d4447081a90f1a08fc0cb4121802e01a43a887e30352374c3c6411f8fce048400b87c70ea20c7c24882d5082a047c38587090e4219e431a85ef12ea010a034c189002e01a20c4c7b30312005c0fcc49d0ea1062612881f903121e3431e82150fc509460fc80170ea21ee42bc82628443331c12841f9831213040c4823d0f3e0c5c00b8751058e07e43f185af0f1a10542b441f9802e1d4416381f905cd06263d382bf044218fc120818884430b1415f82c302da08840c587e70a0a18e40cb87e3082a144c1de8d77123a028c38283cf0dde11b2162c16d027e0b0c0fe825701fa1f7c07085cf0b8a2a0215fc16d058607f43e3831106520afa161c78d0f4e005c3a8849d0bb50afe20a84be836b06d43f142238992134c4b8822308ad0af648b86a11281067630b883e80bf0dfc652805f03390ac63ca8297836e1ea2122c925117108ee08c8b74832f065c3f3812109f6173c20a816d002e091424885150f4e17143e3831f0476107c1af81991b2e013407bc0f70f3d08ee23084bb0b2a30720cbc16d035a07f40cb869503f31b4437a8416833316e45a7416d802e1d42052c0170a2a1d343be82450476029209ac33b113d048600b894882071afc09940e5843a1972025c4fd08b206c422a4017809609043e3801709da1f9c00b84eb02da1f6200bc01701ca0c440908505082a1b6c3d340e582060392090c23d0095040e025823d0c0d039602581030f19005e3e386330f8e012c11e81970206005c07287d90ade1d0433e82c481cb012c20a810303f204d414b812101ca1f8a090c04b0a0a13ac28d810304ae1f6c3e58dd302420b7c0cc413589d6141430a804b0a0a08f40818705026a1bbc6e680a30f4a1e9a14bc1351ba61f8a00bc7c70c660f6c00b422985b208a2146c7af0f9d09e661286b680df001c037406588920192137c48711a909ae000857e84d30c44489415d86560572131c1a91059091612b82d6844304fc2a7421d8c72193a04ac3250b45022e1d7830c80df002c34340418c76098a00bc1f90c7e1454333804b020608f404f804101ca01bc20a85cf0a0a13b428d80170f4d01be025808b020501062e782570c7e17d42e18907187d005e02581fb027e171451f8c19018e02fc5148a710082005c04a868b0d0201bc24687e283f31f643f3816d9a5e012a09ac7110cfa1f1c188816d0f71040e11e81fc8097012c3cf406b878a14641e6404b80d618fc28a8661026a0874258804b00f6019408185c10b5603dc5c44103883e0d7c1ea406b8fce01ac09a821d03f201ac08187d905f2131a0fcc31f03f1059e2d68166843b1f4411081350096145410e81c7037e33240e0873700ca001c2a084a5070619841ba421d809601ac110821d0f621eac20e8676844301ac09a804b063e13f46cb87b3043b16540db8db3170907e603d84b10aae0d7c20f81eb8dc2163c1e64135826a1e7a0f4c5c50fd1079e6688737030d0746492817c839b1cfc37a811e826b040c09a806a832313440c280d3027905b6193873082cf16ac432415d8662206208ec0d3020104366048bcd07c628ea085c1190a7d03de0db87b280d71f1c07b8103021a01ac0ae878e80d71624364806b188a1d943d340f78206043407b8507009604743cb87910216196a08ec5070b121b4437a865b0fb103de07b811d091e026424387e302ce126c3e8416780f60d7c20f84a3078a0dec640411d821a105408e852081ef03dc3e3410b8656228a07bc103021a03dc21887df021a040c28b84e9069103de035810b01ed047e282866a82170cac08584e90f321a6c36886f50e910476388867d11b90436035863282170c44386410380d61e3207bc04b0f5a1e44241877c819f0d940678d1f007902d615f861703d501ae05a80e500d61f8a072cdcb016202b46408121094a0ec40e8406b80d61f64275848f021901ae05a804b020601ac3f180b5009604740fe810301ee047c072810b0ffd047e0728812820713ec3898dcd0b32) (q (ReplayFast.packedGroup 6 0x36410b85a5107a117c1c0808f13020e4c4ae405d92e2017422b85e50c15036e155876681b30c2435140c389ea098a009c263008e061c00984d308b2115c2b3836f0842027c35783050a6d004e6c68051008e1e242ca80c51b1a05fc26d84df0852329400983210185004e023817f01b21e2406280bf09b623ac0098123030e090416f40c38052061c3eb80c3042e28e4222804a818723fc025c2a90fa1011e038807500f6031c06080bb04c6094c27c8325008e12bc3c482c710ee134c475804b19021802023c263018e094c27c8db70482030c03280468187094c06d807b00ea030c09c8177060504e6061826304a613e409c8325018e02ec060807b00ea01c411e824101ba0b1c26984d911d61c7c45988c11446046413f833f04d5030e13180bb0182031c0bd819d058e23aa023c26304a613e409c807b0b2a031c05d80c100e208f4120804704ba0b7c0bd80dd058e134c475871f049e09ba023c07b1b6e1eec03a810101a605dc2e780c3008e1fd40f481cc8273031c09c85ec84bb01d403d8253064a010c13180c709f236dc12e80da808735fc1b686ad008509761208325018e02ec0608199061617bc065859107861654415825d059a2a2a185c5950616192c425884d08323032181c595064a03040638303121a213c2c888870fa2043608687d8861716543e8810d1099094e13180bb0182031c03d82410b2a198c29b84a902f605dc0b884af05de23ac17c832104a50be62e182eb18690bbe2668c4285d7019441242e989ee072446c84d51b010b1e2668b6684d322d46db4027804e3672086c4190219094e03a80710e3e22cc134402390921fc4011881481b7098c0638537095e05c40bb80bb018213e4192853518ee196426984d50b6e0814046871f01b6288c129860e8397104c3e8419d80ea01c445980c704de05ec26584d30a62098a0cac06d143d05e621184b301b904e6038807502e205dc06080bb150d04ae50d8bf7071a2f62068c26301a212a43e882dd06aa34cc2e7837f0b8a12a43f18377039a14bc60140d18fa2017c16e83551a66144406880dd06fe173c2ca85c517ee307406383931435045e0688d4d00be0b7469985c50b9e188c07b8595185d03de0ce885081a312a406840dd8a6e342429840d19b96034426580bf0bd9017e16e85c51a6627bc3a280dd00be144438980ad025a173c2ca8b2b0176286c3a8815302be2a7c5de8037054e2dfc0ef8ba480bf045c69980dd0e8a02b405889ef066e0b740ea805f113e065403e85c50c46173c2ca80f716562a7c50d8c2f02a61daa07bc5cf0f86211c0e58ba480bf1d14288805f017e1e2202fc9ef01ba045c699833700be173c08282e905ba171409584210fc60734284884301ee2162095c595048217040b38c28822f34cc2e782e905ba34f40958485022d04ae69e87231a660cdc6e9812f0e8a27bc09580dd01620ba40c58029027213dc05a877508de0f4c2ca80bb04820d440bc83f9125e27f20bcc59507fe27f209ccd3d1a66173c17482dd022f090409c40dd88461d1405682e913de0b7469985cf0482045c06e8129025a04e43a280ad00e6108c05882e909ee1d8c3ba8363058e0fdc2b983d302f20f1a09cc5c50b82059c60984110fb1045e1208d330b9e108c3a280ad05d227bc16e8689025600c4253807309ee1d442e085c502ce2ccc6118161144103761208d330b9e108c17482dd01ba121409c40dd85d6045c1208d330b9e108c17482dd01ba04e62e285c10c46059c609835d0822218206ec74513de02c409c8d330b9e0b7428884f70b8a035c19b8351069e037416a893f11310bae3a8811788461d1405680b113de045c35f871f0966373c177803906a210e2174c7450a2202fc47442e18a22184216ecd330f4d0a8612482a11b110b6e47285e103b50b5e1148a508593152c3a1831a858f1504491416782ce1382162cdf902f60e9a161c5f1124a27a215fc73d0c810af61f38afa852b28440a48ac885271064625426f82de0a4a134c4331445014e18a8d7c80672c6c1348ae30abe00cc6ae8aef03c22bec5368a8102b62c946c38b070aa615545998053167109a60ef8aef0c3209bc5228b250b2a0ea4070c403161d00ce58d855f1aba2bbc0f0829515f6095c53680331b2225c454080ab07f2056c0708b2504d21f2425687d2852b157c09f81e115f629b4540815b02862c945568593161e15d46c38b07052a016c2e84295806628cc5368a810abe23bc1ef835b0dae1b7466d872506f21184436858f1ae615242a38019052a2ce4139883305c2259410082a310f10a5621f85df0bf219bc31f85a7166608340bc426f82ca054457d86df155906ce31c8c7d127a1a1200bc017036509a600b87d484a303d40ffc60508b107f6172807e83f3214c0d3878a839b0ddc2098be8835b143415e40f78c2e122c6ca86fd03fd030e652837f156613440bf40b589ee15c2032c7e3002e1f940328d4d035a03dc05a80c2823f108c25983bb10e102d66998d4d19de245436686790d9e1c8428884f50f1221c42068421074a211405a885481ef01946a686231a660d5408f80f709f221c41bf81fc823f01946a6862306aa12bc27a887106fe20840e6883081ef047c41b4065835a1ecc3c6832b0c8624543f386c90d9e1b3435c86c10e4219e414a87b900ca1f7c24585f70eb1) (ReplayFast.packedGroup 6 0x47a000c511031608f412080010416083410082090ad600ec4b88539028e22542f68535056604e46c380c9015a02c432289e90336173c2158371182a0e742d986630c46162c62c41478e4600c41b841438cc60bba09acdc11a5a01aa098c00706fe01ac05d873b026a067a073c4f7013e0fdc177819901cd04be210809f0a2202d409c80c9090a050c0cd8d87002608f412086630db2112c25c8131025e047a0a1c09f0482068433185b901d104e605d8691033d047e0098241021a0b8c03f89fd0cc6339436c411780261d42086c421048221dc686410588c6119456840e985e203a2081c54112e2113438c80f5919227f2079c2e50ea203cc16584ad094e03f41b987150e3103ce1728751166a0dac1b782cb0e32128438a40d1960e06e4571405d8ea201740fc87bf0f7a09ec27785a9057d03360d3878c811f0c8452a8de3166a3274456406f834e1ef202ec75103f2069c16783150f061c3c3bd404782ae05844e2403d8f5e0a3401e814302b62aa201ec9df028e272a009c0f3011e0c840688263007a01bc21182c70026011c11e84f910ee36dc2e7805d019a080c10986e1118d017643b842301920174378837319b21d1a079c03d04c601bc211853701cf0904331408f81a2098c037803d0026011c120876f011e0b7c0c88186811f090411e8047002600f403782630ede108c0738d0d064a21dc079817f09a2373c06680390d06023a079c877064a108c0918649011e373c00481ef182a0dcc2db821681cf09040378263099205e2068c26300de090408f40a38b2a2f62037c263048208f406880a300de16542e781e90cc630c2037c0a3047a011c009803d01a201bc3e883250b9e07a42ca8c1d010e2f641b58b730187159c06540a3847a1e9c3e880a30832030c11e85950b9e302c05f80a914d1030e2e2868e817b171440e40a3847a011c009803d01a201bc3ec40878732286a037c421013e1abc5b680c90de235fa021c325013e066408180c8807b028c07a806f064a098c27c84b30b2a12a40098047007a1b6432c80cb111e14bc10980c2807b03d401e823d0482098c25980d1067e01bc31c8595008e010c2dc85b1040a08340738653010e09944eb89fc8087028c07a806f064a098c27c84b3002631dc29780f3017a0ffc0218ad501362432079c0a301ea01bc192826309f212cc2ca8013008e08f4139826501e60c242cd8217197e027c06682c481e7098c03784f9064a31dc29780a301ea00f411e82410966034419f86390026011c6a180c901e60664081c6f1008503ce2ca888f021900f613184b30fa2004c13184b300de0c9407a82d9049203cc2ca8047047a02f4297803c817b098c25985950952011c11e806b197e27f410580bc81eb090413184a900ca09043e340f387fe253c021406f8482198c03740ed93c22c5c1cb8b02818701ac05ec28f019101be03780a384c612cc3e8406f847a011c0098263096601bc04ac421013e121406486f105d101be13184b300260904023806f0b2a12a444782f880df12cc0148595095202f41ba84210a561494703837f0a92151c006800f07b210d44d084e480d736fc035839707122822035ca0307222f1a033c9850b0100f60f1839f07fe32fc1ba4013802612bc13140138482098c00988771b75008e2e288188027004c07a8263004605ac07980ed00d200f412080650fee004c13184f5004605ac076806b00de011c12085c5047a173c0c48595042a16543af84231aba163c064857b00cd01be120801301ea00f4032823d103101ae120801301ea00f403280f304c613d411e80a3017e14c426988ab1032090411e826300ca011c29885c50b9e140442687a508221bdc0268a110d7a077c10f40698c8a2d6a01ec013004605ac07a826309ea08f412087231a62143c2148d650902108c2c282df0052186c14f82a501b2173c331809509c621e2011c01301ea098c27a80f3008e08f41208185004601943918429024a049c21181d50b2a22ac4fe402384c6008c17081168047004c07a8263048208f40238185020a008c429887709ea00f403484230c2201ac3af82231aba236c208884c80d727dc1e6872f08a606a2034c849102a06b43f8403d864a18e427a80ed01e603d41c3859503620aa4652806310fa049c3698cff031e17ec034402384c618fc6868421084602fc2ca885f004618fc686840d007a203c40b84f30bea0a4a01ec03d10461fcc16680a914b100f62e28d2b06321c0a009c0c3002600f4023823d048201ac10780970406061c0bf86bf0c92098c30884d309ae136422c833f061e099416f406b802600f4023823d0482098c17084230c22061c0bf87230192136408181af03de1b9c15188791a19017603580c8807b011c11e8009000e026c13184f50846023a009c047047a09040618013000e026c131818702fe01bc02e8639064a16542e78139007a0da40e6819d03aa0b7c2b28623127a0dfc126858b100d0676153812705560dfc2c5819c839b0c942d888a8833b08842a641398fae25c410082df08ae0a7415188f2811f17b4089406f884201ba02ec047030e030c009808f0fae0172047c2410186004c0038263008e061c0bf885f0b2a1f4404d808f06fe249416c82a70556019452b81391412287423187c082730e4c5cd81df16c9023e2ca850f0852049c16f80290642))) (q (ReplayFast.packedGroup 6 0x2ec58d8047948a2cac12f80e0804b08f42e78117004a031c05a80318a5e2cf2012c23d0b9e2ab412080dd167a08f42e78b1b0002004c120852d05c6198c1728199004a00c42ca8b2a808731cc439402584ae2c1c0fd802504e6181400f8ae301a212e459986ab070e326c4874025864a23c447780cb042608141068a331a0e0714571801915de00940ef8b0f13c60eac55940018482011c02180dd00d200e402380430002045c009823d0482135c26c850f0b9e01e404182bb046a1c0405880ad016a07a43e1815d0a76311436482e7004502d659289e302a22ab2056c09b015902c600981370b9a0a8c07140ad815a274c0a68a16815b05240b08ab503be2adc565855d1ab9020e03c823d0b9e143c0348043008e000408b8241015a020c04f81e90f8604244e58aa902ca2a92056c039002604dc36185cd1a1e114c06483210492082c140409f964a2bec0b289e28107020c04dc1e9034e008a041c09b010501e6021810d00f1026e0b1814b1599020e5dc814d157501e603483a10e2e03040238043058e02ec475850f00021d5411e85cf0992045c00982411a1a0c9406581b10ac601cc176842b05ca0b2c2cb80cd00462ef2034c0430002045c009823d048201e4034810d05ca1c5c04a8082812f132c5a2408f9afe219a041c5cf15f20b3c0118b2a80d301a419080790182011c02182c7017623ac120810d011e0a141418c9d049601ca034c079008e010c0098241021a0b8c0418069011f23443028d0c8107023c60a4079848200040238043022e04ec11e80130106023c08682e3182a01e403480c90de23362047c4f5005a134c0ff8d0c81070b9409d4043822e004c1208083008612b41db808f01fa0b9404b408f80860edc25680470002004c11e809b011e33b44b083a10022027c089408f811e010c1db8083015a045a04dc08f00860edc2568083008e000408b809b015b0b5438c409b8642004c11e8ced12c2004406a80b70502082c064408f8642010c1da83b7095a121c0238001002608f412082bb011e09c401c8ced04ea258400880b70192027c10983730196150402e81d90d4d023e047822f008612b411e8001008e0edc009824105c601e406486f119b2159c1da8117015a0a643048d25013502b602184ad047a000402383b700260904171807901921bc40478cd90ace14e411783b5022e0c1434c8e0101371a9c04ac0cd0f8d023e02184ad0026090417180790642011c034820d182a23640658663039101e604f809b0416336403440438106011c08b80130482010c0608ce5011e13d4226807905c60b94034820d193a0fec63e814280f3165422682d500f22be2047c043005e3394060804704820db436c866305d101e654581411571010e0238001047a090403c808f012a010c33140798106045c009824109ea1134225844100f2327405682e300d20b92056cba1012f0b2c38c40798896113402384f50106045c00982410db2198c29a807905c60512041c0470002045c009823d04821a4405880970106165429680b50e4604dc38a80ad089632741b7806905ca0b2c08140b5811e027c06486f1026635fc34c4097802602c43488047000208f412084ad094e0ed409b8715012e02b604f88a70191025e60a8cd906e601a42a082e501e9020e34880470002004c11e824101060254047c36d184a1d82041c0b10d2213d4391844b0a6a04dc03cc083041a01e2041c0790416236464e40798b2a01a417281e280d30c843b940478002004c11e8241018a10842118c9d008e14bc03480790942165438a808f06de150446481fc80f301a402384210a5e108c64e80c7047a0dac65a8541119201e2034c0470a4a108c2108a550a5614bc64e80c5018e000408b8013047a0904034836b06da32d42a0800703b201e2034cb35193a110403482110ac603cc142828704920b8a034c029028a036442e82e4808f10842118c9d018a031c08b8013008e00f401c8cb719f6111c1b784f50a86157403485290052036410b82f70642139407c801107b101a60ca87d0808f10842118c9d018a031c0008117002608f4120804706de15042ae88c900f20dbc2b3836d09ea23fc64e8529005201a409d84f505ca31f43314069888e343c06c885c808f00e438a813b008e223c1724047989e34c41728663060a24f2000c0130316144400080c5017e1084211873b033e068c64e82fd01d20cec13c88ff09ea002444f84a1085234c410e845e8077011c52b4001807601a40c580130482020c171833b05ca0c8412488d707b214440d08625000204b401c8287005e374c06e80b505fe043c34283b50a5a01e2041c03b0002144411e824100d2025c060809b017202b4041819f016a367461283b513f9025e034803b0002144408b80130482025c05d80ad016a039429684f9025e03a40d080b110f6047a097c35907e206f401c811f8596130c54781531401039605a8511031614d43318639039a0f6427280e5040a158c5b9801f06e6129c0de800b007210d416585eb0e32066c43c40e5864a18e4288818b01d2032c0d0846f0d0902d6288818b09ea112c22085350cc60c9407240ad8a22037204bc511019202d40cf40698a2209040048011012e02b403480c9016b1a4406e40b1889a1b0a01dc001025e000428880b5013e04e406480ad1b0e08f41b1812d0566) (q (ReplayFast.packedGroup 6 0x7401140438a8a36ba01fc4f904c500ce38a807c805b0dac5b9803e80571ef43df866d0f75009e2c786e10b29008e0118a12804b01346448a0e8047004c00e838f141100761cd81588027283c602839317cd000613180010b2a009c0098241047a045c00e8025004607a448180328003009c0098241047a045c000801d004a008c0f48903005600b46d48033877e1f0c29d8c450d922372016c0bd162e2c0c07683df018228ba015c0270002039a013c241047a045c00e8025084616546d4849f164214bc5984013848208f40098117003a009401380bf08461cec2ca80230676010a013c511048208f40098117003a00940118027033e068405c80bb067600ac17182b305a6083456d4027848208f40098117003a0094013806300660b9417183210252362c0158205005900ce11e801d0482144406e8027022e009422d80330045009e120851101ba08f400e80230026045c0008025004e36a42ca81350262374c021c2e300670b4c57c4027848208f400e818b0026045c000802500660f1c06080bb0056068c39d8205041a0c0419d80270fd900ce120851101ba08f400e818b0026045c01283c10066068c39d80c905fa0c0419d820b004e0b8c1f740338482144406e83c1047a004c08b801d004a02e4691802b040a083410883ef05ca0b8c016c8950766187a015c01d000208f45a780ab0179009604d85c505b900760008117047a173c01284d50a1e1444015802d009e010c023801d1636108c29280b5010e215200ec001004a1354027802b005a08f42e781170a1e144402189e3003a10341cb80331655011e08b80250a1e144400084d5009e010c015823d0b9e011c58d83dd07be2ccc1098a32808f045c012850f0a22000426a804f008600b401584d909ae08f42e78013018a149451980b5013e0f8c09b829d16660a8c6694043848200c40218046809f10841234047848208f402380cd0f01011e0d387c10f420424695402d804a144426a823d0b9e000408b8241018e02ec123806900862984016878d034e064c69587a080871044018c06f0f0500b63d180a90f0500ae01285110a1e135411e85cf0002045c0098b070056281c06380c101762f3c47581cb00e600b45ea8157029a00c2016c52717c900ae0a9814902c201b45498ac117aa1f4468184ad12c1009611e85cf0002045c0098025005a00ac5d78043179e031c2118a070fa2020c0b08bd515ba1ba4095402b82aa052c0af8a93158200ac5034043805a009411e85cf0002045c0218a0702a605240b08a9315822f547078b99008e1f4430880ff03be2d7a023c387072237045e54043881a00b411e85cf0002013c05140319526034c560402d804a08f42e78117002600c4063802d008e010c3e8838900b22ef412f8bb080b305540a5805903ca2a7c12f8a9680b32b3c12f8ac4808700c408b802d047a173c012801300ee184405d805d00b233340cf804280bb055c0aa8bb907822ef202cca8d02c62a741e08a9e808f2ed40aa814b15362b24015c0d30056079430880fa805b00c40638025047a173c08b801300b200b4603804700b900b62438157029a00b454d8093159101762ca8c0a80b300c4012823d0b9e045c02e87d1072a0e2403c825f1566016460e811508ea2a7c0a08ace80f316545fb405d8062031c027c02504820374023c0770c220aec05d80c1018e004c11e8241090e0b8c02382ef0a6a072447584f9025a0172023c24100260b9419082e301760ecc0218b5b0252226c44a40438482025408b4031804a08f42e78001022e004c1208031081a011c03c87d101ba129c02182e505c6052402783c7186214b433183b303322b3c1248321054621a4187820503e206ca027c013048208f42e780250062011c08b80790fa2103406e80430292054c2538611009e2a8c56b8a6d1c1e2e2c0ef8baa809f004c12082e305ca0924012823d0b9e000408b852d0cc60ecc0cc875f1ae635742c78549009e22c467580d910f21a740c688cf0e2a03ea027c33b0129010e0fd82e505c6095c124804305460a944e98a270282271c50d83a9141a013c3728a6d0d5206e44f6404384ae222c44481fb04c2350c4f689b9008606e203cc387072e165450d4047822e0f9c0238387072a0e5c1c48a171b822832023c11707ce10340008013047a1f443088047197e018465983c6808f0f9c023815302be2a345c880d301f603f40dd81df16a9011e1f389f513fe05544e380d301f603f40dd81dd13d900c6012823d0b9e000408b8079008e00c41f38387010d01e611e81170002173c0128079015a284414a8b9f02a6058454d8c0701620e1c1c68dc117d102c63e884ad01fe077c02640ad804a08f42e78001022e108c04187d1010f1654043812b0dd23072041c7d100da274c0a68a1715ba286a03cccbf00f20e1c2ca812a80f301e47078031052901e601880479422057c5da403188461f42012c23d0b9e23bc012803115f6011c58d80c700f1011e57d88ef047a011c03cc9e303c22bbc6ce8061055a0abc659826b1a2900c6012823d0b9e045c009824100622c6c03c80478176011a03cc23d0b9e0904009802511de278c17282e30c4a0a8c577826103be2b8a018c5cf018e108c4f18031164a056c54082e505c6165413a80da804b08f42e78117155a01e40128afa80f3053c4f18069818e) (ReplayFast.packedGroup 6 0x98c03d84af04b6031c311807b0b2a01c41bf80fa806f013c13187510046000402b84b3095e016c2ca80d300d614bc2958049000e24940be80f1006e018405881db13f9018603280050002170417585c300fa30aa024c05704c61d4425985950046013c257805b01a601ac295852f00c2035402481db0b0e019a024c0010ea2013c1318057096612bc06985950046016c035852f009103562ca802300b601ac05f8005016a000405881db01aa22844fe40d598ee195417882f50646048411c40b18a92150408880b080c3098c2598595004612bc02d806b0a5e0354030817d0b2a078c00280b5044a08ac2ca800119f2268413b40d584c612cc2ca8023095e016c035852f073d034e131875100ae12cc2ca804f00021acc1bf837d000e15040e189fc80b70db465b81d080af1d440278263030a008c04f80d3027a018402d89250002060c06484230b2a27f40f38da504fa099c01f81671211013e131875100460014000850f095202d402781e700b2108c06380c50b2a061408d8057001203d426d804513f9015e09284a9013e143c02b8cb7019e12a42ca81e70352374416d89fc819f238c23b847b0135013e0028751016a098c2548237009e02ec06080c70e3e0b1c14d404f846e001405a82630952143c0008185013e049407880eb0b8e07cc02c8423018a165414d84db009e0f5c02280cf047209b462a803f04fa27f2067c2331176225c2e44059800a016413140a5994a01aa04ac8d305a21faa049c0050169021e13a80bc80ff00143e3407d800a0004052885280bf1ff40d387be808f12c4067404185b209242b682f104b1008e0028023016900ee3df80690f7900ce2978a1e8017002c4f04015984202b45ee400b960603845864005800a03fc02f84c70b5617142eb871b0d7206943c640058fce098c11f863909f20c7c00287290cbe173c2b0801500fa00cc020807f010e002c25682070206011c1a6803a80ff0104019807d04c608fc2e7865f09f2017c2ca806d143627444f081e9012a064c6c980bf13750106019807d04c6197c00a8729000a158411f85cf063e13e431c805f0002031c06085911b2614dc1778ce518f2172c08885bf1af2167c03f80d50082224a019c07d027e098c32f800509f2017c0008093018e03046c9853705de04dc0198ce5020e12b463c8892812701f409f82630cbe005439480050ac208fc2e7831f0c72017c00081030126108c4208087001612b409b820706660b2431341038b8a131a049c0050b2a286c0498401183a143c0718ca517ed024e6e08bf708a203846058bd90842295203ec093098e171403e409384c608fc32f8729000a000406380c10b2214dc1778ce518f2172c08887511af2014403f407d84c6197c11f85cf000a13e403e8d930a6e024c25987508127165450d8c0b01ce11445ec8bf71a8e0dfa03ec263047e173c32f8423128d011e1f382bd13c6053c55640418206011a005c31f04c6197c005835306660bec394800500be08fc0008423010e032415984b3095a1bc40498da504fe24844fe400b84c6197c00a8729000a158418f84f90c720d340058423010e0324256808900770354020860e8017098c002800110660d3432f80150e52158418f84f90c7208fc2ca8109084204442df854b0b3e167406a830f112634c4086807d11fe06c4005800704aa07646d886a700761d42086c525088504262ca834d04c61ca400285610cbe0c7c27c86391b2614dc0648089051e035402089a500d5041667180c882072b4c0a08095165503561a68cd480df16540e5806f17cd0346191863909ee108412482d901a208a406a891916d60fdc1fc864b05dd03e6260802301fe16b43c6832b01f2234a07fc0010f3d03e636787210822177203bc0770bb9036e254806480a305ec13180db06a221ba017c02f06da13d402840db82f605bc06c807b00ea03e406d80fd80ca00042ca873715661f04054804306de0ac45bd8b65015a2d7207cc0c700f6036c0bd826315660b6403a80d902ea025c07c825b0b2a188c07dc1b50c6d036e0bd816f00f6098c063850f012e060406d404f899a013a07cc4f5187503d62e3829a81b3098c0bd807100ea01ec0b7817501e9023e04780d881eb363426984211a1a03cc3ba8a2316ea0b7a079c4210a6e363426984f701b2219c32584591afd03b61cc87d081d312643e840e7872e1f42072c4930fa1038e1c987d081c30e343e840ad87161f42054c0ad0151036e254826881b310845b640d585b20b5a01fc03f117902ae1da80aa81a30b64150406586820192065c4fd04a1030e01f8c5880bf017c13140bd807e31f205bc0070d19024e378809301f502d60008242816331dc0eb8654815b0414565846b184102ae3a884af196902a65618bed08ce2fe202ac57709c900ce02a8032814730745f6840914c9027e0c3813b0ea1026e3e8847d18de0aa203ec7d10b1a0df4154400f8016003c03e4047895a339422787d11566011a013c027010502560f481090f85024e008800f016d021e1dc82628107065c1e687d080f31f442ca819680ef10643e8407391fe030c1b7406f86ee1f42036c06d0fa1004e1e580130fa101ae1e3806b0fa101a61ab87d080bb127c3e840598a1e12a406e4047808e2a62027c4d50a65011e54a83891521008e6998262803b04040bf40138026)))) (q (q (ReplayFast.packedGroup 6 0x31c05f80b5001a01940038017003a34dc00d401d809623fc03c4017800206fc00280b504c601f400e81d30e6a1acc025836f0ace010c0d482a7014602a400b8b81100606dc413401d8672006c025836f006e01ca00dcd490e4e329452640078672001c1bf804b038e22e401c809f054e007c03c801b0039007e2b18deb03e9007640180e514ad006e0168a57036e2d9407189ea802f03943148803052e2e0a006c12702fe00340038039009634dc1c086b10c3a2932006c12702fe334419c8017009634dc006810109a2093c15c8380801b012c69b8127030a00a428784f51a6210a43698d350c3a0a7c33183810c9a00342cd8054802f049c19c836f196e150c6988d7b19ee34dc331823905ea01ca008c01504c6000400b80c1010600d405080110036049c391801c8037005c00080150182020c01a80a1010a004c67180b901260ce464386710471005e00280b504c60b1c002801701920a6c03d80750e3e016408c80fc802f00541318005000202ec04180130036005c0bf88b9196e0dcc1df80d4802f00140938016803702cc05780bb04c60004391810b19020f8402385c6802b001413180150b2a0efc002801780ca1f1a00acccf04c5000e3a88019002a006c0028263016a086425985950a5614bc05f80c7095212bc004828b0002019400f89d900ce002c00b8003005e05cc01d88fa802f00fc52d40038326000c3528016807f26ec0708a5c805f2afc56180e113a100b62d688228037098c25985950a5614bc257808b005d00561318751095e12cc00c8009002a00b400d80ab06d62dcc2b38c99005d006e3a88019002a098c254801b0966029413184b30b2900b613184a902e6006c25980010b2a00b403586b3191e15040e089fc805b006c13184af09660dac6128b730ace032400f82630a5a12a4002865d00860bcc17880b5045a0ad200fc2630966165401740158ea2002400c801b04c612bc2598015003e14b42ca806b06d630945b98567019200b4017c263095e12a4030402d84c612a4002865d008602d41168928803f1d440048019002a006c13184b3003e1654035401f84c612a425784b3004600141b6836b184a2dcc032856701921bc411680431252195c175807d1879005613184b30952005400dc263095202ec00087370786001403282b08033002413187510002092416c801b018e01ec038801f095e12a40b8817704b615b40208323003217042ca804f18122f5c3108bf4803f01c406380c10176098c0008097058e007c38f80eb0475007e16c8249011a0a6c17e82f5127205a447e401b8ea2002416c801b030a027c62b81270246007c01686710e6a03ac07880010026172c2be81f70186013c02488291b9d00b6131842318d632942ca804a803f0b640c28123013e03ac0788119024e001405a83390b8e07cc65587690471006e3a8800905b2098c25984af095231ac124800504c6165405a8029003201ac297852b0036016c1918c8d12ba2204070894a8037001405a833904920004655801b0b82013c484401b807e02c46b1401986721acc19a8d04802b000402840098ea200bc00480150036098c27c817b095212bc0b984b30046001416f85950646188c01680f70032007c5ee8ad1143a064c0738a6b017e303a00fc7fd0fe601a45ee401b84c612a4243802300021fbc3cf81b5012900563a8802f0012013c13184a9095e001400a87c70576006c3f087dd0de61eda00dc32b0036247c3e9401b865613c4029401584c612a425780230ffa00543c3878b05821dfa00ac023000a1e02004c009002a098c2118005077d005600482630ea2011427c8d611b6e0314063850f005e001400080b505be165411b8565064600b400d8015017a180c13a8273013605fc5a988f509b603d200ac111003e10bc067801501da015c5ed862917a1015e05680e11425006e02287510012098c017800505be159427c8323005a36dc06382bb00021be402b817f156209d405e85a50222006c2ca80c7000a295c04380fb13a2287450189f3052220e2043c023000225143f783430d9e1c8445740578df21d4416f85650b2a04941c08111017a09cc52b80e90fbd011613180090a1e001406e800504c600042e080c700121d442ca8045009e015c5b581ec808b0114265816c808b143c37c80450791002601787510002034c00480c7010e170407f83e102ce165403c40ff800200242e080c70b2a059c02b40878ea200bc06982630012031c01180050002021c07f85950c4606d400a40ff85be0c8c122807281db2f1c5f680ed1411005600a8bf8810f32941be817f0222021c16f40fb81da2e5c0ef8b5c80f3286460d80e317e901461bf828f02090026002802300a2002407d836d00f1034e01782630ea20004211807b01fe150408180d30789040e07f854104c6108c03d80010aba034c00940ff800a008c131842300f600240f5837301f7098c04b800505be032c68640098012001c492817f01d60b7a06ac54101a70e142b9810480cf02c41be405b800217040b38a2517fe03845f1405794322f5c0768c1a809332dc024404f8002059a024c049141628540568a04809301245e980e31791012607680e117dd00de17a8739047100be3a8804f006e01ec2ca8005016a01c406380c10176098c3118049012e0b1c14d837f01f6096c640802e8093) (q (ReplayFast.packedGroup 4 0xc27b84211b6e00140378ab3051e1acc70380c90a822244004400d84c6001c3a884b30396001c13187510966165400184211821002643180d90049001e3a88003000e024c13184211b1a004c2388009013a02e429b8097001a004427b8db7000a000468680d1039e02f431183710ce606d41ae801711da005460b8a6308122faa00ac5d5002a29ba00bcd1708f229ac6178405181d00562018c008027002413184210a6e025c006801107e6020c2ac80268013098c2108537012e00340088005001100461318421058e13dc060807b00ea086a006c0050196198a004c0b504c6108435780c90112363426c84d709ee36dc0118005013202cc11880eb02fe0b0c1918d0c800f000c00280b5000e098c21082c71a1a002400683610b6a31c2004c07b04c613dc2108db7016e363426c84d70a6e0a2435786510011003613184f7084214dc0038097058e001468681ab016a01ec6db80b7017200340c2817f05be134400880130ce2321c1c288cb149900466b98d5d19c22932006c0ef05be04740c34009844e08c42e3830f1076035c0bf40078b2a098c2108537000a001c05d80c100ea01c405a808f068e32040798662800f098c27b84211b6e00140098d37194a0a3c0c280b500360b7a001c0050002098c3a880090032000c00a80110846) (ReplayFast.packedGroup 3 0x6c13184a70b2a000c03684a10032003c06081cb141d003e0118003000a017c1ed813f0002072c0098a3b0176003c15b891114be013454c808100421e0406f8091014e2dc200cc263094e165400c401b84c6129c2ca800300da005400c80030046033200cc1cb162d005e0018023000a03e4018401584c6031c019401380da283a008c2d30005003630880768013000c011800100fe0b4c4a283070f19001e4b080630079000e131800308421d4400680070012036c25981cb09ee36dc0028001016a16540688623036a303a006c0050cc60032004c2630ea2000c27b84211b6e00144288263000e1d4425985950396))) (q (ReplayFast.packedGroup 2 0x4e00085ad0f3d002e131800f0a1e000c0118005000e00c402f80dd084601a439586ed0e3a01da003c263001e143c001813f000a000406e8423018e004c5b98df10222002c003838080270174591400f800a02d413184a70b2a000c0368015003612840078595000601b400a8005002e278412d802a801f) (q (ReplayFast.packedGroup 1 0x143c6c687d9000e00143e3800300460334000879f0b5a098c008850f05ce1b3c390800c800f000c011800500161f6400984ef00be001a005c00b0fb2) (ReplayFast.packedGroup 0 0x243f1800f04c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21794 : (runProg 6 (evenMask 217) (s21794,get4 s21794 0) p21794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h52 h60 h63 h64 h72 h78 h80 h84 h88 h103 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4185 u14 14) u63 63) u78 78) u127 127)
  have u81 := (R (R (R (R Z4186 u14 14) u63 63) u78 78) u127 127)
  have u33 := (R (R (R (R Z4187 u14 14) u63 63) u78 78) u127 127)
  have u97 := (R (R (R (R Z4188 u14 14) u63 63) u78 78) u127 127)
  have u20 := (R (R (R (R (R Z5087 u14 14) u63 63) u78 78) u84 84) u127 127)
  have u39 := (R (R (R (R (R Z5171 u14 14) u63 63) u78 78) u103 103) u127 127)
  have u56 := (R (R (R (R (R Z5189 u14 14) u63 63) u78 78) u120 120) u127 127)
  have good : Claims4 f s21794 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5455,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1122 88),(R Z6838 u64 64),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u39 Z1983 39),Z7792,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2989⟩,⟨⟨(R u1 Z195 1),(R Z6006 u52 52),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1355,(R Z7198 u80 80),Z1355,Z1355⟩,Z2238,Z3352⟩,⟨⟨(R Z510 u78 78),Z6372,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1492 93),(R Z7445 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2382,Z3735⟩,⟨⟨(R Z614 u80 80),(R Z6630 u52 52),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7554 u52 52),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2613 113),(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5597 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1172 u24 24),Z6874,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u72 Z2071 72),(R Z7821 u52 52),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z298 u78 78),Z6082,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1391,Z7285,Z1391,Z1391⟩,Z2269,Z3464⟩,⟨⟨Z545,Z6436,Z545,Z545⟩,⟨(R u93 Z1531 93),(R (R Z7468 u52 52) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2460 u64 64),Z3829⟩,⟨⟨(R Z773 u80 80),(R (R Z6670 u52 52) u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1848,(R Z7612 u52 52),Z1848,Z1848⟩,(R u113 Z2726 113),(R (R Z5104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5666,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z7073 u80 80),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2164,(R Z7851 u64 64),Z2164,Z2164⟩,(R Z3179 u64 64)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z6194,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u60 Z1420 60),Z7358,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2298 45),Z3572⟩,⟨⟨Z566,Z6524,Z566,Z566⟩,⟨Z1606,(R (R Z7487 u64 64) u80 80),Z1606,Z1606⟩,(R u113 Z2506 113),Z3879⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6753,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1864,(R Z7721 u52 52),Z1864,Z1864⟩,(R Z2784 u120 120),(R (R Z5142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5806 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1335,Z7148,Z1335,Z1335⟩,Z2189,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z475,(R Z6290 u64 64),Z475,Z475⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z7405 u52 52) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u109 Z2325 109),Z3641⟩,⟨⟨Z583,Z6582,Z583,Z583⟩,⟨Z1750,Z7531,Z1750,Z1750⟩,(R u113 Z2553 113),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u20 Z997 20),(R (R Z6787 u52 52) u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1940,Z7761,Z1940,Z1940⟩,(R u49 Z2901 49),(R (R Z5181 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5480 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1132 88),(R Z6850 u52 52),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u39 Z1996 39),(R Z7803 u52 52),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z232 65),Z6014,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,Z7241,Z1359,Z1359⟩,Z2243,Z3372⟩,⟨⟨Z519,Z6382,Z519,Z519⟩,⟨(R u93 Z1496 93),(R Z7451 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3760⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6640,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1819,(R Z7560 u64 64),Z1819,Z1819⟩,(R u113 Z2617 113),(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5606,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1178 88),(R Z6880 u64 64),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 Z2110 109),(R Z7833 u52 52),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u39 Z320 39),Z6126,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1395,(R Z7300 u80 80),Z1395,Z1395⟩,Z2275,Z3489⟩,⟨⟨Z550,Z6444,Z550,Z550⟩,⟨(R u29 Z1555 29),(R (R Z7473 u64 64) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2469,Z3856⟩,⟨⟨Z784,Z6678,Z784,Z784⟩,⟨Z1852,Z7625,Z1852,Z1852⟩,(R u56 Z2748 56),(R (R Z5116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5708,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R (R Z7081 u64 64) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2174,Z3183⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z6210 u52 52),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u60 Z1426 60),Z7373,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2313 109),Z3614⟩,⟨⟨Z570,Z6544,Z570,Z570⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z7495 u52 52),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u113 Z2512 113),(R (R Z4910 u14 14) u78 78)⟩,⟨⟨Z936,(R Z6763 u64 64),Z936,Z936⟩,⟨Z1868,Z7736,Z1868,Z1868⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z5148 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z5958,Z141,Z141⟩,⟨Z1342,(R Z7159 u52 52),Z1342,Z1342⟩,Z2203,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z485 u14 14),(R (R Z6326 u52 52) u80 80),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u29 Z1470 29),(R Z7412 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2330 45),Z3649⟩,⟨⟨Z593,Z6592,Z593,Z593⟩,⟨Z1758,Z7536,Z1758,Z1758⟩,(R u113 Z2557 113),Z4985⟩,⟨⟨(R u29 Z1056 29),Z6798,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1951,Z7772,Z1951,Z1951⟩,(R u113 Z2933 113),(R (R Z5234 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5520 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1136 88),Z6859,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z7807 u52 52) u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z6022,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1380,(R Z7251 u52 52),Z1380,Z1380⟩,Z2249,Z3382⟩,⟨⟨Z534,Z6406,Z534,Z534⟩,⟨(R u29 Z1501 29),(R Z7459 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2412 109),Z3764⟩,⟨⟨Z724,(R Z6654 u52 52),Z724,Z724⟩,⟨Z1825,Z7584,Z1825,Z1825⟩,(R (R Z2677 u84 84) u120 120),(R (R Z5089 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5616 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1182 88),(R Z6941 u80 80),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z2122 109),(R (R Z7839 u52 52) u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u72 Z331 72),Z6140,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1406,Z7311,Z1406,Z1406⟩,Z2283,Z3505⟩,⟨⟨Z557,Z6504,Z557,Z557⟩,⟨(R u29 Z1567 29),(R (R (R Z7478 u52 52) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2483 u80 80),Z3863⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z6692,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1856,Z7701,Z1856,Z1856⟩,Z2769,(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5742 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),(R Z7089 u52 52),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2179,Z3199⟩,⟨⟨(R u1 Z421 1),Z6220,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z7386 u52 52),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u109 Z2317 109),Z3618⟩,⟨⟨Z574,Z6552,Z574,Z574⟩,⟨(R u88 Z1650 88),Z7514,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2527 49),(R (R (R (R Z4920 u14 14) u63 63) u78 78) u127 127)⟩,⟨⟨(R Z962 u17 17),(R Z6773 u52 52),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7748 u52 52),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R (R Z5156 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5980,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1347,(R Z7169 u64 64),Z1347,Z1347⟩,Z2222,Z3319⟩,⟨⟨Z499,(R Z6336 u80 80),Z499,Z499⟩,⟨(R u93 Z1484 93),(R Z7421 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2335 45),Z3682⟩,⟨⟨Z600,(R Z6606 u52 52),Z600,Z600⟩,⟨(R Z1762 u97 97),Z7541,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2588 49),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u93 Z1077 93),Z6810,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,Z7780,Z1967,Z1967⟩,(R u60 Z2947 60),Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5541 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,(R Z6869 u52 52),Z1148,Z1148⟩,⟨(R u56 Z2042 56),(R Z7814 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z3025 u63 63)⟩,⟨⟨(R u72 Z277 72),(R Z6042 u80 80),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1385,(R Z7266 u52 52),Z1385,Z1385⟩,(R u60 Z2256 60),Z3427⟩,⟨⟨Z541,(R Z6426 u52 52),Z541,Z541⟩,⟨(R u29 Z1507 29),(R Z7463 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2453,Z3823⟩,⟨⟨Z750,(R Z6662 u52 52),Z750,Z750⟩,⟨Z1833,Z7593,Z1833,Z1833⟩,(R u49 Z2682 49),(R (R Z5095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5653,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,Z6951,Z1200,Z1200⟩,⟨Z2150,Z7844,Z2150,Z2150⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z6154,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1412,(R Z7347 u52 52),Z1412,Z1412⟩,(R Z2292 u124 124),Z3536⟩,⟨⟨Z562,Z6514,Z562,Z562⟩,⟨(R u93 Z1590 93),(R Z7483 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2487 u80 80),Z3874⟩,⟨⟨(R Z908 u17 17),Z6727,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1860,Z7714,Z1860,Z1860⟩,Z2780,(R (R (R (R Z5137 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5773 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1321,(R Z7122 u52 52),Z1321,Z1321⟩,Z2185,Z3207⟩,⟨⟨(R u65 Z447 65),(R Z6270 u52 52),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1442,(R Z7398 u80 80),Z1442,Z1442⟩,(R u109 Z2321 109),Z3633⟩,⟨⟨Z579,Z6572,Z579,Z579⟩,⟨(R Z1734 u33 33),Z7522,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2549 113),Z4932⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z6780 u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7755 u52 52),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R (R Z5164 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z182,Z5996,Z182,Z182⟩,⟨Z1351,(R Z7187 u64 64),Z1351,Z1351⟩,Z2233,Z3333⟩,⟨⟨(R Z506 u78 78),(R (R Z6346 u64 64) u80 80),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1488 93),(R (R Z7438 u52 52) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2358 109),Z3716⟩,⟨⟨Z607,Z6616,Z607,Z607⟩,⟨(R Z1789 u33 33),(R Z7545 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2603 113),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R Z1091 u81 81),Z6831,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1973,(R Z7785 u52 52),Z1973,Z1973⟩,Z2971,(R (R Z5284 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5458,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1124 88),(R Z6842 u52 52),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u39 Z1984 39),(R Z7793 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2990⟩,⟨⟨(R u65 Z221 65),(R Z6008 u52 52),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R Z7200 u80 80),Z1356,Z1356⟩,Z2239,Z3353⟩,⟨⟨(R Z511 u78 78),Z6374,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z7447 u52 52) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2383 45),Z3756⟩,⟨⟨Z615,(R Z6632 u52 52),Z615,Z615⟩,⟨(R Z1815 u97 97),(R Z7555 u52 52),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2614 113),(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5599,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1173 u24 24),Z6876,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u72 Z2074 72),Z7823,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z300,Z6088,Z300,Z300⟩,⟨Z1392,(R Z7289 u64 64),Z1392,Z1392⟩,Z2270,Z3467⟩,⟨⟨Z546,Z6438,Z546,Z546⟩,⟨(R u93 Z1533 93),(R Z7469 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2461 u64 64),Z3830⟩,⟨⟨(R Z774 u80 80),(R (R Z6672 u52 52) u64 64),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1849,(R Z7618 u52 52),Z1849,Z1849⟩,Z2731,(R (R Z5106 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5671 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R Z7076 u52 52) u80 80),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,Z2165,(R Z3180 u64 64)⟩,⟨⟨(R u72 Z392 72),Z6198,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z7364 u52 52),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u45 Z2299 45),Z3578⟩,⟨⟨Z567,Z6528,Z567,Z567⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7488 u64 64) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2507 113),Z3881⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6757,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1865,(R (R Z7722 u52 52) u64 64),Z1865,Z1865⟩,(R Z2786 u120 120),(R (R Z5143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5810 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1336,Z7150,Z1336,Z1336⟩,Z2197,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z481 u14 14),(R Z6294 u80 80),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z7407 u80 80),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u109 Z2326 109),Z3642⟩,⟨⟨Z584,Z6584,Z584,Z584⟩,⟨Z1751,Z7532,Z1751,Z1751⟩,(R u113 Z2554 113),Z4973⟩,⟨⟨(R u20 Z1003 20),(R Z6789 u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1943,(R Z7762 u64 64),Z1943,Z1943⟩,(R u113 Z2921 113),(R (R (R (R Z5182 u14 14) u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5498 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1133 88),Z6851,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u39 Z2001 39),(R Z7804 u52 52),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z233 65),Z6016,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,(R Z7242 u52 52),Z1360,Z1360⟩,(R u60 Z2245 60),Z3373⟩,⟨⟨Z525,Z6390,Z525,Z525⟩,⟨(R u93 Z1497 93),(R Z7453 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2395 45),Z3761⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6649 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1820,(R Z7563 u64 64),Z1820,Z1820⟩,Z2626,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5607 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1179 88),(R Z6936 u80 80),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z2115 109),(R Z7834 u52 52),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z321 u8 8),Z6132,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1396,(R (R Z7301 u52 52) u80 80),Z1396,Z1396⟩,Z2277,Z3495⟩,⟨⟨Z551,(R Z6446 u64 64),Z551,Z551⟩,⟨(R u29 Z1556 29),(R (R Z7475 u52 52) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2472,Z3858⟩,⟨⟨Z787,Z6680,Z787,Z787⟩,⟨Z1853,(R Z7629 u64 64),Z1853,Z1853⟩,(R u56 Z2749 56),(R (R Z5117 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5716 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z7086,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2176,Z3195⟩,⟨⟨Z406,(R Z6212 u52 52),Z406,Z406⟩,⟨(R u20 Z1427 20),(R Z7377 u52 52),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2314 109),Z3615⟩,⟨⟨Z571,(R Z6546 u52 52),Z571,Z571⟩,⟨(R (R Z1632 u24 24) u64 64),Z7497,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u113 Z2515 113),(R (R Z4912 u14 14) u78 78)⟩,⟨⟨(R u20 Z941 20),(R Z6764 u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1869,Z7737,Z1869,Z1869⟩,(R (R Z2835 u120 120) u127 127),(R (R Z5150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z5966,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1343,(R Z7161 u52 52),Z1343,Z1343⟩,Z2209,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z488,(R (R Z6328 u52 52) u80 80),Z488,Z488⟩,⟨(R u29 Z1473 29),(R Z7414 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2331 45),Z3651⟩,⟨⟨Z594,Z6596,Z594,Z594⟩,⟨(R Z1759 u97 97),Z7537,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2558 113),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u29 Z1057 29),(R Z6800 u52 52),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1957,Z7774,Z1957,Z1957⟩,(R u113 Z2939 113),Z5235⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5531 u63 63) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 Z1137 88),(R Z6863 u52 52),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7808,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z2999⟩,⟨⟨(R Z270 u8 8),Z6024,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1382,Z7253,Z1382,Z1382⟩,(R u60 Z2250 60),Z3413⟩,⟨⟨Z536,Z6420,Z536,Z536⟩,⟨(R u29 Z1502 29),(R (R Z7460 u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2421 109),Z3765⟩,⟨⟨Z729,(R Z6656 u52 52),Z729,Z729⟩,⟨Z1827,Z7586,Z1827,Z1827⟩,(R (R Z2678 u84 84) u124 124),(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1183 88),(R Z6942 u80 80),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z2128 109),(R Z7840 u52 52),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨(R u72 Z332 72),(R Z6146 u52 52),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1407,Z7312,Z1407,Z1407⟩,Z2286,Z3506⟩,⟨⟨Z559,Z6508,Z559,Z559⟩,⟨(R u93 Z1580 93),(R Z7479 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2484 u80 80),Z3864⟩,⟨⟨(R Z802 u8 8),Z6696,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1857,(R Z7706 u52 52),Z1857,Z1857⟩,Z2770,(R (R (R (R Z5126 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5752 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),Z7091,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2182,Z3202⟩,⟨⟨(R u65 Z434 65),Z6224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1432 60),(R (R Z7387 u52 52) u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2318 109),Z3619⟩,⟨⟨Z576,Z6556,Z576,Z576⟩,⟨(R Z1655 u80 80),(R Z7516 u52 52),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2528 49),Z4926⟩,⟨⟨Z979,Z6775,Z979,Z979⟩,⟨(R u109 Z1905 109),Z7749,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z5158 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5986,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1348,(R Z7173 u80 80),Z1348,Z1348⟩,Z2223,Z3323⟩,⟨⟨Z500,(R Z6338 u80 80),Z500,Z500⟩,⟨(R u93 Z1485 93),(R (R Z7422 u64 64) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2337 45),Z3684⟩,⟨⟨Z601,(R Z6608 u52 52),Z601,Z601⟩,⟨(R Z1763 u97 97),Z7542,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2589 49),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u93 Z1082 93),(R Z6812 u52 52),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,(R Z7781 u64 64),Z1969,Z1969⟩,(R u60 Z2958 60),Z5259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5550 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R Z6870 u52 52),Z1167,Z1167⟩,⟨(R u56 Z2044 56),(R Z7818 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3041⟩,⟨⟨(R u72 Z285 72),Z6072,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1388,Z7268,Z1388,Z1388⟩,(R u60 Z2259 60),Z3434⟩,⟨⟨Z542,(R Z6428 u52 52),Z542,Z542⟩,⟨(R u29 Z1509 29),(R Z7464 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2456 u64 64),Z3826⟩,⟨⟨Z767,(R Z6664 u52 52),Z767,Z767⟩,⟨Z1836,(R Z7599 u52 52),Z1836,Z1836⟩,(R u113 Z2708 113),(R (R Z5096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1229 88),(R Z7010 u52 52),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2151,Z7846,Z2151,Z2151⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z6156,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1413,Z7349,Z1413,Z1413⟩,(R Z2293 u124 124),Z3542⟩,⟨⟨Z563,Z6516,Z563,Z563⟩,⟨(R u93 Z1591 93),(R Z7484 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2490 49),Z3875⟩,⟨⟨Z926,(R Z6742 u52 52),Z926,Z926⟩,⟨Z1861,(R Z7718 u52 52),Z1861,Z1861⟩,(R Z2781 u120 120),(R (R Z5138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5778 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1322,(R Z7131 u52 52),Z1322,Z1322⟩,Z2186,Z3208⟩,⟨⟨Z455,(R Z6272 u52 52),Z455,Z455⟩,⟨Z1445,(R Z7400 u80 80),Z1445,Z1445⟩,(R u109 Z2322 109),Z3635⟩,⟨⟨Z580,Z6576,Z580,Z580⟩,⟨(R Z1735 u33 33),Z7523,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2550 113),Z4935⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z6782 u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1924,(R Z7756 u52 52),Z1924,Z1924⟩,(R (R u56 (R (R Z2865 u24 24) u52 52) 56) u64 64),(R (R Z5172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5998,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1352,(R Z7191 u80 80),Z1352,Z1352⟩,Z2235,Z3335⟩,⟨⟨(R Z507 u78 78),Z6350,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1489 93),(R Z7440 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2360 109),Z3719⟩,⟨⟨Z611,Z6620,Z611,Z611⟩,⟨Z1800,(R Z7546 u52 52),Z1800,Z1800⟩,(R u113 Z2604 113),(R (R Z5059 u14 14) u78 78)⟩,⟨⟨Z1095,Z6832,Z1095,Z1095⟩,⟨Z1974,(R (R Z7786 u52 52) u64 64),Z1974,Z1974⟩,Z2978,Z5292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5463 u63 63) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 Z1125 88),Z6843,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u39 Z1987 39),(R Z7797 u52 52),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2991⟩,⟨⟨(R u65 Z226 65),Z6010,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1357,Z7206,Z1357,Z1357⟩,Z2240,Z3357⟩,⟨⟨Z512,(R Z6378 u52 52),Z512,Z512⟩,⟨(R u93 Z1494 93),(R Z7448 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3758⟩,⟨⟨(R Z616 u80 80),Z6634,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7556 u52 52) u64 64),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2615 113),(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5601,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1175 88),(R Z6877 u64 64),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7825,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u39 Z315 39),Z6102,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1393,(R Z7296 u80 80),Z1393,Z1393⟩,Z2272,Z3469⟩,⟨⟨Z547,Z6440,Z547,Z547⟩,⟨(R u93 Z1535 93),(R Z7470 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2466,Z3847⟩,⟨⟨Z776,Z6674,Z776,Z776⟩,⟨Z1850,(R Z7619 u52 52),Z1850,Z1850⟩,Z2734,(R (R Z5108 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5679 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z7078 u80 80),Z1254,Z1254⟩,Z2170,(R Z3181 u64 64)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z6200,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u20 Z1424 20),Z7366,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2300 45),Z3589⟩,⟨⟨Z568,Z6536,Z568,Z568⟩,⟨(R Z1629 u64 64),Z7492,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2508 113),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z6758 u52 52),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1866,Z7725,Z1866,Z1866⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z5146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5816 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1337,(R Z7152 u52 52),Z1337,Z1337⟩,Z2198,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z482 u14 14),(R Z6310 u80 80),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z7409 u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u109 Z2328 109),Z3644⟩,⟨⟨Z585,Z6586,Z585,Z585⟩,⟨Z1753,(R Z7533 u52 52),Z1753,Z1753⟩,(R u113 Z2555 113),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R (R u20 Z1013 20) u52 52),(R Z6791 u80 80),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1945,(R Z7765 u64 64),Z1945,Z1945⟩,(R u113 Z2927 113),(R (R (R (R Z5186 u14 14) u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5508 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1134 88),Z6852,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2030,(R Z7805 u52 52),Z2030,Z2030⟩,(R Z2995 u124 124)⟩,⟨⟨Z244,Z6018,Z244,Z244⟩,⟨Z1369,Z7244,Z1369,Z1369⟩,Z2247,Z3375⟩,⟨⟨Z531,Z6394,Z531,Z531⟩,⟨(R u93 Z1498 93),(R (R Z7455 u52 52) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3762⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6651 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1822,Z7580,Z1822,Z1822⟩,(R (R Z2675 u120 120) u124 124),(R (R (R (R Z5072 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1180 88),(R Z6938 u80 80),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z2116 109),(R Z7835 u52 52),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u72 Z328 72),Z6134,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1400,(R Z7303 u80 80),Z1400,Z1400⟩,Z2279,Z3498⟩,⟨⟨Z555,Z6500,Z555,Z555⟩,⟨(R u29 Z1564 29),(R (R Z7476 u52 52) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2473,Z3860⟩,⟨⟨Z796,Z6682,Z796,Z796⟩,⟨Z1854,(R Z7691 u52 52),Z1854,Z1854⟩,(R u56 Z2750 56),(R (R Z5120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5724 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z7087,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2177,Z3197⟩,⟨⟨(R u1 Z408 1),Z6214,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z7379,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u109 Z2315 109),Z3616⟩,⟨⟨Z572,(R Z6548 u52 52),Z572,Z572⟩,⟨(R u88 Z1637 88),(R Z7500 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4916 u14 14) u78 78)⟩,⟨⟨(R u20 Z942 20),Z6768,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1870,(R Z7742 u52 52),Z1870,Z1870⟩,(R (R Z2836 u103 103) u120 120),(R (R Z5151 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5974,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1345,Z7165,Z1345,Z1345⟩,Z2212,Z3317⟩,⟨⟨Z489,(R Z6330 u80 80),Z489,Z489⟩,⟨(R u29 Z1474 29),(R (R Z7417 u52 52) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2332 45),Z3672⟩,⟨⟨Z595,(R Z6600 u64 64),Z595,Z595⟩,⟨(R Z1760 u97 97),Z7539,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2575,Z5010⟩,⟨⟨(R u93 Z1070 93),Z6802,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,(R Z7776 u52 52),Z1962,Z1962⟩,Z2942,Z5242⟩⟩⟩,⟨⟨⟨⟨Z35,Z5532,Z35,Z35⟩,⟨Z1140,Z6864,Z1140,Z1140⟩,⟨(R u56 (R u39 Z2038 39) 56),Z7810,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u60 Z3002 60)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z6026 u64 64),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1383,(R Z7259 u52 52),Z1383,Z1383⟩,Z2253,Z3417⟩,⟨⟨Z537,Z6422,Z537,Z537⟩,⟨(R u29 Z1504 29),(R Z7461 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2435,Z3767⟩,⟨⟨Z747,(R Z6658 u52 52),Z747,Z747⟩,⟨Z1829,(R Z7587 u64 64),Z1829,Z1829⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5637 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1184 88),(R Z6944 u80 80),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2133 u97 97),(R (R Z7841 u52 52) u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨(R u72 Z334 72),(R Z6148 u52 52),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1408,Z7313,Z1408,Z1408⟩,(R Z2289 u124 124),Z3512⟩,⟨⟨Z560,(R Z6510 u52 52),Z560,Z560⟩,⟨(R u93 Z1581 93),(R Z7481 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2485 u80 80),Z3866⟩,⟨⟨Z883,Z6704,Z883,Z883⟩,⟨Z1858,Z7708,Z1858,Z1858⟩,Z2777,(R (R Z5127 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5760 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1304 u81 81),Z7092,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2183,Z3205⟩,⟨⟨(R u65 Z440 65),(R Z6234 u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z7390,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u109 Z2319 109),Z3620⟩,⟨⟨Z577,Z6560,Z577,Z577⟩,⟨Z1712,Z7518,Z1712,Z1712⟩,(R u49 Z2530 49),Z4928⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z6778 u64 64),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u109 Z1906 109),Z7750,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2843 56),(R (R Z5160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5988,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1349,Z7177,Z1349,Z1349⟩,Z2224,Z3325⟩,⟨⟨Z501,(R Z6342 u80 80),Z501,Z501⟩,⟨(R u93 Z1486 93),(R Z7435 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2356 109),Z3686⟩,⟨⟨Z605,Z6610,Z605,Z605⟩,⟨Z1765,Z7543,Z1765,Z1765⟩,(R u49 Z2591 49),Z5036⟩,⟨⟨(R u93 Z1083 93),Z6814,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1971,(R Z7782 u52 52),Z1971,Z1971⟩,(R u60 Z2959 60),Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5558 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),(R Z6872 u52 52),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2047 56),(R Z7819 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3045⟩,⟨⟨(R u72 Z286 72),(R Z6078 u52 52),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1389,Z7274,Z1389,Z1389⟩,(R u60 Z2261 60),Z3460⟩,⟨⟨Z543,Z6430,Z543,Z543⟩,⟨(R u93 Z1527 93),(R Z7466 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2458 u64 64),Z3827⟩,⟨⟨(R Z771 u80 80),(R Z6666 u52 52),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1846,(R Z7606 u52 52),Z1846,Z1846⟩,(R u113 Z2713 113),(R (R Z5100 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z5656,Z87,Z87⟩,⟨(R u88 (R u72 Z1230 72) 88),Z7029,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2152,(R Z7847 u64 64),Z2152,Z2152⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z386 72),Z6170,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1414,(R Z7352 u64 64),Z1414,Z1414⟩,(R Z2294 u124 124),Z3543⟩,⟨⟨Z564,Z6518,Z564,Z564⟩,⟨(R u93 Z1593 93),(R (R Z7485 u64 64) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2492 49),Z3876⟩,⟨⟨Z929,Z6748,Z929,Z929⟩,⟨Z1862,(R Z7719 u52 52),Z1862,Z1862⟩,(R Z2782 u120 120),(R (R Z5139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5797,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,(R Z7139 u52 52),Z1327,Z1327⟩,Z2187,Z3209⟩,⟨⟨Z459,Z6274,Z459,Z459⟩,⟨Z1451,(R Z7402 u80 80),Z1451,Z1451⟩,(R u109 Z2323 109),Z3637⟩,⟨⟨Z581,(R Z6578 u52 52),Z581,Z581⟩,⟨(R Z1736 u33 33),(R Z7525 u52 52),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2551 113),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u20 Z991 20),(R Z6784 u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1936,(R Z7757 u52 52),Z1936,Z1936⟩,(R (R u56 (R (R Z2866 u24 24) u52 52) 56) u64 64),(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6002,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1353,(R Z7195 u80 80),Z1353,Z1353⟩,Z2236,Z3339⟩,⟨⟨(R Z508 u78 78),Z6358,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1490 93),(R Z7442 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2361 109),Z3722⟩,⟨⟨(R Z612 u80 80),Z6624,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7552 u52 52),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2605 113),(R (R Z5060 u14 14) u78 78)⟩,⟨⟨Z1114,(R Z6833 u52 52),Z1114,Z1114⟩,⟨Z1975,Z7789,Z1975,Z1975⟩,Z2979,(R (R Z5297 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5467,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,Z6844,Z1131,Z1131⟩,⟨(R u39 Z1990 39),Z7799,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2992⟩,⟨⟨(R u65 Z227 65),Z6012,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,Z7207,Z1358,Z1358⟩,Z2242,Z3359⟩,⟨⟨Z518,(R Z6380 u52 52),Z518,Z518⟩,⟨(R u93 Z1495 93),(R Z7449 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2386 45),Z3759⟩,⟨⟨(R Z617 u80 80),Z6636,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1818,Z7559,Z1818,Z1818⟩,(R u113 Z2616 113),(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1177 88),Z6879,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u45 Z2084 45),(R Z7832 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u39 Z318 39),Z6106,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1394,(R Z7298 u80 80),Z1394,Z1394⟩,Z2273,Z3471⟩,⟨⟨Z548,Z6442,Z548,Z548⟩,⟨(R u29 Z1554 29),(R Z7472 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2467,Z3854⟩,⟨⟨Z783,Z6676,Z783,Z783⟩,⟨Z1851,(R (R Z7622 u52 52) u64 64),Z1851,Z1851⟩,(R u56 Z2736 56),(R (R (R (R Z5114 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5697 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R Z7080 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2171,(R Z3182 u64 64)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z6202,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1425,(R Z7371 u52 52),Z1425,Z1425⟩,(R u45 Z2312 45),Z3613⟩,⟨⟨Z569,Z6540,Z569,Z569⟩,⟨(R (R Z1630 u24 24) u64 64),Z7493,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u113 Z2511 113),(R (R Z4907 u14 14) u78 78)⟩,⟨⟨(R Z934 u81 81),Z6760,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1867,(R Z7735 u52 52),Z1867,Z1867⟩,(R u39 Z2803 39),(R (R (R (R Z5147 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R Z5852 u63 63) u127 127),Z139,Z139⟩,⟨Z1341,(R Z7157 u64 64),Z1341,Z1341⟩,Z2199,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z483,(R Z6318 u80 80),Z483,Z483⟩,⟨(R u29 Z1468 29),(R (R Z7410 u64 64) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2329,Z3647⟩,⟨⟨Z588,Z6588,Z588,Z588⟩,⟨Z1756,Z7535,Z1756,Z1756⟩,(R u113 Z2556 113),Z4980⟩,⟨⟨(R u29 Z1044 29),(R (R Z6792 u64 64) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,(R Z7770 u52 52),Z1948,Z1948⟩,(R u113 Z2928 113),(R (R (R (R Z5192 u14 14) u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1135 88),(R Z6857 u52 52),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u39 Z2032 39),(R Z7806 u52 52),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z2996 u124 124)⟩,⟨⟨Z247,Z6020,Z247,Z247⟩,⟨Z1370,(R Z7247 u64 64),Z1370,Z1370⟩,(R u60 Z2248 60),Z3376⟩,⟨⟨Z533,(R Z6398 u64 64),Z533,Z533⟩,⟨(R u93 Z1499 93),(R Z7457 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2409 109),Z3763⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6652 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1823,(R Z7582 u52 52),Z1823,Z1823⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5088 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5611,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1181 88),(R (R Z6940 u52 52) u80 80),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2121 109),(R Z7838 u52 52),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u72 Z329 72),Z6138,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1403,(R Z7305 u80 80),Z1403,Z1403⟩,Z2281,Z3500⟩,⟨⟨Z556,Z6502,Z556,Z556⟩,⟨(R u29 Z1565 29),(R (R Z7477 u52 52) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2478,Z3861⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z6684,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1855,Z7693,Z1855,Z1855⟩,Z2754,(R (R Z5122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5736,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z7088,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2178,Z3198⟩,⟨⟨(R u1 Z420 1),Z6218,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u20 Z1430 20),(R Z7384 u52 52),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u109 Z2316 109),Z3617⟩,⟨⟨Z573,Z6550,Z573,Z573⟩,⟨(R u88 Z1647 88),Z7513,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2522,(R (R Z4919 u14 14) u78 78)⟩,⟨⟨(R u20 Z943 20),Z6772,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1871,Z7744,Z1871,Z1871⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5978,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1346,Z7168,Z1346,Z1346⟩,Z2219,Z3318⟩,⟨⟨Z495,(R Z6334 u80 80),Z495,Z495⟩,⟨(R u29 Z1483 29),(R Z7419 u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2334 45),Z3680⟩,⟨⟨Z599,Z6604,Z599,Z599⟩,⟨(R Z1761 u97 97),(R Z7540 u52 52),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2587 49),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u93 Z1076 93),(R Z6805 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,Z7777,Z1963,Z1963⟩,Z2946,(R (R Z5257 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5533,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,Z6865,Z1146,Z1146⟩,⟨Z2041,Z7813,Z2041,Z2041⟩,(R u60 Z3009 60)⟩,⟨⟨(R u72 Z276 72),Z6036,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1384,Z7261,Z1384,Z1384⟩,(R u60 Z2254 60),Z3422⟩,⟨⟨Z539,Z6424,Z539,Z539⟩,⟨(R u29 Z1505 29),(R (R Z7462 u52 52) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2446,Z3773⟩,⟨⟨Z748,(R Z6660 u52 52),Z748,Z748⟩,⟨Z1831,(R Z7591 u52 52),Z1831,Z1831⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z5093 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5652 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,Z6950,Z1187,Z1187⟩,⟨Z2136,(R (R Z7842 u52 52) u64 64),Z2136,Z2136⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z352 u103 103),Z6150,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1409,Z7325,Z1409,Z1409⟩,(R Z2291 u124 124),Z3531⟩,⟨⟨Z561,(R Z6512 u52 52),Z561,Z561⟩,⟨(R u93 Z1582 93),(R (R Z7482 u64 64) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2486 u80 80),Z3868⟩,⟨⟨(R u20 Z894 20),(R Z6708 u64 64),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1859,(R Z7712 u52 52),Z1859,Z1859⟩,Z2778,(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5772,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z7093,Z1307,Z1307⟩,Z2184,Z3206⟩,⟨⟨(R u65 Z446 65),Z6258,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,(R Z7394 u64 64),Z1440,Z1440⟩,(R u109 Z2320 109),Z3632⟩,⟨⟨Z578,Z6564,Z578,Z578⟩,⟨Z1723,(R Z7521 u64 64),Z1723,Z1723⟩,(R u49 Z2532 49),Z4931⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z6779 u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u109 Z1917 109),(R Z7754 u52 52),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R u56 (R (R Z2862 u24 24) u52 52) 56) u64 64),(R (R Z5163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5994,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1350,Z7181,Z1350,Z1350⟩,Z2231,Z3331⟩,⟨⟨Z505,(R Z6344 u80 80),Z505,Z505⟩,⟨(R u93 Z1487 93),(R Z7437 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2357 109),Z3688⟩,⟨⟨Z606,Z6612,Z606,Z606⟩,⟨(R u39 Z1770 39),Z7544,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2602 113),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u93 Z1088 93),(R Z6817 u64 64),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1972,(R Z7783 u52 52),Z1972,Z1972⟩,(R u60 Z2962 60),(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5576 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1171 u24 24),(R (R Z6873 u52 52) u64 64),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u72 Z2069 72),(R Z7820 u52 52),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u72 Z289 72),(R Z6080 u52 52),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1390,(R Z7279 u52 52),Z1390,Z1390⟩,(R u60 Z2262 60),Z3463⟩,⟨⟨Z544,Z6432,Z544,Z544⟩,⟨(R u93 Z1530 93),(R (R Z7467 u64 64) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2459 u64 64),Z3828⟩,⟨⟨(R Z772 u80 80),(R Z6668 u52 52),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1847,Z7608,Z1847,Z1847⟩,(R u113 Z2714 113),(R (R (R (R Z5101 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5662 u63 63) u127 127),Z88,Z88⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z7033 u64 64),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2156,(R Z7850 u64 64),Z2156,Z2156⟩,Z3158⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z6174 u80 80),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u60 Z1417 60),(R Z7356 u52 52),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2297 45),Z3568⟩,⟨⟨Z565,Z6520,Z565,Z565⟩,⟨(R Z1604 u127 127),(R Z7486 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3878⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z6749 u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1863,(R Z7720 u52 52),Z1863,Z1863⟩,(R Z2783 u120 120),(R (R Z5141 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5801 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1331,(R Z7146 u52 52),Z1331,Z1331⟩,Z2188,Z3306⟩,⟨⟨Z463,Z6278,Z463,Z463⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z7403 u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u109 Z2324 109),Z3639⟩,⟨⟨Z582,(R Z6580 u52 52),Z582,Z582⟩,⟨Z1749,Z7527,Z1749,Z1749⟩,(R u113 Z2552 113),Z4964⟩,⟨⟨(R u20 Z992 20),(R Z6786 u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1937,(R (R Z7758 u52 52) u64 64),Z1937,Z1937⟩,(R u49 Z2895 49),(R (R (R (R Z5177 u14 14) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z194,Z6004,Z194,Z194⟩,⟨Z1354,(R (R Z7196 u52 52) u80 80),Z1354,Z1354⟩,Z2237,Z3351⟩,⟨⟨Z509,Z6370,Z509,Z509⟩,⟨(R u93 Z1491 93),(R (R Z7443 u64 64) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2363 109),Z3733⟩,⟨⟨(R Z613 u80 80),(R Z6628 u64 64),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7553 u52 52),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2612 113),(R (R Z5061 u14 14) u78 78)⟩,⟨⟨(R Z1117 u24 24),Z6835,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1976,(R Z7790 u64 64),Z1976,Z1976⟩,Z2982,(R (R Z5453 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21794 ok21794)
