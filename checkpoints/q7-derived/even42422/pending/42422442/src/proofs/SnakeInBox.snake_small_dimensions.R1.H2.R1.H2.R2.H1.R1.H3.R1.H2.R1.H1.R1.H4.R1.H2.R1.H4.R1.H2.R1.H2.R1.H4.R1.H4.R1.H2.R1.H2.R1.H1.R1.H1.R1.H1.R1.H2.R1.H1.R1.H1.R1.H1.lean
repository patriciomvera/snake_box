import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s17381 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 118756383326216) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 130303739125901) (lf 9003002017000365523092) (lf 3309861)) (node (node (lf 13624254603) (lf 91270471270436) (lf 13624254603) (lf 13624254603)) (lf 64324987297813) (lf 16980353181) (lf 92368640737296)) (node (node (lf 10182981059645083369476) (lf 127556637229126) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4362575901) (lf 1049465172316979368) (lf 1409068)) (node (lf 10847144912193109426215) (lf 57730333745221) (lf 134706483601589) (lf 94569274638376))) (node (node (node (lf 11074084997) (lf 129751499767816) (lf 11074084997) (lf 11074084997)) (lf 61026049777679) (lf 119311441649815) (lf 3506497)) (node (node (lf 95118293082253) (lf 127556503011396) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424759956) (lf 1990887) (lf 7084324422609508073488)) (node (lf 100615985488019) (lf 16980091053) (lf 15906726061) (lf 131953610063926)) (node (lf 31338833174565) (lf 1044945627757707400) (lf 135805928259766) (lf 8855220876281263800364))) (node (node (node (lf 2617434119) (lf 1163278) (lf 2617434119) (lf 2617434119)) (lf 4362461225) (lf 123709622509781) (lf 3490145)) (node (node (lf 87420906365063) (lf 9002758795676143108132) (lf 87420906365063) (lf 87420906365063)) (lf 101717107859607) (lf 15906676901) (lf 94568469331996)) (node (lf 120958896808084) (lf 12819226783) (lf 132507192090799) (lf 131956428636256)) (node (lf 7046766601) (lf 129757137682572) (lf 16980385985) (lf 123157382692916))) (node (node (node (lf 9740061023700435124228) (lf 1212436) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11216124835161132335144) (lf 122060556353738) (lf 3187075)) (node (node (lf 1224988445433233416) (lf 127555697705016) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 106115288719529) (lf 16040911047) (lf 138549069316126)) (node (lf 10773348927599370633253) (lf 5839069255) (lf 132507124990184) (lf 116558702215196)) (node (lf 1400875) (lf 1089988771796639890) (lf 3383707) (lf 138552827412566)))) (node (node (node (node (lf 1138823) (lf 91268592222216) (lf 1138823) (lf 1138823)) (lf 846771849111306380) (lf 48934106488855) (lf 3309863)) (node (node (lf 1155085) (lf 127554355527716) (lf 1155085) (lf 1155085)) (lf 99517816152213) (lf 1843297) (lf 100065222246416)) (node (node (lf 99516339626117) (lf 135253218738246) (lf 99516339626117) (lf 99516339626117)) (lf 8389107765) (lf 16040960235) (lf 105564793733166)) (node (lf 96218610196615) (lf 119310502125765) (lf 134705544077493) (lf 95668786282536))) (node (node (node (lf 13221601413) (lf 8560262102494514708488) (lf 13221601413) (lf 13221601413)) (lf 105015105872015) (lf 135804653068487) (lf 3293509)) (node (node (lf 10537246853) (lf 135253218738246) (lf 10537246853) (lf 10537246853)) (lf 1499191) (lf 7852597349) (lf 8855220860888101011472)) (node (lf 118208171532423) (lf 4362592287) (lf 139104396091565) (lf 117660629778496)) (node (lf 2751782921) (lf 1663051) (lf 2072701) (lf 117659287601196))) (node (node (node (lf 10134560903) (lf 7305658328797149446158) (lf 10134560903) (lf 10134560903)) (lf 7583834159) (lf 123159866687700) (lf 3228003)) (node (node (lf 96217938911367) (lf 101166210285606) (lf 96217938911367) (lf 96217938911367)) (lf 7010591510958326464662) (lf 1892455) (lf 105563585773596)) (node (lf 157232243326990) (lf 106115624304824) (lf 1080995317913796782) (lf 6198817663272125448220)) (node (lf 128104447402149) (lf 183623408467982) (lf 16913268928) (lf 123157516910646))) (node (node (node (lf 92918464454789) (lf 91269531746326) (lf 92918464454789) (lf 92918464454789)) (lf 12282405043) (lf 8389369941) (lf 3416479)) (node (node (lf 9731932296) (lf 9076770962947600744504) (lf 9731932296) (lf 9731932296)) (lf 105565532897448) (lf 15503777959) (lf 105564391079976)) (node (lf 99517413531813) (lf 126458200129735) (lf 16577896691) (lf 131951865233436)) (node (lf 11611234443) (lf 64327135043605) (lf 3277079) (lf 6124958618387998687240)))) (node (node (node (node (lf 1089541) (lf 107761266884616) (lf 1089541) (lf 1089541)) (lf 8707709974640019669132) (lf 65426780905495) (lf 3244337)) (node (node (lf 95117487743115) (lf 118758396592166) (lf 95117487743115) (lf 95117487743115)) (lf 103916265447573) (lf 15101321433) (lf 1179664)) (node (node (lf 810733704834072708) (lf 130856380121176) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953559221) (lf 1071986469458493610) (lf 1425454)) (node (lf 127005338427527) (lf 119310502125705) (lf 1103514964915290292) (lf 8855301938875533361192))) (node (node (node (lf 1105927) (lf 7305649320498383061004) (lf 1105927) (lf 1105927)) (lf 1071961176664260774) (lf 9076798002144061571222) (lf 3342675)) (node (node (lf 1171471) (lf 1949806) (lf 1171471) (lf 1171471)) (lf 65424633258007) (lf 7852564517) (lf 8855301925681393827856)) (node (lf 963857191810515078) (lf 4228243487) (lf 15906676909) (lf 131954818023496)) (node (lf 57727112241161) (lf 13624713357) (lf 16980549869) (lf 100067235512366))) (node (node (node (lf 11208351879) (lf 7969885230639977381902) (lf 11208351879) (lf 11208351879)) (lf 7583670313) (lf 761931) (lf 3244397)) (node (node (lf 783713206245908618) (lf 118758396592166) (lf 783713206245908618) (lf 783713206245908618)) (lf 9076653869361651826838) (lf 7449927719) (lf 138548935098396)) (node (lf 105014031999119) (lf 1459221260487139332) (lf 1974385) (lf 7822176177757792567324)) (node (lf 101716168319113) (lf 5839167571) (lf 3260675) (lf 131954281152576))) (node (node (node (lf 756683911430455428) (lf 135249997512726) (lf 756683911430455428) (lf 756683911430455428)) (lf 16308953267) (lf 1843421) (lf 3359103)) (node (node (lf 12013723795) (lf 118760409858116) (lf 12013723795) (lf 12013723795)) (lf 1548467) (lf 132506789404841) (lf 1376296)) (node (lf 99517413499013) (lf 126458200121478) (lf 2007157) (lf 7895963155152276619294)) (node (lf 1053937981860438154) (lf 134704738771141) (lf 3359007) (lf 6124994647185017716744)))) (node (node (node (node (lf 4630683653) (lf 7969885227341442498568) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 119311441748119) (lf 3506491)) (node (node (lf 11610988683) (lf 127555697705016) (lf 11610988683) (lf 11610988683)) (lf 103915996881045) (lf 1892581) (lf 6715371526736136437776)) (node (node (lf 954862087519248516) (lf 130857453863016) (lf 954862087519248516) (lf 954862087519248516)) (lf 12685058221) (lf 13429734148749317144620) (lf 1474612)) (node (lf 1035927981128999046) (lf 128106595131529) (lf 13798700558169410289718) (lf 117659019165736))) (node (node (node (lf 4764803079) (lf 81373390077966) (lf 4764803079) (lf 4764803079)) (lf 8781505959233624260750) (lf 1777753) (lf 3391835)) (node (node (lf 2080497671) (lf 129756868477016) (lf 2080497671) (lf 2080497671)) (lf 135802102669491) (lf 15638241477) (lf 131951059927056)) (node (lf 1279072875734867988) (lf 12953575599) (lf 925807) (lf 1736788)) (node (lf 31338833158153) (lf 15906414733) (lf 25636487230) (lf 117659421818926))) (node (node (node (lf 13356032135) (lf 129751902421006) (lf 13356032135) (lf 13356032135)) (lf 4362412049) (lf 1810635) (lf 3277173)) (node (node (lf 9346855575561) (lf 107764488110136) (lf 9346855575561) (lf 9346855575561)) (lf 35737953558569) (lf 16577798375) (lf 105563719991326)) (node (lf 122058542669974) (lf 15369674949) (lf 7584194665) (lf 100066027552796)) (node (lf 828755251310133384) (lf 14295916691) (lf 3416479) (lf 131955623329876))) (node (node (node (lf 900812294115631236) (lf 7969822184643240591382) (lf 900812294115631236) (lf 900812294115631236)) (lf 31339638579221) (lf 16980353237) (lf 3506559)) (node (node (lf 29139004465171) (lf 134153572876356) (lf 29139004465171) (lf 29139004465171)) (lf 1466539) (lf 128108474212521) (lf 105564659515436)) (node (lf 1026915284316102788) (lf 40136939708425) (lf 68727329169461) (lf 95668115193886)) (node (lf 7315234853) (lf 9003002018649834406084) (lf 3178789) (lf 101164197019656))))) (node (node (node (node (node (lf 1106053) (lf 127552476479496) (lf 1106053) (lf 1106053)) (lf 103915460010125) (lf 9003002018649834291348) (lf 3326245)) (node (node (lf 11476787339) (lf 101166076067876) (lf 11476787339) (lf 11476787339)) (lf 93091568025198314593337364) (lf 15101321431) (lf 94567664025616)) (node (node (lf 99516339626131) (lf 129755660517446) (lf 99516339626131) (lf 99516339626131)) (lf 8389140541) (lf 1080992019110232232) (lf 138550008840236)) (node (lf 10847144907794660253702) (lf 48933166948361) (lf 139104664461525) (lf 7084333443002902364200))) (node (node (node (lf 13221568645) (lf 130851011411976) (lf 13221568645) (lf 13221568645)) (lf 96218744414351) (lf 135804250415255) (lf 3522881)) (node (node (lf 10537279629) (lf 1622086) (lf 10537279629) (lf 10537279629)) (lf 9002839869819446395028) (lf 1990891) (lf 8855211853688846254096)) (node (lf 118208171532435) (lf 16980091037) (lf 16175177957) (lf 1490998)) (node (lf 22542605918217) (lf 8560262138234951729288) (lf 135805928128694) (lf 8855301941074556616748))) (node (node (node (lf 4764917767) (lf 118756785979406) (lf 4764917767) (lf 4764917767)) (lf 3154452497) (lf 119311441764553) (lf 3514795)) (node (node (lf 96216999387271) (lf 8560118002699601379364) (lf 96216999387271) (lf 96216999387271)) (lf 135802102669479) (lf 16443547845) (lf 95667980976156)) (node (lf 120958896808076) (lf 1581121) (lf 132507192058031) (lf 1835104)) (node (lf 57728185999369) (lf 129757137633420) (lf 16175079617) (lf 131953475846196))) (node (node (node (lf 92918464454791) (lf 107762072190996) (lf 92918464454791) (lf 92918464454791)) (lf 11216124825265393434640) (lf 6510321749) (lf 3219847)) (node (node (lf 79724190736521) (lf 129754720993336) (lf 79724190736521) (lf 79724190736521)) (lf 106115288703145) (lf 16040911015) (lf 94569274638376)) (node (lf 10773348923201055662084) (lf 12027736550504451858438) (lf 1990771) (lf 9298113862040845713436)) (node (lf 3154485291) (lf 1744981) (lf 3293449) (lf 131956428636256)))) (node (node (node (node (lf 1204359) (lf 9002758780282980319240) (lf 1204359) (lf 1204359)) (lf 1062952877763674276) (lf 65426915254295) (lf 3326247)) (node (node (lf 24740957888523) (lf 129753378816036) (lf 24740957888523) (lf 24740957888523)) (lf 134702322573477) (lf 193520556802136) (lf 105562780467216)) (node (node (lf 117108525670533) (lf 8560262136579375169606) (lf 117108525670533) (lf 117108525670533)) (lf 4094009373) (lf 15906726091) (lf 109962840309806)) (node (lf 127005338443943) (lf 128106595147973) (lf 1135041812513980628) (lf 9297942731852075089960))) (node (node (node (lf 11074183301) (lf 90169349013516) (lf 11074183301) (lf 11074183301)) (lf 131403384938639) (lf 122609976533143) (lf 3293511)) (node (node (lf 11610988677) (lf 1769560) (lf 11610988677) (lf 11610988677)) (lf 31339772698647) (lf 7047258181) (lf 95667175669776)) (node (lf 118209782210711) (lf 532543) (lf 16175177901) (lf 131954281152576)) (node (lf 7046766631) (lf 1925323) (lf 1711436585663037532) (lf 123156845821996))) (node (node (node (lf 11208302727) (lf 91268994875406) (lf 11208302727) (lf 11208302727)) (lf 7583686673) (lf 119311374647496) (lf 3342691)) (node (node (lf 6420178585566483398790) (lf 8560118003799113007142) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 9076653869361651925158) (lf 7047274567) (lf 117658213859356)) (node (lf 157234323775510) (lf 1613893) (lf 131957436268718) (lf 7822131141761518780444)) (node (lf 101716168335497) (lf 183625824419854) (lf 138554573062336) (lf 131953610063926))) (node (node (node (lf 110510650499205) (lf 108861718052886) (lf 110510650499205) (lf 110510650499205)) (lf 12148170899) (lf 6241820701) (lf 3441021)) (node (node (lf 1543675923) (lf 108864805060676) (lf 1543675923) (lf 1543675923)) (lf 105565532881064) (lf 9076870068535266164902) (lf 116559507521576)) (node (lf 95119098552453) (lf 117661167575174) (lf 16443662515) (lf 138548935098396)) (node (lf 15772000427) (lf 102762974726248130400632852) (lf 3375389) (lf 8559928836122088685576)))) (node (node (node (node (lf 2483101701) (lf 7969876220142187741192) (lf 2483101701) (lf 2483101701)) (lf 1062952877763625100) (lf 12618104419557713690646) (lf 3424565)) (node (node (lf 9731940491) (lf 127554489745446) (lf 9731940491) (lf 9731940491)) (lf 101716973625493) (lf 15101305049) (lf 138548129792016)) (node (node (lf 954848892909928580) (lf 134154915053656) (lf 954848892909928580) (lf 954848892909928580)) (lf 12953559213) (lf 1941613) (lf 138550143057966)) (node (lf 819750800968704134) (lf 128106595147913) (lf 1135041811574325428) (lf 105564391079976))) (node (node (node (lf 1006706695) (lf 7969732107153134878732) (lf 1006706695) (lf 1006706695)) (lf 1071952929991475342) (lf 9076770979996205891734) (lf 3424597)) (node (node (lf 2080514063) (lf 1998964) (lf 2080514063) (lf 2080514063)) (lf 65424633159703) (lf 6778560549) (lf 105562780467216)) (node (lf 963870386419851410) (lf 516143) (lf 16980484269) (lf 1638472)) (node (lf 3825541157) (lf 15906463885) (lf 1139544861982818492) (lf 8855301942174068244526))) (node (node (node (lf 13355835527) (lf 8781541969884674048014) (lf 13355835527) (lf 13355835527)) (lf 4362444817) (lf 190221686292554) (lf 3342701)) (node (node (lf 783713206245908614) (lf 129753513033766) (lf 783713206245908614) (lf 783713206245908614)) (lf 9076653868811560468630) (lf 7986798631) (lf 94568603549726)) (node (lf 122606218043535) (lf 14295834821) (lf 62129856946281) (lf 94568469331996)) (node (lf 128105521160357) (lf 12470512451469814947858) (lf 3293443) (lf 138551351017536))) (node (node (node (lf 900799099506311300) (lf 7305658333195195957270) (lf 900799099506311300) (lf 900799099506311300)) (lf 16308920467) (lf 16980386013) (lf 3383707)) (node (node (lf 14161207443) (lf 127556503011396) (lf 14161207443) (lf 14161207443)) (lf 1548459) (lf 128108608430249) (lf 138549740404776)) (node (lf 125906229502117) (lf 1646665) (lf 68727329415253) (lf 8855193846986918133790)) (node (lf 1417261) (lf 119311307415701) (lf 3408159) (lf 7305586267904576503816)))) (node (node (node (node (lf 4630814725) (lf 8560181037701221892104) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 135804653084887) (lf 3350935)) (node (node (lf 86321394720901) (lf 108864805060676) (lf 86321394720901) (lf 86321394720901)) (lf 134702322458773) (lf 1925349) (lf 7084306408210998558736)) (node (node (lf 1237015) (lf 130857722298476) (lf 1237015) (lf 1237015)) (lf 12685058205) (lf 16175177963) (lf 138550545711156)) (node (lf 1035927981531652230) (lf 128107668906121) (lf 135805995245751) (lf 123156577386536))) (node (node (node (lf 1543626759) (lf 7305586271203111387150) (lf 1543626759) (lf 1543626759)) (lf 4362461229) (lf 53332287348821) (lf 3318163)) (node (node (lf 3154370575) (lf 130856380121176) (lf 3154370575) (lf 3154370575)) (lf 105015777091751) (lf 15638241445) (lf 138548129792016)) (node (lf 1279072875734867980) (lf 12953575583) (lf 7584210991) (lf 138552693194836)) (node (lf 57728185999397) (lf 129757137682628) (lf 210014640652350) (lf 123156980039726))) (node (node (node (lf 7305658333200028598407) (lf 130851414065166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7583834153) (lf 1827027) (lf 3211639)) (node (node (lf 1140973581) (lf 108863999754296) (lf 1140973581) (lf 1140973581)) (lf 35737953542185) (lf 15638257863) (lf 117658348077086)) (node (lf 122058542669966) (lf 14295801989) (lf 16175194349) (lf 9297978754052024352796)) (node (lf 1044936279962468516) (lf 16309215443) (lf 3482023) (lf 138552693194836))) (node (node (node (lf 1006739467) (lf 9076626829067826954262) (lf 1006739467) (lf 1006739467)) (lf 64324987412501) (lf 14832803997) (lf 3539327)) (node (node (lf 46731190509587) (lf 135253084520516) (lf 46731190509587) (lf 46731190509587)) (lf 104466222563498) (lf 132506789159081) (lf 116559775957036)) (node (lf 1026919682362613892) (lf 57730333745223) (lf 13724904574675183108148) (lf 98966650126366)) (node (lf 7315234829) (lf 8117540287063797563540) (lf 3195173) (lf 107761266884616))))) (node (node (node (node (node (lf 1138821) (lf 9002749773083725561864) (lf 1138821) (lf 1138821)) (lf 130304812884133) (lf 1761367) (lf 3162407)) (node (node (lf 13624270987) (lf 1343524) (lf 13624270987) (lf 13624270987)) (lf 101716973740197) (lf 15101321375) (lf 95667175669776)) (node (node (lf 117108525670547) (lf 130855172161606) (lf 117108525670547) (lf 117108525670547)) (lf 4094074925) (lf 1080992018976014504) (lf 98967723868206)) (node (lf 10847144912192706764806) (lf 57729259970569) (lf 139104664461493) (lf 7895990182247599030312))) (node (node (node (lf 10000375941) (lf 134149546344456) (lf 10000375941) (lf 10000375941)) (lf 131403384971431) (lf 135804116164807) (lf 3178821)) (node (node (lf 11611021453) (lf 118760544075846) (lf 11611021453) (lf 11611021453)) (lf 9002857884217955877012) (lf 133056612319460) (lf 94567664025616)) (node (lf 118209782145171) (lf 4362592311) (lf 132507057823917) (lf 138550679928886)) (node (lf 57727112241189) (lf 1044953874296258696) (lf 135805122822326) (lf 105564659515436))) (node (node (node (lf 4765048839) (lf 127552879132686) (lf 4765048839) (lf 4765048839)) (lf 7583686697) (lf 123709622509769) (lf 3539297)) (node (node (lf 96217938927759) (lf 8707755005684329529380) (lf 96217938927759) (lf 96217938927759)) (lf 135802102669463) (lf 16443547813) (lf 98966515908636)) (node (lf 990895282651824268) (lf 1441187619047702584) (lf 131957436268774) (lf 1966192)) (node (lf 101716168335525) (lf 7449698319) (lf 16913400032) (lf 116560447045686))) (node (node (node (lf 110510650499207) (lf 108861583835156) (lf 110510650499207) (lf 110510650499207)) (lf 11216124835161132302352) (lf 8389402717) (lf 3375485)) (node (node (lf 9731948684) (lf 130854232637496) (lf 9731948684) (lf 9731948684)) (lf 105565532897460) (lf 16577781959) (lf 95668786282536)) (node (lf 10773348927599102173188) (lf 127008023060679) (lf 7986913395) (lf 117658213859356)) (node (lf 10994736874783114616842) (lf 64327403610181) (lf 3457297) (lf 138553498501216)))) (node (node (node (node (lf 1204363) (lf 101164197019656) (lf 1204363) (lf 1204363)) (lf 1062944631225090188) (lf 65426781003847) (lf 3244331)) (node (node (lf 24740957921293) (lf 101166210285606) (lf 24740957921293) (lf 24740957921293)) (lf 134702322573461) (lf 23623114844) (lf 116557896908816)) (node (node (lf 117110136348821) (lf 127557845188696) (lf 117110136348821) (lf 117110136348821)) (lf 8389107757) (lf 16040943819) (lf 116559910174766)) (node (lf 100617059360903) (lf 110514274869385) (lf 1135041812513980596) (lf 8855256902879259574312))) (node (node (node (lf 13221666949) (lf 1146892) (lf 13221666949) (lf 13221666949)) (lf 131404458745999) (lf 135804116066455) (lf 3408207)) (node (node (lf 11611119757) (lf 1900648) (lf 11611119757) (lf 11611119757)) (lf 65424767508519) (lf 7315693605) (lf 98965710602256)) (node (lf 118209782145159) (lf 4228309023) (lf 16980484325) (lf 1572928)) (node (lf 31338833174537) (lf 1663115) (lf 1711436585662906428) (lf 131952938975276))) (node (node (node (lf 13355786375) (lf 8560036925811680657422) (lf 13355786375) (lf 13355786375)) (lf 4362444841) (lf 123159866687688) (lf 3178857)) (node (node (lf 711647915559436422) (lf 107763280150566) (lf 711647915559436422) (lf 711647915559436422)) (lf 9076653869361651925142) (lf 7047274535) (lf 131951865233436)) (node (lf 157234323775502) (lf 1459221259681832964) (lf 131957436235950) (lf 86871887822876)) (node (lf 128105521160359) (lf 183625824387086) (lf 16107962560) (lf 109964048269376))) (node (node (node (lf 110512261111941) (lf 1228822) (lf 110512261111941) (lf 110512261111941)) (lf 16308936883) (lf 8389369885) (lf 3506557)) (node (node (lf 10134659219) (lf 7969885260326791331908) (lf 10134659219) (lf 10134659219)) (lf 1414164371881738282) (lf 108807456308923179341512744) (lf 117659019165736)) (node (lf 125905692598437) (lf 126457260597382) (lf 16577880243) (lf 6715371534432717832222)) (node (lf 11745452171) (lf 102762974726248130400518164) (lf 3391773) (lf 81372987424776)))) (node (node (node (node (lf 1409392645) (lf 8560172030501967134728) (lf 1409392645) (lf 1409392645)) (lf 1433647) (lf 119311441748167) (lf 3359035)) (node (node (lf 95118293049483) (lf 130853024677926) (lf 95118293049483) (lf 95118293049483)) (lf 134702591025317) (lf 123709958095064) (lf 85771570872336)) (node (node (lf 954862087519248530) (lf 135254426697816) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953559197) (lf 68727060930605) (lf 100067638165556)) (node (lf 1035927981531660455) (lf 128107668906181) (lf 2023543) (lf 109962437656616))) (node (node (node (lf 1543577607) (lf 8707754992490189996044) (lf 1543577607) (lf 1543577607)) (lf 1071961176664260750) (lf 9076798002144061472918) (lf 3473751)) (node (node (lf 3154255887) (lf 2015350) (lf 3154255887) (lf 3154255887)) (lf 101717107957927) (lf 15906709733) (lf 116557896908816)) (node (lf 963870385950048390) (lf 516127) (lf 9298240007368016167084) (lf 117661971955796)) (node (lf 2751766537) (lf 15906611397) (lf 25636552814) (lf 105564793733166))) (node (node (node (lf 11208417415) (lf 9076689875064563744782) (lf 11208417415) (lf 11208417415)) (lf 7583834157) (lf 1827037) (lf 3285391)) (node (node (lf 783713206178758790) (lf 130853024677926) (lf 783713206178758790) (lf 783713206178758790)) (lf 1515577) (lf 6912794663) (lf 95668115193886)) (node (lf 104464276177038) (lf 15369576645) (lf 7584211053) (lf 9297933718055750565916)) (node (lf 128104447385737) (lf 14430150867) (lf 3326211) (lf 138551887888456))) (node (node (node (lf 900812293645844612) (lf 91269531746326) (lf 900812293645844612) (lf 900812293645844612)) (lf 1089971177462849682) (lf 15101304989) (lf 3408255)) (node (node (lf 945853788350218387) (lf 129755526299716) (lf 945853788350218387) (lf 945853788350218387)) (lf 1564851) (lf 132506789388489) (lf 95669054717996)) (node (lf 810742502202318980) (lf 48933166964805) (lf 68727329415221) (lf 9297915704756752678942)) (node (lf 3020251149) (lf 134704738771093) (lf 3473695) (lf 90169080578056)))) (node (node (node (node (lf 9463472261) (lf 118756383326216) (lf 9463472261) (lf 9463472261)) (lf 7449468943) (lf 122610110881943) (lf 3375425)) (node (node (lf 95117487743109) (lf 1605700) (lf 95117487743109) (lf 95117487743109)) (lf 6936804533563976614036) (lf 1990885) (lf 92368640737296)) (node (node (lf 47832447049751) (lf 134156257230956) (lf 47832447049751) (lf 47832447049751)) (lf 16980091061) (lf 132507057873069) (lf 105565330604086)) (node (lf 1384489) (lf 1044953874296258756) (lf 135805189939383) (lf 138549740404776))) (node (node (node (lf 2617368583) (lf 7969669057857863204878) (lf 2617368583) (lf 2617368583)) (lf 3154485265) (lf 53332287348809) (lf 3375457)) (node (node (lf 87420906365067) (lf 6789149506826970382372) (lf 87420906365067) (lf 87420906365067)) (lf 105015777091735) (lf 16443613413) (lf 86871887822876)) (node (lf 103364630315148) (lf 12819292335) (lf 7584210991) (lf 1753174)) (node (lf 57727112224777) (lf 120959836651660) (lf 16980517089) (lf 131953073193006))) (node (node (node (lf 1122313) (lf 134149948997646) (lf 1122313) (lf 1122313)) (lf 7583637521) (lf 1827019) (lf 3252619)) (node (node (lf 1140973577) (lf 7969885253729721565240) (lf 1140973577) (lf 1140973577)) (lf 106115288719541) (lf 15638257831) (lf 131951999451166)) (node (lf 999903581552427150) (lf 1026937276696404100) (lf 16175194345) (lf 105563585773596)) (node (lf 1044928033423917192) (lf 14430134419) (lf 3514795) (lf 123159664394326))) (node (node (node (lf 2885804043) (lf 107762206408726) (lf 2885804043) (lf 2885804043)) (lf 64325255864357) (lf 2072797) (lf 85771570872336)) (node (node (lf 29139004465157) (lf 8560262135479863541828) (lf 29139004465157) (lf 29139004465157)) (lf 4362575925) (lf 1080992019110461640) (lf 117659287601196)) (node (lf 1026919682631049348) (lf 48933166964745) (lf 139104664576213) (lf 105563719991326)) (node (lf 95119232770189) (lf 9003002018649834406036) (lf 3227941) (lf 108860778528776))))) (node (node (node (node (node (lf 1204357) (lf 7305658325498614562824) (lf 1204357) (lf 1204357)) (lf 130303739076749) (lf 65426915254343) (lf 3211559)) (node (node (lf 909820592747806859) (lf 118758262374436) (lf 909820592747806859) (lf 909820592747806859)) (lf 101716973740181) (lf 14967038111) (lf 98965710602256)) (node (node (lf 117110136283283) (lf 134153707094086) (lf 117110136283283) (lf 117110136283283)) (lf 4094074909) (lf 7449976939) (lf 100067235512366)) (node (lf 100617059377319) (lf 57730333745161) (lf 139104664330421) (lf 8855220874082240544808))) (node (node (node (lf 11074117765) (lf 135249057988616) (lf 11074117765) (lf 11074117765)) (lf 131403384971407) (lf 118211661586583) (lf 3195205)) (node (node (lf 95118293049477) (lf 127556637229126) (lf 95118293049477) (lf 95118293049477)) (lf 9002857885867424645268) (lf 1876069) (lf 7084333429808762830864)) (node (lf 100615985488007) (lf 4362592303) (lf 16980517101) (lf 116561118134336)) (node (lf 3825541159) (lf 1044953874296242312) (lf 1112522164304265398) (lf 109962706092076))) (node (node (node (lf 9597689991) (lf 134149948997646) (lf 9597689991) (lf 9597689991)) (lf 4362461201) (lf 123709622493385) (lf 3195235)) (node (node (lf 96217938911371) (lf 8707836070477622345764) (lf 96217938911371) (lf 96217938911371)) (lf 100617327796375) (lf 15369543845) (lf 100066027552796)) (node (lf 1302559) (lf 12953575609) (lf 1080995317913796782) (lf 2064508)) (node (lf 92919941079177) (lf 7449665551) (lf 16913400000) (lf 8855401025763917086774))) (node (node (node (lf 110512261111943) (lf 129752305074196) (lf 110512261111943) (lf 110512261111943)) (lf 3691421747) (lf 6510321693) (lf 3391869)) (node (node (lf 9731948680) (lf 135252279214136) (lf 9731948680) (lf 9731948680)) (lf 101717040857256) (lf 16577781927) (lf 98967321215016)) (node (lf 10773348927599370608644) (lf 127007083520135) (lf 7986896979) (lf 9298122869240100470812)) (node (lf 11745468587) (lf 64327403610133) (lf 3277077) (lf 138554572243056)))) (node (node (node (node (lf 80273610948740) (lf 7305793433487435923464) (lf 80273610948740) (lf 80273610948740)) (lf 1062952877763674252) (lf 65426781003799) (lf 3178801)) (node (node (lf 86321394720907) (lf 1359910) (lf 86321394720907) (lf 86321394720907)) (lf 103916265447589) (lf 23623114840) (lf 131951059927056)) (node (node (lf 117110136283269) (lf 129756868477016) (lf 117110136283269) (lf 117110136283269)) (lf 8389107741) (lf 16040943787) (lf 131953073193006)) (node (lf 127005875364007) (lf 128107668906183) (lf 1135041812513849524) (lf 7896071247040891846696))) (node (node (node (lf 13221798021) (lf 118756651761676) (lf 13221798021) (lf 13221798021)) (lf 855780147877691534) (lf 9076798002144061571270) (lf 3457359)) (node (node (lf 6346382602072256233604) (lf 1933420) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 65424767508503) (lf 7852564549) (lf 100065222246416)) (node (lf 819742003734659206) (lf 516151) (lf 139104127590573) (lf 138551351017536)) (node (lf 57728185999399) (lf 15906463941) (lf 1711436585126035516) (lf 7084369475098456277038))) (node (node (node (lf 10134610055) (lf 107761669537806) (lf 10134610055) (lf 10134610055)) (lf 3020234769) (lf 123159866671304) (lf 3211625)) (node (node (lf 783705509597364358) (lf 108862791794726) (lf 783705509597364358) (lf 783705509597364358)) (lf 9076626847213796245654) (lf 7986864231) (lf 1277980)) (node (lf 1288063580368977934) (lf 11953940565910847266820) (lf 131407344877742) (lf 6420223628153316507676)) (node (lf 128104447402121) (lf 1504262753647902734) (lf 138554573062336) (lf 116561118134336))) (node (node (node (lf 110512261177481) (lf 118757322850326) (lf 110512261177481) (lf 110512261177481)) (lf 12282388627) (lf 15101305045) (lf 3539325)) (node (node (lf 12013707411) (lf 8560181070686570725444) (lf 12013707411) (lf 12013707411)) (lf 1564861) (lf 132506789404873) (lf 123156577386536)) (node (lf 99517145063557) (lf 1035945575462789254) (lf 1108019665060905138) (lf 7084306415907579953182)) (node (lf 15772016811) (lf 119311307530437) (lf 3490077) (lf 82472499068936)))) (node (node (node (node (lf 2483200005) (lf 108860778528776) (lf 2483200005) (lf 2483200005)) (lf 7449468971) (lf 135804250415315) (lf 3391803)) (node (node (lf 10537246859) (lf 1507384) (lf 10537246859) (lf 10537246859)) (lf 134702591025301) (lf 1594336947366314084) (lf 86871082516496)) (node (node (lf 954862087049461892) (lf 129757942218856) (lf 954862087049461892) (lf 954862087049461892)) (lf 16980123837) (lf 68726792429613) (lf 105565196386356)) (node (lf 1035923583082487942) (lf 119310502109321) (lf 7986667575) (lf 116559507521576))) (node (node (node (lf 2617319431) (lf 8707836057283482812428) (lf 2617319431) (lf 2617319431)) (lf 1071961176664227982) (lf 9076798001593970114710) (lf 3359067)) (node (node (lf 2080497675) (lf 127557845188696) (lf 2080497675) (lf 2080497675)) (lf 101717107957911) (lf 16443580645) (lf 123154966773776)) (node (lf 963870386419851398) (lf 12953575607) (lf 1957999) (lf 131955623329876)) (node (lf 7046766629) (lf 14832672909) (lf 25636552766) (lf 8855337970971087274030))) (node (node (node (lf 13355901063) (lf 118756785979406) (lf 13355901063) (lf 13355901063)) (lf 7583670289) (lf 1810643) (lf 3482023)) (node (node (lf 1187857) (lf 134151559610406) (lf 1187857) (lf 1187857)) (lf 35737953558581) (lf 16040927463) (lf 100066161770526)) (node (lf 122056462221454) (lf 13490495621) (lf 7584211049) (lf 95667980976156)) (node (lf 128105521160329) (lf 16309199059) (lf 3350935) (lf 123159530176596))) (node (node (node (lf 900812294115631238) (lf 7305739397988488773654) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482805) (lf 1810645) (lf 3473791)) (node (node (lf 1220629) (lf 130855037943876) (lf 1220629) (lf 1220629)) (lf 1564843) (lf 132506789388457) (lf 100067101294636)) (node (lf 1026919682631073957) (lf 57729259987013) (lf 68727329300533) (lf 8855220868584682405918)) (node (lf 3020201997) (lf 134704470204565) (lf 3490079) (lf 91268592222216)))) (node (node (node (node (lf 10000343173) (lf 127552476479496) (lf 10000343173) (lf 10000343173)) (lf 61026049810447) (lf 135804250415303) (lf 3408193)) (node (node (lf 9731940485) (lf 118760409858116) (lf 9731940485) (lf 9731940485)) (lf 9002857885867424759972) (lf 1925351) (lf 6420241635954756255760)) (node (node (lf 10256777044238822162438) (lf 135255903092846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12684992669) (lf 16980484331) (lf 116560447045686)) (node (lf 2751782949) (lf 972888033719779464) (lf 135805928259798) (lf 7084333445201925619756))) (node (node (node (lf 4764852231) (lf 9076473702282449567758) (lf 4764852231) (lf 4764852231)) (lf 7583686701) (lf 53332287332425) (lf 3408225)) (node (node (lf 96216999387275) (lf 8560036937906308562980) (lf 96216999387275) (lf 96216999387275)) (lf 135802505339063) (lf 15906676933) (lf 92369446043676)) (node (lf 120956816359564) (lf 12819292319) (lf 909359) (lf 138552827412566)) (node (lf 7046897705) (lf 129755929673868) (lf 16980517057) (lf 105565196386356))) (node (node (node (lf 40134926016521) (lf 9076770939857856561166) (lf 40134926016521) (lf 40134926016521)) (lf 7583834129) (lf 1728715) (lf 3449251)) (node (node (lf 1140957193) (lf 9076689898154307928120) (lf 1140957193) (lf 1140957193)) (lf 101717107974313) (lf 16577847527) (lf 1294366)) (node (lf 1351717) (lf 1630279) (lf 16175177961) (lf 109961632350236)) (node (lf 1044936279962468488) (lf 16309182611) (lf 3547567) (lf 131955757547606))) (node (node (node (lf 9597722763) (lf 129752439291926) (lf 9597722763) (lf 9597722763)) (lf 64325255864341) (lf 1810589) (lf 86871082516496)) (node (node (lf 46732801187861) (lf 118760544075846) (lf 46732801187861) (lf 46732801187861)) (lf 4362575917) (lf 1080992019110461608) (lf 131952938975276)) (node (lf 10846928735012546469894) (lf 57729259986953) (lf 139104664576181) (lf 116558836432926)) (node (lf 130303739125925) (lf 9002984002601856041108) (lf 3260709) (lf 1114120))))))
set_option maxRecDepth 524288 in
private def p17381 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b2315c62b1441195e302817e8c931574281408f811e003a321c9791489190619f89f6837f06fc0d388be8c77138c0cb46398bce000231bc4db06dd045623381148c631334521461b88fe25a230cc34112b9185e32186408bab186c2ea45d38c76174a2f2c6570bc91836334860c8ba319a42e844538ce6114a0f2c65d03c9125e324849688a718dc229460d8c72114a1e9c63107a50bb630c82ec8ba3185c17641e58c1a0792000c5d10001174e2e980008bab17540004a138b6212f450944a3894614d252bc4e106d128262208a0894430114510496d867225b2065c051019525261878948936301544d8499180b226424b1c47d12c5295617c82f70595294e173831105d1084e05e800e841b0834179821294a30e341b64a4f809a0dc2521c1ab14852936270836c85a30e4420f82d092a70cf44a94a4b84ee045a524c3ad0781291e15a82fa948b137c2cf4a438436155c3264a4180460e5c5074a3f80e200140674a3d8586139c0ca413789ca04da4c9c059132528ee110818294730c7417d464b89d210a60298370884b10a4212460b8c16125c30d864a941b015c5064a3788ee0ff232dc04d06d9191e21f87388b33133c28385990c8e196a51ac01f00e9287e25c83f3143d1856339861505d9288e26d8a22946702b40894a318ad2167a517c4db07260db2201c01f00e10ffe1ff8457080528b626c84fe9457117c22e842e8c1f0be4117426583060994302c60f0c0928a6179822e850f0a4414382fa8a33141c28c4a0d89b60e3c5064a19856e0bea315ca190c55289e1db83b108c1288e25c8a22884b109423046638b62171a323c6630c8e125a512c4b90a01277601b84d313b9288e1c584fc943f00b450f4a2189aa06124d8c4dd1361287e1ca835c943b08640c14a1b8006130c1f8835c943318ec3044a1788ba0eea50ac21b0305284e29a84a30b1510d61c689ca886710cc22d8434934301644d04a1189860fc44e645e38c76178a507c04900e90b46272804d06dd0b3e16782f505a12836210836e825f001c001812e8cab000c09845e98caa17a2505c1d7073601da153c05306d90a8e15382f1054528262378a07890612524c5c059131504de20f8368826704dc0058132940b0b6c38c41bb8376281444481b9113128160de81c3110506ee40187f903761fd2501c02702e9044607681108b2711bc22384948b1f164c24e858e9403131c0be49ff80fe02ba4fec569098616324fdc54f0ac127e617789f7890a056a15cc2bf05720bea4fac33f0682066a4f9c33d059127c607681308a8f126424d854693df15a44b849ed81da045a2d2c56d04e9168e2d184a10b49256e4ad846093d304144f449eb867226624f4c47b0281279e242849493cb0f5c2b749e380fe03324f0c1e9001d277e496811093bb0ab40c249db86720d2232cc5ff0caa19624ecc26905f50f86079841907c1275e27189d58096065a4e9c1d1041119861f789cc8c231974308464d89da060c2a6864c8c1f198430749d18016003406649cf83ce08ba32fc66b0c67197c31949cd872e272e011835c9393135c27f46679306059a2ecc6670bb218fc24545ab88ca16aa4e3c9c71126067c44449c7836e06ac44049c5809201ca4e1c4e30949270641680db108126fe0768112937b11dc1a983bc93770cc405d814c9373160c2be84a4823319043218620822b122c1f3813880f30454003811880ef01e40018076936f00340058487019910b602b842c936b12344d9c5b9132b19c431e442d885a26524d8c2c1039a06621fac3f50891032e0418223019526be13882fa935b003409849ab81da04d24d4c1e7041118a631d86288bf7198c2fd49a789b60db2301c0ef05f5175e2eb8602933705ac00745f1933617c24d2c537046925161e485db0be918be4a2862e934714242a249a189d20db24cfc0f1025d2676076812e933719cc31e410b82160414007499983ce08d24cbc47707f526562728370932713a41b8499189d2066a4c7c3d50801179e32a85e68ca31974328498d88e20ef2313c6630c4d262e2748198931317b431f45db8bb618ba4c3c47f130b0c540a149838c5218ec30049818626259a2f7c47f0bdd25fe24083230285184e309865f0cd525f626f854492f7079c118450589b213f2281c503093214124bcc4a1094615124bbc499093615124bac5dd0cd925ce044851312cd25c626f85a092ab0c2c4aa496f8ce219922dac5390b6925b6189834892d70b4c11cc2f9047125a6054814292cf079c10746258c0a19843124965875a11824b1c3210a6616ca4b0c04f019925364a683448c3f187c2f6c6690bd9257e0b4831904112576064815a92b703cc0ac4959850a25424abc0f70ae20ff24aac46d0a2a16ba4a9c26912a3079c18c82fa929f11b409c494d9282187a4a5c143027e0c6c08b494988da16b24a3c4c306b9188e2fc854d8cc218122a5c54b093e1532069c0b312710346068800901a5177e2ef8622928b195c33b494381da003a4a0c6690ccd24fe02380cc927b187449dc6730be124e629c8937866a24d62dc8933829a24c633c85f78c8617da338c6730ce124be044820e8bc319c433b85e10bb6199431785af08a20f2a496c2e312570c441a4492983ce249e18c820a8bdf02b418f81428bbb17742f7492588ce0c0409c49238652052a490c3ab0775) (ReplayFast.packedGroup 6 0x4d2527c3a7149e0e720c9c04b032525660f3831912b208225b2c353077505c60b8820c96c7082c23dc28505f5042e23d810a96c307ac54e494d864a25325afc5df06892d76194814c96b70c7c056820e96b302cc0a64abd86362af25abc45f07750236236808c84230be41084a7584d229d25aac31b02812d4e18c817316a3079c10545418a82150c2524ae388e62b8a572c33315c927d602c89f48d47091c3514a6b81e229aa50ec03d14392ae61978ab896830c3c5a04aab808a2aaa576c46915d92d3e02489f095630c7c5584abd88f62af20bac02702e90a3619d89f681df0a340774a79805e29e2556c1d5155928060178a00932b2b9c4ca848c821705040a1807f02152d3619a85b695970c3c23685ed128204e456589489697061c4f94b0d88fe2c325a4c93b0ce2052c15785b6968f119c245410180f600540804b4589162d0e4ca85b6900f0cf44034ac7846208d403f8ac6968311b409d4b3f85ee0bbc295820e907b101c41e4b3d88fe050a4a2c3af076a11820a4c945029127d62748371090e15ae4fa815881df03bc2b5484d898208140bc434f8c4e17ec1a747eb809226aa3f4c7e9038206a442647e98fd206ac3f54631809e0352255c4ab070218c259dc01b0966058a343c68701fe19f2354c027001d0d36255834c840f009c10345e7896a1aa2103c4c1040e05e2258c4b10502179a59cc62302c52cde00180d4966b014406a4b3388da0c3c2d74b3193762a5649e83448c73016454a41018c720402354c55f09fd1a8626e84fe8d3f1a7c35186a1047e1ac2351c23b04921a8a34fc69f0d52095435341c9839213fa4e1c4e11345142628489c2965f13740cb4b2d86022cae194834483bb0e341c581dc965313a402c8a7e8a47146c29184a4964f062c2754b2592fe009411b4b0f824604a400749b98a4e11f41ea844306a62c3c1fc892113712c8e219843707aa113a590c1ed04692c7e2bf8585094904ae19f84870256056258ec4a10932164258dc3a7073e136c1b846358bb618d258cc33f024e055258bc467011a26242454b1588ce0234589c98909192c46059814d0be2123a587c4ef06ca0e72586c4c3128e0d74585c0a902892c2622f845d08612c1e0a68b058be2122a046c30b011a04ea581c18704652bee05880e4829f0cd40a7423789022bea119c23705ee08ca580c187059d2bfe19e818714ab29541184afd814625fa57dc323028104fe051813e8cd70f7407a45bb866a165c2dd43eb87d619aa57cc3350b71178629c85e115ad2bde2608178959703dc56545bb823a16ec0a7c931029d269605889a482ef13040bb4af5830e08c2579c4c5098216ca578c0a3130d18ce3388ad6850715e414143eb8c660faa577c18d13e51476292851d09492bb618485790b592bae170834895d311c424a4091813a0242573c33515ad2b9629d85b8812302440074ae3814a14cc5644ae188ba0f0256fc4bf06b92b7622f83c095b70294074428386120a0c2d64ad5863e2b5256cc0a507812b5e29c85b895ab11d45584ad384122b46260817a959f0c3c23685130b5d2b360b48acd0b62082a566c169053d0286050897e959715c41504ac992d60f02563c051001d2b1602380d4956707445594ac38a562b06052820e956f0d0455b4933866a24cc2db4abf89ca0da23efc53f0b71184e2cb87de8507184c14143cb8b7218bc1e54abd821a050255dc33904692ae62cb85b6956f03144fb4ab5818a08d20cac4dd03292ace0108074956302840a14aaf866e0b744954873823616541664807830e08ba3f9c47513091fc623a81428087015c1b5403980721fcc02280430fe11fce01c880700821fca01cc035006e00e4439467f8d0a02ec33f4aad897622fe010817887270e4c45f4033806603740304943809e250a555c4d5030528e62c8858b04d228e2554c053149918ee028863a9547131c55141d38056074a1a7c4b3069d2a9e243815a954b12ec4e4456b8ad609d253fc4c7005e29fa14dc02b098a0a6c0bd450f8a1e07c2551c02f06b9179e2f38164928f00b44a34a8183922a0250ac4d11429074e0e984bb15430a4c0bd4a9f84fa12c40b24a9d8756144254dc26905992a6626d82a68bcf179c0804a97833a140a54ac4e9032d059e13b816682eb0a3c0ba4a93809601d2548c4c502f52a3e134833d05992a3618c8966951702941df4a89897605e2543c33912592a1623783fb1507116c24a4203808a135450a4175840605d2518c4d714612a0626e84bb14ff06640cb817b12a605e253ec4c702f529ee189834905ee083a53cc4c702f1292e0248070945f00840ba45ff809a28ba2f3c5e70bfd193e18d83c388fe05021a6c64f0c4e0d321a7c01b069e05941f18a4a877f0efc22c83c294ef14ac2b0419b89c6066a31dc22b0c7529d619f82cc8c1b122c306863e94e7139c0cb4a7183de1292537c977139129b625a84fe94d70adc09a4a6989c20dc2533c4710775041e08380f494cb073c03a4a6385de0b4a530c4d90a01297e18a814094bb0cec0aa4a5b84d603d2518c55d09f9230e26c8a30917b09bc07a41bf837e230c0d588bc94b311fc09f4a4388ee28861fd845f077925ae22e849492d312140ab494787ee251a4aec04d06d522fe02686368ce70eb40434669867a25aa304c2f905a5174e2e986088cbb11741de44ed8956)) (q (ReplayFast.packedGroup 6 0xdbe210836e95970c2c09d42cd85de0b3230fc61f027522661f98898925f2b2c5a082f9125d0dbe02b836e93cb002400180ae905318fc246481993ca2102409c8ed102620644144c5588be11641fe4c53863a16ca5a1cb43091931460cf81b51011313e24085b2989b0cac4da4b6f85f209a45b7410787b2041a2c0c26d0b0123c61c288f0971b14a45f5490b971a05022d0c5a1086d23f6180813a91db23b447e8379121520661bb881891db0dfc1c288ec89db2a8c1df434d869a13b20e1c8ad03861ffa625c4b709760a7a624c4b906b92ef618e8bbc85ff0c0417f8752988f0cdc19c899085170c641454c45863a2c7c2d94c4386362df45c682a0813f027c007410784d6041a620c4c1117d279606e87fe8b0316044f24c3f821e01c23b1c46508ce118c3b14c3d80de039a47fc8ff121a0dfc40e44cb916e132c4524c3b803e0a923aac30105fe0c0c3aa4b0585de0a7206cc841105a03643ff493d960a052a23dc32912790a3e147847a98731cf421d873881bf20b406f87fe986f0be417982a4986b2df417d4895809a039a10ec21d04322252619c0a3167930c6194848d0be205323e6c7cf087e1f32372c24d04761b9221ec73d087a1cca617c2590dc92d9e0048b66934b19c449d81e7067a26920bbca7902ee280c1df4c2d92de16ba615c26703c50ad617d82b5045d30a60278130984f13040be450f808e143c0664bcf800a2f3a5c4c005000603325c3cbf9175921ce01080708c17121c5c445d1867a21ca0c0c60b03010c1622e8b8683c7078c18285d0973b14ac5ad4b4b867a061c19a8b4b173a0b2a612c1c50411307e0b58c1e8b230c8417d44c389861642611c00d0016033a4fec99713fa0ff2610c47708c20ec42004c1f8156082260ec3210a662fdc4b14935830e0cf449a4c1b830e306619e897a97430cac5d04c1787be15ba60ac67b0b71304e13982fa95d70cdc5754c118bda11aa607c46b12ea2bb233dc30f0cea19ec5afc22716bd253e0b580ab041909ee33285eb060e253c13d8948981b0ce45754c0b8ad22c742d045d3808a174c5554bff97fe201a604c0b317d12ffe17c8b4a8307134c0c14227861e2ffa041c2270105300e2608c02858f0b1c1174c0784de0bea602c1e712ce082c01384bb02f5300e010817a90e724ec338887305f22692600cbdb08be26f25ffc5ed1282253c13fc27f129111ae183846b01fe04e2141c46d01fe0a0a192c325068925ce187846d0bda25044b949a5866a26924b9cb4112e616ba5fec32f15ad2fee2f6813894fb00bc53e4bf9800e002c0384bf7841e082c0138a908fbb2f142e647c98f92165c3ee4bc3978618725fac32b15ad2fce4f18053008e0e825f8c00302252fbe11a823100a2278a5f6c33502952fae18e858708f216ca5f4c33502992f9e1a08be692570d044954be7827a03240248154898b1314010829c97cb04bc4e249db8622276a5f1c1ed012e19ca5f0c4bb096e0a8a49fc231046607b449f4bdf8a6e02c41194bdd88860f545edc353132d2e865d085b8898b0a74262817897b3130429a4bd7831608ca5eac22313e52f4e1ea844308ee0d4c1fc4bd1893e14d2196c671065a14dc57c432d865a24ec338814d056202c430a81e104691fd60938121001d06660cc8055045d0ac61978b4d0562052a0ccc235045e138c0cc41a590061fdc0d287f4979f000c067450f800a01c2041c0830a1d2f360dc801d001202ba585c47f06362c2a5e5c3d5077210025e4c3dd08c121ce19a893b0ce221ca262c29d098a0a820f8c1f105f52f1e00f8112978b11f429385b2978719c45a64bc1808e01c25dfc33b02b5226623b83ba835f06bc3fc888d0362226230fc61f06892ef62408237052e16ca5ddc4ef0ac12ee6023804b045d0a2e17c828b04152ece18c828517652e762ca811b17392ede187894e97370cd45cd8af88c670cbc3194935866a24d25dac2690591177604485dc976707fc17d4bb1833e1fd25d7c159009e056a09ec0710372007c09e41b9803a01c208ec335157204745cd41a1834206e40d6888083431fdc0d087f4835f2ebc0d781ad10052ebe44981c30fed0a2614482fa947f011c51f45dd8bba2d025d6c049026924d60f3822f12f602c429b89349757063c1184a73809629ca5d4c235045e138c5a9c04b0331066e025819a8cb3007c15143e787ce16b20abc52516a504a609481568af719642bd4ba7860616b22d3c5951699137e26f85a684230c64108829c974b05a41064ba38a560832566c31d15992e865af867a973f262c2194b9d969a2e6e498814a90e72d34439814a8cdf0cac33749a595f226940a64b9992ea2d02570c45515c12e5e0f582fa972b14dc2b0466f8cca19bc5a4cb4916bd2e4e1358950972311b41878b9102712e0e0648b82961704245854b9192ea25225c7c15b00fe2da20cbc2cd00aa065a5c6c1030212003a5b2c47716c92e2e1a983be927b24f40a64b89961e05625c3c3ad16d128ce0128a32970b0d545274b83818e003a5c0c15912b604d25bfc26d0add2df6135800e96f711dc1a98b5707f12de610382a496ef293c001802306e20e925b7c23116de08d20f8c3ab075a07c25bac029074d2a260138a8896e7009c4ff4b7180a60e8a5b7c05103312db613682fa96c70c645b14b6b82e608325b4c15902b6013c0674b67801a) (ReplayFast.packedGroup 6 0x84e060821299bb0d045c181549633030458c4cd188ca122a653c33b19a2297a31ac635079d2e662418ca696f7102c5a647378552168c2cb88b48bbb0d4c2ee857116f61cdc2898b99137916be2b885af0a262dea66dc53907950526059814899330c0c5954ba7862227623bbc0b501661dda009c2b300252e460fe828e96f32fac2c38b788d53079c178826f04161aa44b34a05940a1bc2336ccd508a232622eec4771722252407b866d0bba28824a6c51f09491f96181894d174d1f5e38c82d70e5918de02986368f831f043eb85790fc933662428cd78fea056266ac33310ef14fc4da44078816101c43b423985ea08e243dc0c5046521e643b887b080e21e20bfc219007a05fa2bdc2810af6059256ec45715b91e7607181b8838f071c3ce450b897a142c2524cd3997205e25cac5131729334622a81589117222c5654ccf863630ca666c3e108c1329e1ea84410861313e1a0859082db05b45a84a07888a281a0efc1df0042076a60ac26f0cd52a0602c8a80980f005c07584b095270c8c6274a91852a2a424ccc007000604d23cec0211525029e19e81e7045e0634053899912a6329c29b8c07100e0bec18986bf0f3a1ba4373832b1829332e1068cc994fa0efa663cc7b1109329e19e82f104de09c40488ca6980f0cf40f3822f031a0c846638c070121331e190833d03ce26bc6534caf8a4e319a5e5c47f195d291e23c8bca80330064523481586fa2052163c2f5058d31a60258c68996f00dc65b48a9839622a22c1c47d0b05323625d8c8c96c314845b04b81975e2e0215ac33d0569242e18d890a96df0bd45b7456f84e215ba3c6c5570f190a6e14d820c998b11943ce4b9d83ce2e72648cc9109152b06190853315812e8e0528ba295932b245954cc3852e0b92660c3ef07c132fe19e82d2843b08744204cad89062ba25efc48502b12b2630e893b0ce2227a415c1fb03f220aa460c465174d227e5f48bdf15f1224e1cf81d70739222624088c0842f19c430a82170b71202e1f78a268e831d040da819f101506c6656889e834b11c456441a38362069444981a311110a0e1338282911707ec0fb888a814f0cf40f38235063e0bec137827116720254053800e997b136c2144509846a14241174cbb8a661712407c815101d2a565c1823482972a540a54aef84d22bba5adc53316b52a760f78a9c8fe30d0406281548be330242f8848c82830c5423a87f119760502070c08901c132ee63589430519176623185d915d92ce60f38b38994f079c4cc8b39845e259c653820892af17b44a08bb712ae16b20c2c32b1689004e00981a3006e2ce40c24cb983fe081417d4cb7835228524a1c07f004a250a5e5c58717962faa65aca7918820efa659c05306d532c6231848a82032edc0808b40995f0d5c05483bc884f10ac213894494a301345284c8d80423232656ccad0ffa0dd43fd4cad87060df444d4c9788ca325a1f5c46907d532ae2ef832585ae0c92654c4dd039e2d4a4cdc1cb1525187e236861e8f6f008c03a46ef8a7e1eda376c4d90b3d0bce1808467162604ea14ec20f041601fc4cd409f85f20bcc14e409b8126027a047c09b011d1bae37586ef08761bb2653c4c10a11195600386549007329c40181a91125329e0e081ab0fed24c63ef89311375329620888a4993b22c464e88a2994714cc5f5411988ce122c08c8c9e994303141a08998956b0d0455a4c87890e321a64fc30118fd31c624485cc91970cdc4654a9b866631c24bdc33912f5232e16e8a9a837f06fc0d981b7033e232a64ec3c71081326e0d9888499330ccc29f80b50795325e2ec85ae992b02941de4c5198a22212643c0c5190d30b66168af899270c2c0fd813a992304641a248c18646051209fc47f027d20161bc88028e8323040d48804859309a416e8337059106860d08740991f18fc4a08aec991b07540bd4c8b91aa0f1c4254c89890610ba553c86b10dd273e19d8aa691df0ce44e7456b895a15aa41bc1f7106d23b6476837d070e0e0c477481586ea0dec40a46678036199a40dc3811035227e44f88a506f22002643c34102b5321629c88b0990711c44f3497592ea2eda640c34102b131fe195834492eb25d45994c7d8ae203dc5c84b9981122dd65cc8b32948f0fa41a84a35803a2dd215dc2bb148d22a60258a3490e331f4455486b90e221ac20588a890e31024203887098fb22b41bd88a298f706dc0d988e098f30e344ae4c77814a29e2550c02b154127760d689dc98eb0084026807498e7139c2cf4881971e037a3dbc5390f6d20ce21080428c9b12642cf41818436141c0c0462389aa067c50e8623167515ae0fc8162837b00f40d58219037913360fc883285830b042b541bd899a19320d8c1a5037a06c444042c785f20b1a638c53b136931be0598c3098db17b44a08617022b04544a44c6b890a0cec0ac46678966199a634c1c703711816302826098cf028c1df488d808e01ca3fcc27d11f11d06441888d03461fe239bc45f08b20fe2398c7370e8210fc3984b43865e2d0a632c47707f1199e333835097e3002c5f84c63814a08324c1c98306a1318619d860a98bf119c34a4c5d89b60da254ec51f1539160e29685830b650fae576857907d5316e183813898b3014459747df86661f7a60bc273182d315e00988848f5f0cbc3d7461f8602187a4d9c9b30915))) (q (q (ReplayFast.packedGroup 6 0x10bc1f1819d103207440a4845508ba106c45a852b11320eec508888510c222bc45984ad002e15ea0a4c0db1382206400e844300e6002c02689c514160f541a382e1086e17bc53b89df13de3082077c06d0222110c0f9814901a221044e088190eee282c0e581d1003a22b40398559009a22bc1dc80ee829301b4088844301b60d1c24389cf02b22e3c5e789c501bd044606d8347062604445e780d11846121c5d78b8f13c2274c06f4111891201b422781f31032072c0e88391072e03be420888f110a228c311889c80db03bc1ea80db00da17bc1a382e305c2052427d84a901a2270451a852b14ee2f4c5ed8b6513de0444584414981de036c03685ef068e10bc1ea85bf068e0b8c40c852b08ee253c039800b009201344ef89fd086503be06d806d0b7e036c171870a80db05241ea80db068e0b84189842b095203444e0881900ce01b40eb8bd306a62f6c33980ef09e62e5c2a48603040210fe35788408857036c1a3842b085f2f3c0688487175e2e3c03980de885705241ea85ef01b60d1c17089c1103202ac0eb80730016012402689df086621c451b89ef0dde22c20a4c0db068e10fc25480d101b60d1c17185ef087e12a424485c500f20b84189881900ce01b40e8854b12c619cc23e85331816082c17c866b023632741ee842b08c210bc1d4835f02921b7a254c313090e273c0ac8123110201b40e88d07161e01fc104443f887e22aa0dec8b3115a223c42084a903791c2e2c788b30d771c6468187468d6b22dc0d588908d5f1a5c3bb41158be624ec2f689410c7a04520d6c8970ffe06b444746978d2e245c2ab891a8d2f15542ac8918887f122421f824b0e6110fe386843f0e151796609852087930e1c1c0881082af0c3c35a40db81b612240ab869718e1055e35785e501b6122463881570b92258c2bf854116c212941e484ef14ed0f2624487cd07911ad633a8c6d0cf11abe2f2868b0bca2d22356c39d00460e9234ec45716ad17962f286908d2b04bc4df45e58bca1a5406d84890d2f2e342e445898b12319234ac5e501b6328c2e745f584be091c12c87868bcb036c2f284670bea31c42958a8d01122c4c47e45f58bca119c24682470c7e17b447e808901b61f5c2958ba5185d17962f7869701b617bc6388a950cda1d5a1e4c44f1155038623e8c4481b703842fa84890bca1a542fa80db01c20f2435d469581b617bc34a45f58bde036c34e86950bea317c246469d8d5a036e07080db0d3a1abc233848d0c7e17b435a8c5a81b71a7406d86af08ce123431f85ed0f9d1abe2f780db0eb91a763df80db81c217bc453869d08ce1abc06d848d0c7e17b449286b581ee2f7206dc46701b6123431f85ed08d61dfa357c46701b61dea34ec6970e9a33dc12f89b90ed11a5e665874c8bcb26e42e643c997a631f45ee40e181c21acc2f780e118be0f24618848d016218f4322893b0bbe248c08d86ad05fa0c9459586af05aa0b6c05d869d17fe1aaa1e4c0e10d2e0f242f780e10bc917d631f85ed08d61ad22f2cc5f091a19142ef832502561a221e4c6ad01c317bc07083c90eba119c2f843c981c2229c3be40e18bde34441948b111a260c8467c83290ebe31bc0598b5908a2097c2fa82470ed217942ed8757079234241be80e09a2733e467bccf70ed5344645386de99f3119c06d4ccb98de313e23187608f9f11ac3e74b498cda1ed2453c12b1691173e24485ce9143079c627489b8be624ec30e8cf8900b02ac4a78cca8ff71fec44d83771009226e45383850ff91fee44d88a106fe1fea687c3db0a410a0e16b82828ce719cc04c800e8d0f1a1c34642118a3a12940b982108af715942bd4553903e208c2a988209693087c17288968faf097c12387bc843f1f5c391412d825a049400741e5865618f45a4864480fb087c03e81e49a1b14dc4d9453184d20b4a290c5310a421292339c673001d13ce1b284f307391ebe19583330f5d31961ac8c648ce727843394d0b803e2222192c2fd0649342629489669a0f0bdc5d789e09a0b121c1a0815b02b2048c5c14d038af21ce2680c1e712da0b8460e41178016000c08b4cff987222aa65fc18f197d33f61a98447073d33ee0c68668989b313411745e984a61c0208fcb610949000608f85e9000132ae17e8caa95eb0cf457a47c78c261f1a67cc303044e2caa67bc46518dd04ee183813a894712742514cf586ae0efa497ccf50a3102a60548986892f17b449741e583ca125a67ac651092d286619c831303ce28644b64a95868214ac18c81e702ae2a345b680ab0a822e4c54a49e983ae01da085c0c90215186e4c3861b13d2025c3fa8cdc99e725045674c5586a6113462a4cf18bba10f22d7c5af0b590bce23285f081b70bcc06d8c3099df25cc31f45a78ce2169a676c33f19b201fc4fb4ceb8a3a1aa2626c0f1189933a617582ce972b119464b8b951365313602a813484f714e462641e384f6078a158c335127619c41588614969709a416f8b4a992711b42f5866519262cca5adc1e716b5339e2f98675169a2fb42ca811b1195288623b809b06b62882672c21302b533861ed8b7e94b70cec2438a5b139d337e2438b0f02b92c361918ce1161a337c44440a9812e02a40074ce3896e12d454947e585ae1f92670c02d128e2b7c5494cdf87722a4a52dc94302b118be1ee81230206296a1e7c62f079d) (ReplayFast.packedGroup 6 0x3a20f5c58717d60f544a2898e83d30304109809b19e9057604d80e8814326a40f480a1068631c2050c443171a02844ac83270a5202745c6831d014a11f44b18ba315862a2c10c8ba515c20a6c2bf828b052a0f0417b81eb06ba084422f815d09de30e4305444384761c020f4c9a9135a1d1c1a1848903d2172c0528319064e12242958ac3174a0efc570809d01ca03a417b8d070182056407680f300ea29045ed83990886090437541e9935226b41a1848903d2172a305cd0d14ed07a618c852b1586027417b81e90c1526b64d48ccf135a08ec3a949ad88ce0c9c43b49a98e22267e336869092fb00744ff47dd863a161c3ee495988ce313a497c507125d255e052852b19922e8a493c47f1561249619f8cd692470f2440e481f85e2298a1e4c3c90f3918c602789ad0c610dee40f88ff06f6205a48bc005166d18160358065001d164622e8158853f0c84052853312ce258c5d18ac305f20bdc0f48a8b005e16445488a7d053e03a40728aa300ca03522c8c321158607a4052853312ce03a4072806301a905c630289ce82bb16440ae81e9161d057607a821302b9027604e8170853f0c842c38beb19720a7a354c6a906d9243605f8b2091fb2f0c64f48f39792026a453c09b01f5225619f8b1902aa2254072489994de26c443d48958242026a307c58717a507be0f7897c81f70efc1e0835b075a003a000c0fb0001038629680e08c130cf430443238c1e0b4a015c32309022bcc01542f585ea1f2617c826d0a111abe2d187c91169169e2d386ae910333cc33a45b3866a16ca42ec5391859203e2cb87228d830c3c18686c0900f01fc06a43cb8d1a094c37d42e781620f2a124c24905ce1caa124c249047e1be23f8c7250b2e1cfa3e7c40f0e791b1635f82db0d891f36187895685b30b6439147798ef20da23dfc4dd0465023e18d8b550206023c0a147a384aa097c34147a181a61b7a3cfc8ad0ab222ba3cec8f3121a0e0c40f478786da0a9c44a46a385d61a8c174477d8e7a1dee27987228ef332cc354476d902623b4407474d8d921c9c07f87168d5313844d082328d3f0e9c26d839e8d0b281439645258a4a1c243eb86848a4b0924125868a820303ac080431f85aa326204ac33f063e079c04a451d8a6e2bfa14cc2990d3d036e12b87a4812b02544d785250a3a15045d5409583ce0cfc18f8967012a036c17d822f01921aa20ccc0c503321fc239bcb2513da08da398c6710fbe1ed2164c59b04460b22386c06f01d11c2e24485c48ddf150c5eb46d58a6e2c0a357c67112762fb444f811b173d1a8e19e89d88ce702fc061800e8c13061c30488068caf007403a464797fa1db2297cb9316c614bc4ac8b6d0122030c2844623866630aa302c0bd18c110ae1cd842a843314945b5416b82d6086210dc8b10436223a2d9c3330da91696323873285c30c745bc42bb8982334a14cc2e101ae0aea144c2990511168621d8cb08b370cdc5d3457b867e3362279c4050e6d12c61908d08895f01b439e44a9808e1e7200cc4af0031052e194814a830313440c04017802e12c224bc3210a5216ca221c30317290b9e11d86fe84eb0c6413a42e185c21ecc12b879e85c3092c11e87a28577097c35182530f410ae6482891906ee23da015c17d0056009c44442b5803a342a14ec5870801036e0f380da84eb250413a428f912206a44004275959e125a036c06d0d21004e269801284e30d5c1d040b5816a02cc3bc4261888613fa104c9e10411082e19b89ae81b7063413882fa80db036c03681e70626122415c8981041609844b6812b155e0b846028a7d053a2fcc1a382b484c3036c03684890572260405581e70626082c19c896d1a0a09d41478260853b23bc634881884eb0ae44c081e706722fbc0558313041617144bb8b6302f6071447789d104ea1642130c55112da0ce40f3821506260d0c0f982e7033a12a44e882fb0576169445a84f3038a25ec2ad829d10da223c01882610566195a279c1e713522d442ad8bee8953079c18989eb11de156c0e2820a84eb0ce40f3831305ce09d44bc897b17de309215dc04f133d0ae62958cba856b25b40f383130572286415a82bb16462aa44bd427184e2063c67541a7831a23ba036c06d01b6069c0688487067628fc440444386ca136421941a781b6110c03681a6868f115450b41a79382206400e84ab111e069c44b8347095112ae02580708953067c0d58885115a12ec5c8817a888701b4378429b8a660a6c4b1443f81ba2172217c3a5073e12e44e4442b8ffe06a444742ab87b6251210cc33b02560b9c1a441bd8aae22c20cdc49d09321682036c06d043210ac06d831306920bdc15580db06260d2419d80d1103213ec2df855106e60cdc2958a77033606f42218b6506a613cc1d5854e837b163c0de442b81b60c4c036834906760bdc17a84890b8a2b342a580d1103214cc1058c8d087d0aae0b4852b124d086625480db00da0c4c1a4833b08561544068819d03e610bc19b8343112e21044368219111e311c0cd8c9c84330864155860502fd12a606d806d06260d2419d833717ca10be06d806d06260d2419d80d1103110ae068854b108222c429c8776808321b4447889d115a22c445580410955106e2ce82ce8403008c00f83fa82931194233876a8223166c25240ef824a3052036c0db01de01b40888443068e)) (q (ReplayFast.packedGroup 6 0x7040658ccf0312169421c848904ee16642e685c506220ce454380e1038e262c35082250d5a0e94486804b069a30d20e3c2770b3212242e68a8700221b7c21c8c390b4e17ac37883390622171438085a505ba29bc1308231046604bc34a82f9016205e449c82a50d9a16c4233888a831312240c481c1955e17320c4c1890381067e44886b5051e067c55688868383122413b85990b9a168c54388b50ef61e643d482510f8d062624485cd0b8a038413b8599155e2a1c00884890312113c28182c9116e0b740e081b71002071c443418981c211f406582770b322abc5438ccf002209c45378a2d0d4213fc119836501620ca40c4839b0732038c51583bc831303a4544818908ce118c628875086530ca4245863d0ce222ac215818a84e3032c13b859901c22abc5438339062200441a1890d069e0be41358b6f157618141b280c304e22df21a7c2770b32004406580e106862a741a7840d094a2c7c6708595089202c4499444981ce2d4c119440d86860d3c1b282fb069a08cc27580b10b2a24ca1a7c77f196218f4338818b05ba262c17d834d844632721a1c537044a0b743cb8cb10c7a19c457c818a844b08ac1128ba901cd0b764e388bf10050b263cb8cb10c7a19c42d3818a81c3126424d80e0856724842a2429d97a60a5c5ee426593a230a20ccc25d049e1eb20c4c335160d032e24485cd04ee16640c4867f150e09dc2cc833900220664065822b17de261a0ccc01113a22c2c5e084890b8a09dc2cc833913b6261c11b8bbd13c60ee4103828700a6020c628888f0ffe221445888a3113a32dc1bc834f0c0d062e323877283132abc24485c504ee166433f8b0b17c606641198a9d04ca0b8c0c4818b163e310a132c98b1939066629b80110dbe1a4457c86790bee30220b7cabb04660644538415b97f618fa0a9c8130eda23b440a881a826b008461d40c9846608bc26b8a70818f01c4439865880db05bc32c4011933e12240088aaf007d00464cf8489002200fe3ee85c88023267c55e8477007e09dc2cc8a9500da10141a085bf150e168c45a8135018a031c064801102b610f43bc8077114a1044206886f02a60b745c0822307520a3c662860c82b70d4c58d8bcd187e290a008c2770b32267c01f85bf150e0d0409a80c5157a2a540368405091211340088bcd170e16444de4011807e01b42028489089a10e413b8599133e16fc5438341026a032406380c5157a2a5400889ff1706037c5c5810718be157c16e848b044618f44018671033100464cf806d080a12242268353007e0dcc13b85990682168c2c08551002226640ac83470abe148c1d084c91326200c456834d113904d603684050b4622d455e847704ee166401f8a950682056c0aa845b08ba266409a80e700921fac03a835317b62d9420084390a2615c41328b4709161194279875a84cb18fc4a085ab0fe104d62028b6713322af45c380af01b21a4202ac31d0a4e2f1423e85850afe150454e856109e2311201fc4890b9a09dc2cc8a8704ee1664244803f00aa0b241a0813508ee041c5c1810f06b6056422d829d0b89066655c8698826b01b42028c390912112413b859900aa032401f85a310de22d420888a5132629a465e86b5112222ec45b82b30f19015652e803f84ee166409a831100da101413b85990682122402a892d199e230455785c5133218bc01f858717d62bdc15287eb01cd00fe13b8599068201b42028aaf0c5e2664496819913b622642708489089230e44df88a50996210c01f8265044a0f1c45d4265916e0d0449680d706220d0c10a887b11221ad44bb826502f215641528a1311710b761888c350b36266209ac0c902a601b4202834109122abc4d58135133e171423b85870886256a02ac2770b322a1c188806d080a09dc2cc83410912267c55e892b05ba2efc52e845b0b8a168c4cc8b67170e161c5f58ca30b0602bc57b8b7f0a12036417c82a5135601541198a6f10061a024cfc06d080a2626244844919fd24ae13b892b0b3118be17c8c4c80db1cf413b85990c5e321c0368311028619fa317c2770b3218bc63880c50912172418e8527178a16142bf8541153a08cc2b084dd163d13860628341132621ec117897912ee138453848c1818a0d040f38319194202945b68b388c5f09dc2cc873d00da18bc33fc6910e022c54367462f868218bc5858b8317c6337a05ac0b50cfd1f6e3ed840509161d1c14a86ce8fb711943a3405b826e016a3dcc9310dbd1ec657886ce8be317c4348408b861e2c1c49e848b1312022a08ac30f02291d2e23284630fb516660f280a10dbd15ce07480e5008e01d228bc0e5158a03a2194c46708c61d2a0f2c9310e210406194830308ca334464b8185136618fc0f28517128216642b988c0811700ec080813880030c2c565808b02720054000471d88ce26520fec1ff03fa0efa050c0a10e2107464ab8ba303a22b6a050c0a10e311bae5e7888c8c1706fc51781ae83bf076c0ef8c2689db13b431f459789ea2e12276c4770bda25045db8b4112922ccc07b80890ae2144c1e0844388be11dc62a84008143028414d899f08861b3a23fc5970eb1110e5788ccf0eb9050e23f8a5f14b6050a193cab90e390a6e199853f08ce26d214ac43919e1028605087188517029429584ed174508663dc84f30f610286050871083d711f40f5421180d2) (ReplayFast.packedGroup 6 0xb9e31e867105ba2ae439142dd82020b9c2f480970612119408080a1091a18fc4a085ad0e5a340c16e82f185e61b7a04bc0970e8d0b9e0508b9d02090b7618a861a820b1c2c04bc0a102022d6c2f480970b7e1cb204bc74505ba025c39681430ef9025e050848118e20b7452f8143130e2c9404b87f519ba04144c442dd8f42040616e869115e2040216ecafd0d21085e294849703ce306c5fb40a181421c420f1c9a70ac1028633680a082e313cc2d188b508fe0d0c3e240a183ca028416e8217068a09dc0b881d105ce0ccc36787df03c61c02173c21703ca028416e8345031209dc0b885bf03a21cfc38187df025619d4311872482e3079416e821705e20d143ef86750cf217b430b817101420624199845108ce1b2c36689cf0a760b9a0b8c1e50142122c21c82ff0276316c04480f7038e30040b8843c85ff0bfc36643458666317c43b429b8da211ac39d421783ca028416e829b0d9e119c10b848c85e30d140f280a10fbe0bc433a434585ba1b3a14dc29b0d91085e17e83330c7a18fc32285ed0bbe316c10b834485bb19b416e846519a90b7616e8af10d210b761a7834d15fa17bc16e434d895e0d321a7c1e5053e1a421a6c68304761a2a0f2c1e50dbd0d0e21d819e865b1e8c347832984a61bfa18ec6f9162e1b22188c52307810c36024813085e3304439c42cd85e20b320aac36b0086014c0aa42e18a662a2a14fc29f031300ac0c48af105c212242d485ca85ff2a6c361418985c216a40c442e18e8e0bfc18b802b0ef60b843a242ff805631c2170caeb018a1bc41228710818b031444a402b853e00ac57885bf05c206260c482fe83c719d433881e285ff101424486cf0e7213b43ed42e1805616fc3a3429f80021c62015c00100561c620c8c9350449052617086d880571cb424485c905fe000420284890a4e0a7c3808149014632bc549802b11120fd41fb8c390321052617f829f0e02149c18686cf0ef6119c17e84050dbe05242f5863d08d62b2c245873901122e2c21e430d8e221ee417fc40505fe031444a877c85ff0bfc388870104761cb217fc001080a0294295880501ca2b8459f821302b204843be41d1814a14ac0e88a7a829305242e882d502dd0b86498870885bb1c0c11d872e842f09e410b40b9860e18fc5af8644816f0f1405c80b708a61754207856707a50a8616a82a0842f0ccc10b42c98932126c4fd42258a562e8c11280a51519055e2348156821b11b4086429d833a182a07dc47701f50a3e23b88a684e30cf452a42618aa214920e3c003038d094621c83c8844b255c0bb41eb8b4a1d0a0a1c3150285071e0038a20838326844e3419f860e118c07f815a832306440fd84cc832320dc463415b82b6122a0c5c4bd0b19062664785a082df0cac64841578af22bb432f83ec829324ec3388b7b17d904e644d89ba825f07e4471411d8932165a08ac6330cc9043e53885108187021c061410d861e17b44a083e70271022e12c805584a61e0201fc3ef128900ee12a82510d35000601d8001063209dc2cc81e71586015401f85ce80ab000413b85990076079c560403f800209dc2cc803b0632079c5618001007609dc2cc870b13b60ce418c81e70a5d00ee00082770b32254c000877b095d0046407873c8003000421c803f0912015401d8abd002210f43a385dd0d9d004601f8001087201540088abd0e5a0bfc0454011891200fc02a803b000210e400886df0e8e1c04232830d011610f439e85af023a250467387228117122401d874708ca11dc1ea882912821f342d686cf0ae204341fe40558002022c01f8055020312242e4408b807e000402a874b00221b7c13b85990be22bc439c87470d9e0454360815717da2fa45a68af9023602c42ca85371576232c24681e10e460ac431e40558b4a09dc2cc831d178a149c070857f0a822a745dd8b1e8003043c244803f000200ec1f18277157a052419a874701161b3a01dc5bf0fb9000602a800100221d2c36f833513662d1449e8b07078a1f3c3064001880a015400886df00021cb439c874702021c02000c0110dbe0004578833516221a42000c0550292004413b85990dbe122c31f85ed0c7a19c449d8339080a2fb45f48b4d023600ec2ca88cb00020cb4367830b0e010006363871f00021bda02ac03f063a2f1413b85990afe03842a08a9d163e149c24480550ac213bc26e844f033e1bc2087c0110dbd041e19e818d0a61032e0c78530817f0954369403f8912070424485cd031209dc2cc80cb010e004424480bf0266041c061843d007d02fe13b85990196276c5438339031212241ea812f053a10e437885030b120b742e281c7050e22a411180e6810f07b405f83ad0126021a061c60501ce03a4061809a807f04cc083803f0b8a168c1888339150e276c5f585830b02147c252818b021e0a1c0f6800f02de064426b82dd0ef61e620c5c5870266041c221818b137a11341ff877b105e29e43d481f7110d062e5f582e10136030c3e4412f84ee1664244812f150e1732097c2770b3212240c480cb002200fc2e283110672276c2c1860f0a0604bc08381c7021e0a1c0f6800f0186039c45482dd091e18f449d8671113e062a0e3c60f0b0e11dc523898f06b629e461b80e9177201d2097c60f025e283c0e3899d0186039a0e3c58707aa07ac20e8a3682df030c0b741898912)))) (q (q (q (ReplayFast.packedGroup 6 0x2a2417ec3a10ff61cca0a9c1530e650836106809685e7120c04b42f1956e025a176c07100ee01341ce41298f861f9c2bc87d88183121c060812885cf0be45ea42dd8c261f2a16dc02901d108be24e864c83df08bc0f782328573170c04b42b598f6220a05cc0970b821d1c3d8846d061e0acc55b86df017230b2159c539053d02e628980b90e02145414f42a588e6025a14fc5c30e890a6e19e8322852b134451d427b91b2236c1bc880c84f314b44a6426f89fe1a7c28142678d922edc397423f8e1e24c436e423d8a1a0f02108c37b11fe0e1c1be8900841b115c54141858ede24c43c1416b8a6233a20aac2a504d20ba20a1ca09140e0d720a0c40711bd048e1ca8502822b28444b1410b8c7231641d24105842625a2081c45912d5030e238865d15d102de08a8954813b030c0e4828d017a030c6308c6b0246030405b8ab7090a15442a584711906026c20c842108c2027410885510a06041429e8103120a24641d7802306fe154a082c23f0f4d02766308551042202742818945020609143ca41038a7a0ae204ec313013a05ac10640c3816e030c08180a501d201bc12286f0820708fc38040c3816e00042e0828d0162040c19d81550185040e3f08765061e0ccc2f08cdb047e144c1d487a908e22b62061cab70aa2152c14680c10b82000419d80b70a7a04143ea875f15ca08fc33a87a7128202941898b3301d20d242898ab318c502de55b8710815312645e8409593460aca046c2b5095500060a1818515e20cec0a0831501522974653815908aa2614012826f0b7e023404a810b170630345f382670206280c11180010b1e1d04061408d81520cec0ac8455130a02b40a08af1005602dc11e808c84df17bc5788141044e00ac12b80b68153048409380a8830b05040c2426786760c54133815901e20bea133c33b062a11543018a5e84bf02941df8aa318c50946052852b077d08d61cc89ca8397072c25540cb867a1674065400180021f02113c0010fc5087e02b80490741085e0238b7083eb01e4077844a83d70cac30f41c9888a32b20e3ca710469069e12282410d61067e25d81c8831314ac4a7418580021aba0b8c46d192624ec3388bed17d22d3457c840f078a114a0b7c96f17e9056e0298a68827721ac65288b4823311c464a410586c2241207ec35316ca16c41fc40c5818a036c3e840f992460944478879c818b097c19440c380021e6a05bc0010f5502ae39886648143092c3e8409780021d0a046c0010f7500ae35b800180021c6404682dd0056025c21c847708ce0a541ea87cd1051025e16e802b181e1ce2015c747012e028401585bf05ba119c055877d012e028401585bf05ba030c3a28467018a265436d40ab990e1b7c4ca8744812f02ac16e8467012e203c5a18722812f12bc04b867e815700ac04b80a10d221b3c58a8d010e0100ae39682fd0056087c63f86210c2e0b74233848c805702dc39682dd08ce02ac050808d087203e4015873d162604ec62d808901ee03940e380ef0ce503e63a2846704f5030e14f87450e3a1b7a05bc0ab011a025c03c80a1091230e40f580ef018502ae16e808d01421cb4055869104a605c438040ab8d2230e467c812b0dbd02360558467091618f418380b7020a023405080f9065e099c4d986150a6e078455a86de81f31b5c643877c815702dc055808c816f0b742338307033e056c24580fd01f202dc31e4105811a028416e8467091618f431f85ed08d6316c07e80f9016e031436f40b78ce224ec5f48bed15f202dc5a640b9814a2602055c09701421af40c48c870d95023604680ab05ba041408c818501721a4208cc467091618f433886930e4a2c5c55c84af0e050416233848b0c7e19142ef863d0ce2025c082816f044e046418e8327095d05be397872505ae0462055c08d015605bc16e418581420c4c6778b4682df0c1c23380a10e8e325c24585130c7e17b409d80890d22260405ccb170e0102ae050808d05ba119c245872d065604640c280b913660b5416d85950a6e2bfc379408d811a02ac0d38467091618fc2f6813b01121a4458b870102de02820d3c0970b7e069c0fa863d091d07d619786710b7214e43b441a7812e1d62055c08d012e0b74233848b0c7e19142f685df027602240828b1701560c7419286f6815702ac05041058d160c94344408d811a0b743488b17020a1c02046c097011a0b740d385e90639069e233848b0c7e17b462d813b0c2e0c1c341868b0656046413c81f505d905c6190847902e10236190808d08f202840b8c96318e2160c2be8541042d05be2998980815712c4638408d812e05bc3b180a1091618fc32285ed0bbe02ac183813b18b611ac044829b0d0e325c113808d0a26327c37d89810e9902ae04b876102de025c2ec876a81330cf40f3831313020bec055809904de2e0c0d3800e82df05bc1738405012e05c20b7c16f05cf0b74257809708ce122c31f85ed18b611ac3438b170df505be17382f102de0d0c1e5416f812e313c19582fd012e02840c2816f1366165416a851d0d890bc604b89590142079c19589b30a6e306c60e42e785ba0d0c3468727162e041437d42dd812e1b3a082c3170142079c5758c1c820318941a8409780021c64082810101420b74173809708ca2e7424682530c8a32ac37b42e7812e1194080848d05ce1cf4396814305e1) (ReplayFast.packedGroup 6 0x1d1402c84710132024435e86d30b8202e405286e10b66145c56b8881149102463a28097013214e403f8c6b00b211c457c86751282024436586fd0b8202e4052873f0a2e2ccc2898a488123025c04c87450a7201fc6358471013a1c0418980b9014a039428b80e90162245c1a68009010a29242dd809102322b7c0378ad1155e1c8a04ec09701321d1429c807f18d602e42a58701014a039428b80e9010a04644de8c790682241204cc691012e01fc63587a10e8901fe39e87450132025c03f854b015202dc04e80a50c62039205bc313016e0cdc23880f3090a0a344f38121024e0c142c98bcf13c2082c66640f38a7218c418440a980fe1d1404c80970b8202dc19b82c70c62152c079845d09220c7c61e80e701ca02a453383990d2d02a605483b9028103ce03f87450132025c2e080b7066e0b1c318854b08e2125418f80e701ca0c341cd80f30d2e0ecc230431f8a720c2605a885a858f11c404e848513ce164c1828b8f0782128c66640b782662d9c19d809d090a2da203fc0b70e8a02e403f40b781720c240998265058e02da184c097090a186418440998682010c04c87450dbe034c18f869081331d1404e8001012e170414680b10d221d1c36782570a721c041e6862d0bb6250433b8b330b6a2b94289801101321c4218fc0b90e8a152c29c8904863315a4261426184c21ae43eb872a861325b453580b685df095436440bf817e1b62127c2ef1451036e1d0832d01b61a2a045c08b0f26093c3d242fb8de2096439642b385660bec205841110a10bee41e883a8567215442f8409107d0ac616c8896854b0b64174889685431574119429583ce30742998a8c83d71d240f5877484ff23ec4848241104d09d64568295113908fe0f681e7015d083e2b6859e81431f5c05087b483e7035c2fa81a6833306643c0825704a61e420f0c62b0549074627d86f0819f0344067804f18d50536001835c828f257465980e6828329b4527413990f204e446e841111d104e6204814080fb051c19a814d04ee01f40f081d10e5a19ec57c813912ae07cc4d285eb0c3a19945db827f193107ce29c823e827305340f0827703a21cb403e893502721c420f0c14d00fa09dc56a81d10e5a24c43618191126a1b3412d86be829b2b5436781f303c205344988705032224d43e1825b0dcd053619a80a5041e2bec0a6420f8be624ec13a861d063d07ce236830f014a07cc07280b1056624da0f9c147014a052438b81e7151a0c64561851310ba1caa03ec3350e460c2413b81f3041e11b40e8872d064a19bc16b87e50c3a2ccc5d088fd0aea15dc49d82b10a0e133c03e814c83a3051c05280b901ca07440588939047d083e56a86ce83c3029456a82fb0d9e1c64181866f1666144c4a485710632083c0f082f9056217ac30e8bb7193203dc15042fb95aa1b1c38a831912621c1c0f38973158619d4573872085db0bb407c428994f2299c103898c84bb0e34542424b913a0a2445541a785f6092c34d81a70d4d092e12e824b0f050bee3c8825d0d710aae1178a60854b0dcc1b1429f87061cca14ac3850e650a261c0873280bf017c399427986fe1cca121c37d0e6509061bc8732846b0ddc399420586ea1cca0e2c34511c1069e12181a6833f038c4be403d807a0a520c3c4dd033d053e2de8096828b12e411a409d813a025a0a1c2a518a504ee12682410de904964ae8c5d01f1047e0a78af881bf04ec55340b783ce0c4c19c82fa80ff01fc380405980b20a7c3f980a300ff095c34840598bde1c02017c02f01be13a4528805901ce00aa017c02f150201fc11580b70ac21a5c1138059898e00bc02c84e906e204462388142816f13a421483b507722ca403f8187044608a406f802f098e13a421380b708b6047c088817d040a1792088c26b051219aa05bc3b5075e00bc2308bc905560f6c33986b90a4209e450081450cfa1a4c34480b70d0501fe06f8b29038a00bc4d084e9098e2644092839f00fe0ebc32584250222121c53a84611a1e05f2088c07f01a20ee4594870d134101fe2638b291342037c092839f071213a4214899109d201fc56e8ae1078210c41d5811080ff016403f89f501a90e7e23883b7073d04964c884e9074e049421443a7805e037c4d08b2909d20164007807f074e29242138428874f11c41cfc70d0055047e02c800f0ce6021401583a508c1037e2748a51023e037a0a2c31b0512051208fc0d7005e13a402c84c7073e01fc00783a716e6047c51389b706e1047e1ee83df02b6047a1d3c39f076e016403f80ad121628021d2c4e900b2120c1b843a1865a1caa1cfc4e914a2206212ec25904b90e1e44281b51019097612e82430f650dee0348063001d086610e821886c3168c16e88b4826301245d6864102610b8643887328413001c0058074837b06f445640918122082208acadb012e2b8c08a82e084df09bc07c435b873e06c60d88732869f13a426e82fc84f709ec399434d801a002c06a43498b82025a07cc0f9074e1cca1a2c55711c90d0e25f89cc86830d8439941e3949a078a199c485012d0cae57480968653111404b4327888e025a0fdc54309e22c9a0fbc1f7106207e441a41f783ee07ec46242ab8556148a191cc83012d0c7634885e90e590c5e1468096862b0d044fb809685b31bc416c872c84230e941088732860f015c53442ff98ee)) (q (ReplayFast.packedGroup 6 0x29e3a281830172029c0c182f1034e02fc0ca893902de0bba0d3c09715aa069a0cac0a703060bc405f8753127205be0518afa814f06c4053818305e206540b78559115905be29c830f08da30b4599816f0db106c605c8182814f029c1a48746814f060c17880a7017e045437040a7814e1cb412a8700814f060c08a80a503ce1f4c29c893906022e84058825b0de6029c4af872505ae1c6a0d3c097022a1af403e86d082b7056c0734195812e11c42a88c8509ae06540528545134608f20cac097034e02c46428537032a060c1788937017e072404841a7990a06542a880e7073202520ccc429132608ca0cac539006e22c20c8c4db13420a9c119403f807e2b7a04ac09708e2135c04a41838a7215442a588b082ff322404b41718a8215820b6c21713c505960268a6882731cf409985a30271054e1d1815282c7079c569896682c333f404b412f81d202945444127837e300c0d7410189b61e1a06dc19501b503fe06e809881db312406ec02305b5036e4c881930421035e07c84b504dd00ee0cc86a500761ae205ec9a108360db2057c5610536153a009c50300261412022c0b5108d00f62de84450e7a111401e877d00b2011436f80af014a14ac0c880330a2d02be36f806d8e8e1b3c0b8870080b30cfc58c889517be02f4090860502b900f62228091007a17bc18e403d888a024439e803d00b21a4439682530e022a54030c2470e21016604886df0efa1cb434882470e222d2c12c86f0807b111c21c85bd0e721b3c3a3871901fe00f2022c4470872333c57e813f01ee1ce43a3803d87a20fac38c4039877203e201bc649002628c201ac1a704b61ae2019c471149100ae281801309f900961db88f2802712e427c80131342073c00dc2c7113900660b18822802712ec4428013097212d425b84f709f212640ce801911c623d448e88d300362a7c2fc854d004a196c153885912ee00aa012c013096a006447184b7123a12ec442819d097223d400d8a9f0bf2153446984f7120601145558a15004900ae01e882311ca277414f891f026e244200cc4bb110a004c25c84b5096e13dc27c8499094e076432d802b01ae25dc00c82150dd6087200cc19d03f200642fc854d0066232455588da806706740fc80190bfa19442fc854d00662aac48285550a3100ce06b88d7119e235413e83c70aaa212c3e1806d111900ae0ce84a7096e12d425c8013097622140fc80190bfa18442fc854d093213e40ec865b09ee25dc10d82630aaa241455588d4803300640b087f911b1009610a85471235006600d8b3b025e2a7c0fc891c802f19544e24013839a075c25d84b9096a13dc27c819d110a07a4009802b0ad617e42a680db033a13e427b84b903ae073425d88850066009400984b7049607a425a802b0ad617e42a680170c0218a4120801910c9005e40888cd11d632dc55580af11ed004e0198025097622140e681d7097212d425b84f9094e0674506803511ea204446688f910c621f40fc80eb0026005c47d83e3083e112a01ac03306be009421c84bb110a12d425b84f90932067401a891d024e0c4c4334035839a00cc5068039006a009425d81d7097207a444284b709f206742b586010bc618a402c8060806b00dc01a887480b3126425380dd06a20a9c41c83e9087d00e601980250976075c44284b5096e208441287ed03f20a041f48666806712ec0eb84b903d222140e684b5096e13e424e84a7033a00cc1848039104220742b583e5130500e601981b1053e2344487856b0bf2153465b89111552215c0bf8a1d0552134c4b88914806706c447a8811119a15ac2fc86010a9a178c65b88f7155200cc427402b859623d2012c02b0976075c25c81e9110a073425a84f709f2129c0ce83bf004a0164227844b0072299c211894301da27b4040827f01ce003c519827705c600c40b282990bf208542a680db030605b202cc4a707c601640b681010c0e32dc0b18547042a2aac48188eb130615aa080c6270bf60d442b588f480b3129c408810101b500e60e6802b03ae00e402c416d919a09044674163851e23da06dc811102e20241018aab015f08542a34059897212d41df84f9089e299c040802b0976075c0f48885039a13dc253819d00b2035c12f8c6700f209dc1718165049217e4300854d0bc6018440b8aab1011016601284b509ee0164056807905c60a440b6826080b30164057402b941a12ec0eb84b903d222140e684b509ee13e424c819d077e31741b68137001600ac5cc8bf11466028c02cc05901b500ae24c84a7044e113c1f1816304ae1e1c015416382c6180431483511022233443e801311f50c4e1f48c068613209414f891284070c2440b88090406208a184c241051e32dc467430589321e1a165c90304822082163c7ff0482228a0aac15505d50a3e1208904851b11d40474279885a264c1654275957e295c02186688497241c412824111f108d625684b311e907a64428c57003620420acc1e9090a2ba419f8b1902b2112c090828e841709e43ff41e9890a0cfc4fb8159024207a20a0c2750ffd049e487890306de21fa065c0cb01a903ce12588ac816f11ec59640a991c2236411a88da813b0eb428b40999146227411a88ac8123025c2e18091012e1d1402c853901322be433a894106921d1c4aa86ce8133025c03f8c6b0dbd024604b807f18d6) (ReplayFast.packedGroup 6 0x29a023c339000a008c0ce800f00ee12ac0388bc1072e0ae402481ef08660242002c19d001e02540b9839d065202440bb8173001e067404a839d065200141df801d095206e42558233043e0a94522829a800b067404a800502ee01440238873138d01460ce800f012a05cc1ce800500a205dc003824f013e0ba4134812700e204d425e85b10b15049e0ce8173001e02541ce8329000a027c174823300a2087c5228106813f00140ce8095037e310410382950a56171a028c19d05d6049a002c19d02ee0014028819d012a05dc02582eb10e6331a028c04b080621cc02882a3013e12f428482f516090146174818f12a6148c01d4005833a05dc02581b903b211742558005080621cc0b9800f012a0e74194800700a218ec111822903460704174818f0581070615184bd0a1628e42c584e705b2053c0e282dd11cd068e0ce82eb0d0a0ad20bdc6c10eaa1f4a0bbc173001e067404a828f073905ce0ce800f0132025604a81458732051403b8007012d025604a817302ee08cc65484dd067a071a0bbc4a9077e076422e820b02eb157c2814095896a0d1c1df84a902ea012c119864909ea02520bac01d041601d20b9c54101290336119833d04620be40f68961197d022e0b784a507560c42010c08b03e5003e066800f038200841c8832b04aa271a010c00f00420334007832b04aa068a08cc16f023103360e0838b09b605bc0ce80cd02331294490851b09fd03361c7838b005f12d413140218652264c0d1400f833a003c0e082cb055e00bc401400f833a0704165811902e612641b283671542003c10381d908be0eb406680f9004201c445f860518060c8c13580f517660af409940cd89d20e44401400f95420efc124869d004e0eb40bd8179001e0a145c880f5057a03341744173833a070415982cb023205bc25284c1077e0d1c0ba819507220ca41b8842902e6264c0bb81fd11de1a8a0bbc4c1077e06740ba817682e707040ce816f0596046415984a509820efc1a38195065210a41b8839102ea18e40b9817782ee0a4c07383c313c905ce0ce84c1077e0acc052817305d60ae418b87e90a921a5c13742b382de0aca165c16f09b60e2c25d84a505670eac490820703b10a9e08182568233070408c83910652264c0d74119833a0cac0818255035e095c026838d023221ca126c4a516c205e20e0c9a1049a06740e08c751005032e20a8833033a0bcc4d081bf05d20bac095821905ae0a9c02980ca83830704126c19d09b6140425d85ff134231420f9c6a5049a1aca01ac19d03e600d2157c04d055b0e343db42ab906600ca143c2af055a21a2009c01301bd09fe06f873c8497257417040b5816a0aca120c953007508f61ed83d7089508d6179877884270f74109420b87360caa0fcc28f089507a612a837100ae0b4a03cc28700f1043e291810e8087010c10840458d7601120b3c6ef021d052637683d70ad228da019c8a3041622b2016c23d048200ca014c029005a296207dc8b510da104445140cd867604ca028c051019902a607d80a914821ffa07dc0fb00bd04ee5c489e3019a2b7c01940ff800e112a07dc0a91482001c074802906ba12741f081cf144d02a64198098800f001c193805f064e001c03b87fe80bf1a4402f86f080330ba416c80a8800f0c9c0d882ef000e073c07280a510160b2c073801d041204c4082807501321df401b82ab19f604ec0a44007864e0bbc0038503003203fc2b94019839e038c40582fc800f001c19382ef0032038c023857301f603742af8098827704ec37286e28033073c074880b05de0c9c07480a505fe053c2a881b105fa157c01b8018800f0bbc19381cf0362069c003820907b215cc23080a505fe090c1d982fd0a0600dc2a8814f00330aac13f88af05fa22140f48019046a07e4267892f0a32158c2b286530496175c25b81670b190bbe19382db8362051a16bc0e701ca013432b42cb8572140c04c415d800a0024006807502b90b1e06e835c853f0bac148c685112d0a3e01e80a6829b073c076880b01d103ce1b583690932053204bc0f30502257404b82e083bf077c40f82e4851b0c0c180876685130cf40f7414b8602052a04bc03705021cf40798097014e0a34011828904660c8c14083930e221b7c29f80bb0682214a146c0e3034b157c0d2428185e60caa139c2730266168c07a8947182d090e1ec8a26821b1ca436d873f0d961cd45ae810d0be503ce455816f05021ffc12188a2812f025c07942898096299204bc101012d0a060ca82f3028d09f610e87bc8057136c015421387b2112a090c13104260c32055c0ab1665007e5a787eb003e0cfc0908ce484ef0e4c31b80e684df1ddc35c426382060922087c4a50a82043a12ec4b9022108660b78964817f08cc1798218812f02fc45540338066025a0acc159012d096e146809680b3016404b403d807a025a12cc25d012d095e1448096819f033c04b407d80fa025a12ac3a5012d07260e48096826304c404b424994ce025a082c105012d030e06180968223044404b41038206025a08cc119012d09066768096847b15ec04b4227940e025a0d2c1a5012d086e6358096842f25a404b42159412025a102c9f9012d080e4f3809683b3263404b41cf8922025a0d8c441012d069e2378096832b125404b41838926025a0b7c471012d02fe45182051139))) (q (q (ReplayFast.packedGroup 6 0x25c01a802f01ba009c0058219128a003c2258aa3058e097c24e8019002a158404f85370046289c07285730162020c00f8673045a076c03c80ef12e210dc08d811f0dbd008e0078015012e053c1a58439199e04fc07b87470e32055c39c4019805e04ac587819a802b002c01789450f3e00bc4a2800f1546097c4578a2710561eb2007c02f128a025c013800b0362003c2b08697012e00540ac8360801f00bc10c8035012e001c1bd824301ca02c40b7846107560ea41f98359036225145088027001610e429b805705e2005400c8171001e305c45e85950236008c39e405781ca02c41a681590a6e152c15c80190f5e00441e785b6806b009c0058032805f073c04b4027812e0b6c18282c68017025c07681b104ee025c07683ef039e002c07680a7012e009c003400b944e1c0407681a7012e0fc4053800709e2287c0e7800b036200640fb81d50299009e56d81d51745008e31a8412802f015c4f84013812e026400b80130e79005605381cf0896026439e8033002e008c43680ff033a0fcc1f883ef184203ec44680730096190c451888f10c2210441688b101d6005403d82210ba5007e1158b34803b157464e401986821cf2007c5a304e607ec252400b8a4608f44a28400800b001401380a6800b007c0028019001e0d6c10884b9004e00740ce842f0d42002c174819d006a306401d401f803e009e00c816f032a067400780050032009c04b82f30e7a0d0402f87fc804f00640b78203000a0064007821109de0d6c25c808b0762043c252852306ae05bc0ce82270b3e1574288824d05f20bdc0138c51042226c462c80e7016a1cf2013c19d0342065c06d401d8122072400e819d0572140a00fca97003b001400c800f0421006600c83290122006400f819d00160bac174801d033a090401a401f807a006200ec0190652067400381f880330064002800f0065006600c82b9033a006400f802f144a137400e8026805f067400c801f01fe0bcc00e8005001e31441a785230d3a00bc17482c3136210da017cc9b04f500660538018804f00146284019833a140c013800b05d6048c2e380e10d420062013c19d0a060ca4048401d803a22bc0ce84bb004e140c4e4818702460014103802f01d207641d6800500b2006600c803480b325ec06780d90d720914355402f833a081c0138503065200bc048803a805f00140744027803a157c457401d8a260014007819d004e00743a240278976001c00f80ff1546298428082f3077e092434e84d7004e2a241d68437161e0a2c4b08c9c803f0e5408c401d897606742a88555030e272441181a911a900660ce800b05d2001400782eb00320efc0ce833d04d2254417e8a8918a100660ce800b05d60ba419e800504d2254400c80e900750066002800f02c20d6c0ce800b05d20bac134833d05fa12d451682d307c205bc1d981cf08c1002e00f8019000a003c005801d005e063c0c68071033a016200ec005001e067400e84e3031a016400e8071830e06d4442405985fa29fc0dd402f867a06bc0d08271046212ec26c8a70801700140d68019000a003c0b0819d005e1a840c38b2f0016000c02c8685070d01661348be118960c6c089402f800a003c17e81bb005e03a401a402f833a29e40528034803f001400f81ad0386061c64d401f800a203200ec19d035e2a940d04019833a0a92002c16f033a007400c807717f2001451f82270262085a00cc01d066600140ce800f02de080c00c802f065201ac1cd839700b20034492819300e203c400f82e914a60c5c19d85a30a9612a427583bf03b214840f8401f833a05bc101832900d601640788333003e0e5c1cd81bf00ea12a40528205098a0a7203ac0e5077e054415d4071833a086c10b85c705d212a408a8cb5037d01660908104805f082428180a9020a008c04c4019833a05bc00e8203000a003c15c802f041203fc09580c100ea026c01183bf02ea0062017c2b902de0674101805907360e5c0c982e904a206fc15988bf188212644fd401d833a0254038813500ca00740178005001e05bc0a284a90c62035404e8a49072e14ac620873d033a037c53989c6828b067404a8071003a04d40178005001e0394052803d073a0a9c1dc856113ae271a09ac19d000a0254038801d005e28fc39e8bf9061a003c09a8023072e12ac05a8a4514ee29e44e34135803a067404a8071005e003c01e839c805f051408c401d803a00bc0de80050a950076053819d000a28fc017800f0d7209bc4e0801d0956152c42281ab1916212204ec09d03b101c607f8070805f0674281819d028a0e6c061802f073600140ce8095001e12a451680a7024f2fe439e830d016900be1cd819d028a00ba04ac16f05e602540ca411989de13d408c4095833a0254002800f073601dc0ae86490a2e12a464e409f86860b244e64095850206740038329001e026455187b70096271a038c09700ed012636f8933008f02cc3484005833a00140238049024e02541cb8070812b049c002819d0092027c1128a79008e025404b83550a820ba42b08523031e271a093c005033a012404f822514f20254663409f814e0122038c0230412025c03a8573133619cc0038a1b0146093c5e38aa302a901260028023033a003c03b84ab00e22f041cb8355046601242a081c904661cf406f828909bd011e02380518572) (ReplayFast.packedGroup 6 0x1cf400a80df08aa116c0158a2307f211743318b64802b002c1798333000613c427d860906d202d2004c01f0465001e19982f302660af415b82c5000e002417984db03d10026005800706660bcc1328161006e3272003c2f30012001c1a9804280130c9c155400785e60ccc22a845b07f6005c0a9400580160982001c2b90006072400a8005000e0024001877d005e00f41084015801600140038bf900360c3401080150521008600d877c802b002c00a833d151e2bbc5da8c730ad2031a00dc1c90005006600c8232800b0054174833d05d600140f3852b16c50016001803d000900664c98c9c800b002c00181c90e7a009400284a105d60ba41348015067a0024081832b16ee095c00c81e901be292c108401980120ba416189c68013000c004838b071e040c2af82488013000c01e800b0042001c00184f5002a15740d28c9d0a1e2e244e8835b022208fc563833d0031001e001803d0645000e005800300ee00540038211046a0caa003c00b0006083403b80150aba06441ad8a2509b213740bf83230016005406680188007002c03b801501fe000c0038031003600cc5c48a250a861efa003c0ff02560a92001c0ff05e600542108c81001603fc21081371342001c03b8015006a0024001805300460a6c15840358016269c354813b028100c6019825d0035009e0058026805f002c00a833d132600bc1328307047209e2017c993002a0cf40b589f309ca083a013c04d0279008600a8b9d0042009601280550dd1009600586808043002c00a8b9d0041008e07f801505d20bac096805b020d006617482d90271005615c872d00c200460058690801f002c4f4400d87b60012005c00f003200d400687ff18f2002a006c16502b5002e0068019132608cc005839101c6030a006c027001a157c053400d801600bc006838d001d00360138015003200d4011800f004a264c006863100810036005802f00de004401380e5040e331c00a801913260032017c0350ffd00460288011029e029a008c027002200562ad854a8023009c2898039002a0bac17482a90022096c01780e5011200fc16a8031147a087201fc78b16ea1d3a018c0e50112008c00c8031116a06140f5800f0032264c455821d0816052c3a7402f8046006401c801505d20aa4008802f01c6003c63c809c80631e143c78771051a0cc4598402f8046039c40380e8802300d4013800b006201940738801005e042c02987ef0fee1ff420480108073002c14780270016012c035803f022a2bdc01c85e713aa271a01fc03f009700d4013800b01ce03a4085820717621fda01fc5c7004e157c005806b007227544e38c41109a07fc56140398942001201ac03500ba03a40138015007100d6053855f004d00be00581c901ce03a4027800b07722c6a013c027002a00bc4554027802a040c005806f00ca009c007402f81ce02c407480150206008c00580a7029e0ae436f81c916ca028c052806d0219009e1568248804b002c00783910ffd008e00a8322803f152c4bc833d0191004626a81e0801f002c05382b9001e01bc14f8019199e029c0a7801506461b7c451801f078e14fc5f48933127600443a386cf0e22254c6498700803f005419186df126e002c00780a7002a0c8c36f8019023a0ae405d801f0016029c57c86750bda053c035806f1736046c011888502f201f40528a8d0e25008e66780a7029e057c0118ba302f5008e66780a70016053c03786f10e220014043826d0c0a0f7c07a80f704ce06cc5d0401f814e002c007806b00de14ac2af855b15ee246444281b70de100660e4800a801f1ffc00a800f036a22140ce805d025e084200ac28f0015003e02e800b051e002c05381d10421003610e87888017007c04b8183001e00540178147082a1184005837b010a0062005c097002a051c0d88833001a002c08a828b0b8e029410d80b90a2d002e04b801f002a051c3c3849f001a126420a800f00c629344d08833134e01a401181db02fa2df407a80f700160ae41a4821b150e2f641a68697001e007c0318015149a268413e400b814e002c0a78747012e007c0a7817b001e018c00a8a4d134e15842898147106602f4012803512ea1d4c11d8756804b003c00f8063002a29344d385610a26025c0a789a110660b44396803f116a25d414387588047025c00f8015028e002c006800f00c601a420a883305aa008c1718b7d05be03d466180f7004a144c053814f02f6009c396803f802a268401f82f112ea2b2435e403f85e21f4c56486e0806b02ac3ae4027804e1f4c4ba875c804f1c0411d8710804b003c00f8063002a078c0a185c68047025c00f8015028e1e1c24f800b093206c40078063149a269c0fa8b1d05ca0ae41a485350d2e04a4459400b802a268404b8833001e007c03189a703060b440058927011e2bc463381df1865007e0058141002a2a640734015802a029a00cc08101c9005600580990abe002c1df80190aba0092007c00f0a06005400f855d004600960718c9c8047003c281855f00160efa00fc0150033002c00d40158202003e005809701fe003c05382b9013231d406586f0801f0504005c035012e003c1f7844b005e117c06e803f15ba0094025821301260dec12f80a3033e105c11e8cc10cc2126c24c80050016029c37186bf05721584057830b0dd214dc16c8ba0801f)) (q (ReplayFast.packedGroup 5 0x118400686f0800f171c001c00305721cb2001c009000e000c00587110a56062449a802d0dbd002e1238010801317a400840078e460ae400586910e5a053c00382150e8e1ce400486cf0bde17a2004c00304a60a0c380871902d214ac4948060800f13cc39e400585e602440058007008e001c004800500060bcc199877d126e1b540f24009800e002c3a280d30d210016005800505e60ccc06889d1171209940078017045208ac1118ac70012004c1668a8f1602058c01d400980160ccc068801704560bcc0588007000a1cf40048014802f002c007800505e60ccc13282cf0162001c39e8015901e24ca009c0b1000e0bcc49989370a720b72007c595016224cc00340098016000c179833316062bd413282e6800f0ccc36f400580160ccc00282d50dbe1a4439686cf016602da002c2f3000e001422580090b8e000c00780f30249003e179844b001e075c125400f86b608440148c4880130bcc1998b0d029e0494009835a800b00140a78007000a003c00184fb0012156c00182f3193a006412a80bf05be005a004c00b066611544e88b8912960ee45f94005839e003c17980090b8e25fc1dc8893138614cc00a81990009005600582550b8e25fc19984db02da08cc14c40098016003c175831b167a0ee4327810905d20bcc19985c701ae0bb4287808d004e338c5168009024d003e0058007001e0054179833302660b14132845d08b6073c2e3800305be163c2b7811d02ce005e005858f0666011200acbbd0e6d003e00382f30e7a117422a8bcb07760f041aa80ad039e003c2e38237177a2a4c08b8319163a0dc406f400f839e0bcc00184fb001e084412a877d05be05f40ee400f800e10d400582f30e7a0ccc06f85950091001e22e800f16ca002c0078007002a073c179833308b6005c1328b4f132e0e342ad8c9c802f002c00380150006003c033845508b6073c10081cb05e61cf4199814f0ab6005c06f8c9d0b460afc49f80d0802f0bcc22a845b18f209641b883f909420a5c0c54015801e115422d81cf08ba03f42e3400f800e073c179800f0495001e0e7800701f20d4c10882f306d232cc199801500061bbc0f2401584220bcc6598255000a09d43be4007800e0bcc39e8015197a037c1798015197a0d6c39e85a30292136415482c303a6167c2b18017000613ec1a0819d0abe15744578885120a233c2568180802f12e400d401585e6115422d8015045e230c1fc801700370d4c282401785e6005400184fb157e007200ac00b000e0bcc39e8333002a0ba40e6801b002e13c427d8369054202d200bca23002d006e22a845b07f2330c1fd401785e609fa00ac00705e6) (ReplayFast.packedGroup 2 0x86df0022034c00440018002001c0018011000a028406282fb19020c5419081e7114203c460f8b828013000c3a24007800e00060018005062e02c41a4833b043600043a286cf0e8e01fc0b7812b042a1c8c39c8c0f065e336c38c83a9125a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17381 : (runProg 6 (evenMask 217) (s17381,get4 s17381 0) p17381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h64 h76 h80 h88 h102 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124) u127 127)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s17381 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6786 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1131,Z2187,Z3495⟩,⟨⟨(R u65 Z227 65),(R (R Z7398 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1327,(R u109 Z2365 109),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R Z483 u12 12),(R (R Z7770 u40 40) u104 104),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u29 Z1503 29),(R Z2678 u124 124),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R Z958 u17 17),Z1832,Z2982,(R (R Z5324 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6858 u40 40) u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1167,Z2224,Z3618⟩,⟨⟨Z287,(R (R Z7447 u16 16) u80 80),Z287,Z287⟩,Z1356,(R u113 Z2512 113),Z4802⟩,⟨Z550,(R u93 Z1535 93),(R u102 Z2770 102),(R (R Z4998 u12 12) u76 76)⟩,⟨Z991,(R Z1867 u104 104),(R (R Z3047 u124 124) u127 127),Z5427⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u24 Z1206 24),Z2269,Z3762⟩,⟨⟨Z331,Z7498,Z331,Z331⟩,Z1394,(R u113 Z2555 113),(R (R Z4906 u12 12) u76 76)⟩,⟨(R (R Z720 u77 77) u80 80),(R u93 Z1593 93),Z2817,(R (R Z5047 u12 12) u76 76)⟩,⟨(R u24 Z1008 24),(R (R u102 Z1974 102) u104 104),(R u128 Z3306 128),(R (R Z5644 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u24 Z1223 24),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3866⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z7706 u40 40) u104 104),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1444,(R u113 Z2613 113),(R (R Z4935 u12 12) u76 76)⟩,⟨(R Z905 u17 17),(R u39 Z1770 39),(R (R Z2889 u88 88) u104 104),(R (R Z5175 u60 60) u124 124)⟩,⟨Z1042,(R Z2133 u97 97),Z3341,(R (R Z5860 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6810 u40 40) u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1142 u88 88),Z2198,Z3505⟩,⟨⟨Z247,(R (R Z7405 u16 16) u80 80),Z247,Z247⟩,Z1341,Z2435,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z502,(R (R Z7774 u40 40) u104 104),Z502,Z502⟩,(R u29 Z1507 29),(R u113 Z2708 113),(R (R Z4968 u12 12) u76 76)⟩,⟨Z968,Z1846,Z2992,(R (R Z5337 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6863,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1191,Z2232,Z3639⟩,⟨⟨(R u102 Z291 102),(R (R Z7459 u16 16) u80 80),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1360,(R u49 Z2524 49),Z4822⟩,⟨Z556,(R u29 Z1556 29),Z2775,(R (R Z5006 u12 12) u76 76)⟩,⟨(R u24 Z995 24),Z1871,Z3158,(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7098,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u24 Z1210 24),(R (R Z2291 u76 76) u124 124),Z3769⟩,⟨⟨Z343,(R (R Z7580 u40 40) u104 104),Z343,Z343⟩,Z1407,Z2575,(R (R Z4910 u12 12) u76 76)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z1653 u80 80) u88 88),(R Z2836 u103 103),Z5057⟩,⟨Z1019,(R (R (R u39 Z1999 39) u40 40) u47 47),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z5699 u60 60) u124 124)⟩⟩,⟨⟨⟨Z179,(R (R Z7294 u16 16) u80 80),Z179,Z179⟩,(R u93 Z1281 93),(R u45 Z2335 45),Z3875⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z7716,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R (R Z1464 u76 76) u124 124),(R u113 Z2617 113),(R (R Z4941 u12 12) u76 76)⟩,⟨Z920,(R (R Z1812 u97 97) u103 103),(R u113 Z2921 113),(R (R Z5187 u60 60) u124 124)⟩,⟨(R u93 Z1076 93),Z2156,Z3427,Z6735⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6840 u40 40) u104 104),Z35,Z35⟩,Z1146,Z2209,Z3547⟩,⟨⟨Z276,(R (R Z7416 u16 16) u80 80),Z276,Z276⟩,Z1345,(R u128 Z2467 128),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R Z506 u76 76),(R (R Z7799 u40 40) u104 104),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u93 Z1527 93),(R Z2731 u125 125),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z981,Z1853,(R Z2996 u124 124),Z5369⟩⟩,⟨⟨⟨Z88,Z6950,Z88,Z88⟩,(R Z1196 u88 88),Z2238,Z3706⟩,⟨⟨Z300,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z300,Z300⟩,Z1376,(R u49 Z2531 49),Z4855⟩,⟨(R Z560 u76 76),(R u29 Z1567 29),(R u102 Z2779 102),(R (R Z5017 u12 12) u76 76)⟩,⟨Z999,(R u102 Z1957 102),(R u128 Z3195 128),(R (R Z5529 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7138,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u24 Z1214 24),(R u45 Z2299 45),Z3813⟩,⟨⟨(R Z350 u103 103),(R (R Z7605 u40 40) u104 104),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1411,(R u49 Z2588 49),(R (R Z4919 u12 12) u76 76)⟩,⟨Z767,(R (R Z1737 u33 33) u38 38),Z2840,Z5081⟩,⟨Z1029,(R u45 Z2084 45),Z3323,(R (R Z5747 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z7305 u16 16) u80 80),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u93 Z1293 93),(R u109 (R u102 Z2357 102) 109),Z3880⟩,⟨⟨(R u65 Z446 65),(R (R Z7741 u40 40) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1485 93),Z2661,(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z926,(R (R Z1817 u97 97) u103 103),Z2946,Z5202⟩,⟨(R Z1091 u81 81),Z2176,Z3460,Z6766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6849,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u24 Z1154 24),Z2219,Z3595⟩,⟨⟨(R u102 Z283 102),(R (R Z7438 u16 16) u80 80),(R u102 Z283 102),(R u102 Z283 102)⟩,Z1350,(R u113 Z2506 113),Z4787⟩,⟨⟨(R Z511 u76 76),(R (R Z7804 u40 40) u104 104),(R Z511 u76 76),(R Z511 u76 76)⟩,(R u93 Z1531 93),(R Z2757 u38 38),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R Z986 u81 81),Z1860,(R Z3023 u60 60),(R (R Z5405 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7045 u40 40) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1200,Z2242,Z3735⟩,⟨⟨(R u39 Z318 39),(R (R Z7469 u16 16) u80 80),(R u39 Z318 39),(R u39 Z318 39)⟩,Z1390,(R u113 Z2551 113),(R (R Z4898 u60 60) u124 124)⟩,⟨(R (R Z694 u13 13) u16 16),(R u93 Z1581 93),(R u63 (R u39 Z2795 39) 63),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z1003,(R u102 Z1969 102),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z5574 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7147 u40 40) u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u24 Z1218 24),(R u109 Z2315 109),Z3847⟩,⟨⟨Z354,(R (R Z7689 u40 40) u104 104),Z354,Z354⟩,Z1418,(R u113 Z2603 113),(R (R Z4926 u12 12) u76 76)⟩,⟨(R (R Z773 u77 77) u80 80),(R u102 Z1755 102),(R u24 Z2853 24),(R (R Z5135 u60 60) u124 124)⟩,⟨(R Z1036 u88 88),(R u109 Z2116 109),Z3331,(R (R Z5847 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z7346,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1310,(R u109 Z2361 109),Z3885⟩,⟨⟨Z465,(R (R Z7745 u40 40) u104 104),Z465,Z465⟩,(R u93 Z1493 93),Z2670,(R (R Z4955 u12 12) u76 76)⟩,⟨(R Z932 u81 81),Z1822,Z2965,(R (R Z5232 u60 60) u124 124)⟩,⟨(R u24 Z1108 24),Z2183,Z3488,(R (R Z6782 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6787 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1138,Z2188,Z3496⟩,⟨⟨(R u65 Z232 65),(R (R Z7400 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1330,(R u109 Z2409 109),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z491,(R (R Z7771 u40 40) u104 104),Z491,Z491⟩,(R u29 Z1504 29),(R Z2679 u124 124),(R (R Z4964 u12 12) u76 76)⟩,⟨(R Z959 u17 17),Z1833,Z2989,Z5329⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6859 u40 40) u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1186,Z2225,Z3619⟩,⟨⟨(R u102 Z288 102),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1357,(R u113 Z2515 113),Z4809⟩,⟨Z551,(R u93 Z1536 93),(R u102 Z2772 102),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z992,Z1868,(R (R Z3048 u124 124) u127 127),Z5460⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7075 u16 16) u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u24 Z1207 24),Z2270,Z3763⟩,⟨⟨Z332,Z7516,Z332,Z332⟩,Z1395,(R u113 Z2556 113),(R (R Z4907 u12 12) u76 76)⟩,⟨(R (R Z721 u77 77) u80 80),Z1606,Z2820,(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z1009,(R (R u102 Z1976 102) u104 104),(R u128 Z3310 128),(R (R Z5647 u60 60) u124 124)⟩⟩,⟨⟨⟨Z173,(R (R Z7249 u40 40) u104 104),Z173,Z173⟩,(R u24 Z1224 24),(R u45 Z2330 45),Z3868⟩,⟨⟨Z380,(R (R Z7707 u40 40) u104 104),Z380,Z380⟩,Z1450,(R u113 Z2614 113),(R (R Z4937 u12 12) u76 76)⟩,⟨(R Z906 u17 17),(R Z1789 u33 33),Z2893,Z5176⟩,⟨(R u29 Z1044 29),Z2136,Z3357,(R (R Z5863 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6815,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1143 u88 88),Z2199,Z3506⟩,⟨⟨Z255,(R (R Z7406 u16 16) u80 80),Z255,Z255⟩,Z1342,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z503,Z7776,Z503,Z503⟩,(R u29 Z1508 29),(R u113 Z2713 113),(R (R Z4969 u12 12) u76 76)⟩,⟨Z969,Z1847,(R Z2993 u124 124),Z5338⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6932 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,Z2233,Z3649⟩,⟨⟨(R u102 Z292 102),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1368,(R u49 Z2525 49),(R (R Z4823 u60 60) u124 124)⟩,⟨Z557,(R u63 (R u29 Z1557 29) 63),(R u102 Z2776 102),(R (R Z5008 u12 12) u76 76)⟩,⟨(R u24 Z996 24),(R u109 (R u102 Z1905 102) 109),(R (R Z3179 u61 61) u64 64),(R (R Z5500 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7099 u40 40) u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u24 Z1211 24),(R (R Z2292 u76 76) u124 124),Z3774⟩,⟨⟨Z347,Z7582,Z347,Z347⟩,Z1408,(R u49 Z2578 49),(R (R Z4915 u12 12) u76 76)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z1712,(R (R Z2837 u103 103) u127 127),Z5066⟩,⟨Z1023,(R (R (R u39 Z2001 39) u40 40) u47 47),(R u128 (R Z3314 u127 127) 128),(R (R Z5702 u60 60) u124 124)⟩⟩,⟨⟨⟨Z180,(R (R Z7298 u16 16) u80 80),Z180,Z180⟩,(R u93 Z1286 93),(R u45 Z2336 45),Z3876⟩,⟨⟨(R u1 Z408 1),(R (R Z7733 u40 40) u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1465 u76 76) u124 124),Z2626,(R (R Z4945 u12 12) u76 76)⟩,⟨Z921,(R (R Z1813 u97 97) u103 103),(R u113 Z2928 113),(R (R Z5190 u60 60) u124 124)⟩,⟨(R u93 Z1077 93),Z2159,Z3451,Z6742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6841,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1147 u88 88),(R Z2214 u47 47),Z3566⟩,⟨⟨(R u102 Z277 102),(R (R Z7417 u16 16) u80 80),(R u102 Z277 102),(R u102 Z277 102)⟩,Z1347,(R u128 Z2473 128),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R Z507 u76 76),(R (R Z7800 u40 40) u104 104),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u93 Z1528 93),Z2734,(R (R Z4977 u12 12) u76 76)⟩,⟨(R Z983 u81 81),Z1854,(R Z2998 u124 124),(R (R Z5370 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6952,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1197 u88 88),Z2239,Z3710⟩,⟨⟨(R u39 Z309 39),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1380,(R u49 Z2532 49),(R (R Z4856 u60 60) u124 124)⟩,⟨(R Z561 u76 76),(R u63 (R u29 Z1568 29) 63),(R u102 Z2780 102),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R u24 Z1000 24),(R u102 Z1960 102),(R Z3209 u125 125),Z5538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u24 Z1215 24),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3817⟩,⟨⟨(R Z351 u103 103),(R (R Z7607 u40 40) u104 104),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1412,(R u49 Z2590 49),(R (R Z4922 u12 12) u76 76)⟩,⟨Z768,(R u102 Z1749 102),Z2841,(R (R Z5099 u60 60) u124 124)⟩,⟨Z1030,(R Z2107 u33 33),Z3325,(R (R Z5750 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z7323,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u93 Z1299 93),(R u109 Z2358 109),Z3881⟩,⟨⟨(R u65 Z447 65),(R (R Z7742 u40 40) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1486 93),Z2664,(R (R Z4950 u12 12) u76 76)⟩,⟨Z927,Z1818,Z2952,Z5204⟩,⟨Z1095,Z2177,Z3462,Z6770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6850,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u24 Z1155 24),Z2221,Z3613⟩,⟨⟨Z284,(R (R Z7444 u16 16) u80 80),Z284,Z284⟩,Z1353,(R u113 Z2507 113),Z4788⟩,⟨⟨Z512,(R (R Z7808 u40 40) u104 104),Z512,Z512⟩,(R u93 Z1532 93),(R u102 Z2763 102),(R (R Z4989 u12 12) u76 76)⟩,⟨(R Z988 u81 81),Z1864,Z3041,(R (R Z5409 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7059,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u24 Z1203 24),Z2243,Z3756⟩,⟨⟨(R u39 Z320 39),(R (R Z7470 u16 16) u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1391,(R u113 Z2552 113),(R (R Z4901 u60 60) u124 124)⟩,⟨(R (R Z695 u13 13) u16 16),(R u93 Z1582 93),(R u63 Z2796 63),(R (R Z5040 u12 12) u76 76)⟩,⟨Z1004,(R (R u102 Z1971 102) u104 104),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z5578 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z7148 u40 40) u104 104),Z139,Z139⟩,(R u24 Z1219 24),(R u109 Z2318 109),Z3852⟩,⟨⟨(R u24 Z356 24),(R (R Z7697 u40 40) u104 104),(R u24 Z356 24),(R u24 Z356 24)⟩,Z1424,(R u113 Z2604 113),(R (R Z4931 u12 12) u76 76)⟩,⟨(R (R Z774 u77 77) u80 80),(R u102 Z1756 102),(R u128 Z2868 128),Z5136⟩,⟨(R Z1037 u88 88),(R u109 Z2121 109),Z3335,(R (R Z5850 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7351,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1317,(R u109 Z2362 109),Z3886⟩,⟨⟨Z466,(R (R Z7746 u40 40) u104 104),Z466,Z466⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),Z2673,(R (R Z4959 u12 12) u76 76)⟩,⟨(R Z933 u81 81),Z1826,(R Z2970 u60 60),(R (R Z5244 u60 60) u124 124)⟩,⟨(R u24 Z1111 24),Z2184,Z3489,(R (R Z6783 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6803,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1139,Z2189,Z3498⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1335,(R u109 Z2412 109),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z492,(R (R Z7772 u40 40) u104 104),Z492,Z492⟩,(R u29 Z1505 29),(R Z2680 u124 124),(R (R Z4966 u12 12) u76 76)⟩,⟨(R Z960 u17 17),Z1834,Z2990,Z5334⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6860 u40 40) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1187,Z2229,Z3632⟩,⟨⟨(R u102 Z289 102),(R (R Z7454 u16 16) u80 80),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1358,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4810 u60 60) u124 124)⟩,⟨Z554,(R u29 Z1554 29),Z2773,(R (R Z5000 u12 12) u76 76)⟩,⟨Z993,(R Z1869 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z5461 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7076 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u24 Z1208 24),Z2273,Z3764⟩,⟨⟨Z334,Z7534,Z334,Z334⟩,Z1396,(R u113 Z2557 113),(R (R Z4908 u12 12) u76 76)⟩,⟨(R Z722 u77 77),(R (R Z1629 u16 16) u64 64),(R (R Z2834 u103 103) u127 127),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z1017,(R u39 Z1993 39),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z5690 u60 60) u124 124)⟩⟩,⟨⟨⟨Z174,(R (R Z7257 u40 40) u104 104),Z174,Z174⟩,(R u24 Z1226 24),(R u45 Z2332 45),Z3873⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z7708 u40 40) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R (R Z1462 u76 76) u124 124),(R u113 Z2615 113),(R (R Z4938 u12 12) u76 76)⟩,⟨(R Z907 u17 17),Z1799,(R u49 Z2895 49),(R (R Z5180 u60 60) u124 124)⟩,⟨(R Z1065 u17 17),Z2150,Z3395,(R (R Z5866 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6831 u40 40) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1144 u88 88),Z2203,Z3521⟩,⟨⟨Z261,(R (R Z7412 u16 16) u80 80),Z261,Z261⟩,Z1343,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z504,(R (R Z7797 u40 40) u104 104),Z504,Z504⟩,(R u29 Z1509 29),(R u113 Z2719 113),(R (R Z4972 u12 12) u76 76)⟩,⟨Z979,Z1848,(R Z2994 u124 124),Z5359⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1194,Z2235,Z3682⟩,⟨⟨(R u102 Z293 102),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1369,(R u49 Z2529 49),(R (R Z4835 u60 60) u124 124)⟩,⟨Z558,(R u29 Z1565 29),(R u102 Z2777 102),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z997,(R u109 (R u102 Z1906 102) 109),(R (R Z3181 u61 61) u64 64),(R (R Z5503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7101,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u24 Z1212 24),(R (R Z2293 u76 76) u124 124),Z3793⟩,⟨⟨(R Z348 u103 103),(R (R Z7589 u40 40) u104 104),(R Z348 u103 103),(R Z348 u103 103)⟩,Z1409,(R u49 Z2579 49),(R (R Z4917 u12 12) u76 76)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z1735 u33 33) u38 38),(R (R Z2838 u103 103) u127 127),(R (R Z5070 u60 60) u124 124)⟩,⟨Z1024,(R (R (R u39 Z2002 39) u40 40) u47 47),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R (R Z5714 u60 60) u124 124)⟩⟩,⟨⟨⟨Z183,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z183,Z183⟩,(R u93 Z1287 93),(R u45 Z2339 45),Z3878⟩,⟨⟨(R u65 Z434 65),Z7734,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2651,(R (R Z4946 u12 12) u76 76)⟩,⟨Z922,(R (R Z1814 u97 97) u103 103),(R u113 Z2934 113),Z5196⟩,⟨(R u93 Z1082 93),Z2162,Z3452,(R (R Z6756 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6842,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1148,Z2217,Z3589⟩,⟨⟨Z281,(R (R Z7419 u16 16) u80 80),Z281,Z281⟩,Z1348,(R (R Z2483 u80 80) u104 104),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨(R Z508 u76 76),(R (R Z7801 u40 40) u104 104),(R Z508 u76 76),(R Z508 u76 76)⟩,(R u93 Z1529 93),Z2749,(R (R Z4979 u12 12) u76 76)⟩,⟨(R Z984 u81 81),Z1858,Z2999,(R (R Z5379 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7004,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1198 u88 88),Z2240,Z3721⟩,⟨⟨(R u39 Z310 39),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1388,(R u113 Z2549 113),(R (R Z4886 u60 60) u124 124)⟩,⟨(R Z562 u76 76),(R u63 (R u29 Z1569 29) 63),Z2782,(R (R Z5036 u12 12) u76 76)⟩,⟨(R u24 Z1001 24),(R u102 Z1967 102),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z5539 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7143,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u24 Z1216 24),(R u109 Z2313 109),Z3823⟩,⟨⟨(R Z352 u103 103),(R (R Z7608 u40 40) u104 104),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1413,(R u49 Z2591 49),(R (R Z4923 u12 12) u76 76)⟩,⟨(R (R Z771 u77 77) u80 80),(R u102 Z1750 102),(R u24 Z2844 24),Z5100⟩,⟨Z1031,(R u109 Z2110 109),Z3327,(R (R Z5786 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z7324 u40 40) u104 104),(R Z191 u76 76),(R Z191 u76 76)⟩,(R Z1304 u81 81),(R u109 Z2359 109),Z3882⟩,⟨⟨(R Z455 u77 77),(R (R Z7743 u40 40) u104 104),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u93 Z1489 93),Z2666,(R (R Z4952 u12 12) u76 76)⟩,⟨(R Z930 u81 81),Z1820,Z2953,Z5206⟩,⟨(R u24 Z1098 24),Z2178,Z3464,(R (R Z6779 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6856 u40 40) u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u24 Z1158 24),Z2222,Z3614⟩,⟨⟨Z285,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z285,Z285⟩,Z1354,(R u113 Z2508 113),(R (R Z4796 u60 60) u124 124)⟩,⟨⟨Z531,(R (R Z7809 u40 40) u104 104),Z531,Z531⟩,(R u93 Z1533 93),Z2764,(R (R Z4991 u12 12) u76 76)⟩,⟨Z989,(R Z1865 u104 104),Z3045,(R (R Z5415 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7061,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u24 Z1204 24),Z2247,Z3758⟩,⟨⟨Z328,Z7490,Z328,Z328⟩,Z1392,(R u113 Z2553 113),(R (R Z4904 u12 12) u76 76)⟩,⟨(R (R Z718 u77 77) u80 80),(R u93 Z1590 93),(R u39 Z2797 39),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z1005,(R (R u102 Z1972 102) u104 104),(R u128 Z3304 128),(R (R Z5581 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z7149 u40 40) u104 104),Z141,Z141⟩,(R u24 Z1220 24),(R u109 Z2319 109),Z3854⟩,⟨⟨(R u24 Z359 24),Z7698,(R u24 Z359 24),(R u24 Z359 24)⟩,Z1440,(R u113 Z2605 113),(R (R Z4933 u12 12) u76 76)⟩,⟨(R Z776 u77 77),(R Z1762 u97 97),(R u128 Z2871 128),(R (R Z5145 u60 60) u124 124)⟩,⟨(R Z1038 u88 88),(R u109 Z2122 109),Z3337,(R (R Z5854 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7354 u40 40) u104 104),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1322,(R u109 (R u102 Z2363 102) 109),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z476,Z7748,Z476,Z476⟩,(R u29 Z1501 29),(R Z2675 u124 124),(R (R Z4960 u12 12) u76 76)⟩,⟨(R Z934 u81 81),Z1827,Z2978,(R (R Z5265 u60 60) u124 124)⟩,⟨Z1127,Z2185,Z3491,(R (R Z6784 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6809,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1140,Z2197,Z3500⟩,⟨⟨(R Z244 u77 77),(R (R Z7404 u16 16) u80 80),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1336,(R u109 Z2421 109),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z495,(R (R Z7773 u40 40) u104 104),Z495,Z495⟩,(R u29 Z1506 29),(R u49 Z2682 49),(R (R Z4967 u12 12) u76 76)⟩,⟨Z967,Z1838,Z2991,Z5336⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6861 u40 40) u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1190,Z2230,Z3633⟩,⟨⟨Z290,(R (R Z7455 u16 16) u80 80),Z290,Z290⟩,Z1359,Z2522,Z4815⟩,⟨Z555,(R u29 Z1555 29),(R u102 Z2774 102),(R (R Z5005 u12 12) u76 76)⟩,⟨(R u24 Z994 24),(R Z1870 u104 104),(R Z3051 u127 127),(R (R Z5470 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7079 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u24 Z1209 24),Z2279,Z3767⟩,⟨⟨Z340,Z7547,Z340,Z340⟩,Z1400,(R u113 Z2558 113),(R (R Z4909 u12 12) u76 76)⟩,⟨Z724,(R u128 Z1639 128),(R Z2835 u127 127),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z1018,(R u39 Z1996 39),(R u128 (R (R Z3312 u124 124) u127 127) 128),Z5694⟩⟩,⟨⟨⟨Z177,(R (R Z7267 u40 40) u104 104),Z177,Z177⟩,(R u29 Z1255 29),(R u45 Z2333 45),Z3874⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z7710 u40 40) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R (R Z1463 u76 76) u124 124),(R u113 Z2616 113),(R (R Z4939 u12 12) u76 76)⟩,⟨(R Z908 u17 17),Z1801,(R u49 Z2907 49),Z5181⟩,⟨(R u93 Z1070 93),Z2152,Z3417,(R (R Z5869 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6839,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R Z1145 u88 88),Z2205,Z3545⟩,⟨⟨Z275,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z275,Z275⟩,Z1344,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z505,(R (R Z7798 u40 40) u104 104),Z505,Z505⟩,(R u29 Z1510 29),(R u113 Z2720 113),(R (R Z4975 u12 12) u76 76)⟩,⟨Z980,Z1852,(R Z2995 u124 124),Z5367⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6939 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1195 u88 88),Z2236,Z3684⟩,⟨⟨Z294,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z294,Z294⟩,Z1370,(R u49 Z2530 49),(R (R Z4846 u60 60) u124 124)⟩,⟨(R Z559 u76 76),(R u63 (R u29 Z1566 29) 63),Z2778,(R (R Z5010 u12 12) u76 76)⟩,⟨Z998,(R u102 Z1956 102),(R (R Z3182 u61 61) u64 64),Z5521⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7129 u40 40) u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u24 Z1213 24),(R (R Z2294 u76 76) u124 124),Z3794⟩,⟨⟨(R Z349 u103 103),(R (R Z7597 u40 40) u104 104),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1410,(R u49 Z2586 49),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124)⟩,⟨(R (R Z750 u13 13) u47 47),(R Z1736 u33 33),(R (R Z2839 u103 103) u127 127),Z5074⟩,⟨Z1025,(R (R u39 Z2003 39) u47 47),(R u128 (R Z3316 u124 124) 128),(R (R Z5735 u60 60) u124 124)⟩⟩,⟨⟨⟨Z186,(R (R Z7300 u16 16) u80 80),Z186,Z186⟩,(R u93 Z1292 93),(R u109 Z2356 109),Z3879⟩,⟨⟨(R u65 Z440 65),Z7735,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1484 93),Z2660,(R (R Z4947 u12 12) u76 76)⟩,⟨Z923,(R Z1815 u97 97),(R Z2942 u125 125),Z5197⟩,⟨(R u93 Z1083 93),Z2164,Z3456,(R (R Z6764 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6848 u40 40) u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u24 Z1152 24),Z2218,Z3591⟩,⟨⟨(R u102 Z282 102),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u102 Z282 102),(R u102 Z282 102)⟩,Z1349,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4781 u60 60) u124 124)⟩,⟨⟨(R Z509 u76 76),(R (R Z7803 u40 40) u104 104),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u93 Z1530 93),Z2752,(R (R Z4980 u12 12) u76 76)⟩,⟨(R Z985 u81 81),Z1859,(R u63 Z3018 63),(R (R Z5400 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7017,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1199 u88 88),Z2241,Z3733⟩,⟨⟨(R u39 Z315 39),(R (R Z7468 u16 16) u80 80),(R u39 Z315 39),(R u39 Z315 39)⟩,Z1389,(R u113 Z2550 113),(R (R Z4895 u60 60) u124 124)⟩,⟨(R Z563 u76 76),(R u93 Z1580 93),Z2787,(R (R Z5038 u12 12) u76 76)⟩,⟨(R u24 Z1002 24),(R u102 Z1968 102),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z5547⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7145 u40 40) u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u24 Z1217 24),(R u109 Z2314 109),Z3830⟩,⟨⟨Z353,(R (R Z7609 u40 40) u104 104),Z353,Z353⟩,Z1414,(R u113 Z2602 113),(R (R Z4925 u12 12) u76 76)⟩,⟨(R (R Z772 u77 77) u80 80),(R u102 Z1751 102),(R u24 Z2847 24),(R (R Z5112 u60 60) u124 124)⟩,⟨Z1035,(R u109 Z2115 109),Z3328,(R (R Z5844 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z7344,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1307,(R u109 (R u102 Z2360 102) 109),Z3884⟩,⟨⟨Z459,(R (R Z7744 u40 40) u104 104),Z459,Z459⟩,(R u93 Z1490 93),Z2667,(R (R Z4954 u12 12) u76 76)⟩,⟨(R Z931 u81 81),Z1821,Z2964,Z5231⟩,⟨(R u24 Z1107 24),Z2182,Z3465,(R (R Z6780 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z6857 u40 40) u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1164,Z2223,Z3615⟩,⟨⟨(R u102 Z286 102),(R (R Z7446 u16 16) u80 80),(R u102 Z286 102),(R u102 Z286 102)⟩,Z1355,(R u113 Z2511 113),Z4799⟩,⟨⟨(R Z536 u12 12),(R (R Z7813 u40 40) u104 104),(R Z536 u12 12),(R Z536 u12 12)⟩,(R u93 Z1534 93),(R u102 Z2768 102),(R (R Z4995 u12 12) u76 76)⟩,⟨(R u24 Z990 24),(R Z1866 u104 104),(R (R Z3046 u124 124) u127 127),Z5420⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7066,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u24 Z1205 24),Z2253,Z3759⟩,⟨⟨Z329,Z7495,Z329,Z329⟩,Z1393,(R u113 Z2554 113),(R (R Z4905 u12 12) u76 76)⟩,⟨(R (R Z719 u77 77) u80 80),(R u93 Z1591 93),(R u63 (R u39 Z2807 39) 63),(R (R Z5045 u12 12) u76 76)⟩,⟨(R u24 Z1007 24),(R (R u102 Z1973 102) u104 104),(R u128 Z3305 128),(R (R Z5605 u60 60) u124 124)⟩⟩,⟨⟨⟨Z160,Z7156,Z160,Z160⟩,(R u24 Z1221 24),(R u109 Z2322 109),Z3861⟩,⟨⟨(R u24 Z365 24),Z7703,(R u24 Z365 24),(R u24 Z365 24)⟩,Z1441,(R u113 Z2612 113),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩,⟨Z883,Z1765,(R u128 Z2877 128),(R (R Z5154 u60 60) u124 124)⟩,⟨(R Z1040 u88 88),(R u109 Z2128 109),Z3339,(R (R Z5857 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7372 u40 40) u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1323,(R u109 (R u102 Z2364 102) 109),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z478,(R (R Z7769 u40 40) u104 104),Z478,Z478⟩,(R u29 Z1502 29),(R Z2676 u124 124),(R (R Z4962 u12 12) u76 76)⟩,⟨(R Z957 u17 17),Z1828,Z2979,(R (R Z5295 u60 60) u124 124)⟩,⟨Z1128,Z2186,Z3493,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17381 ok17381)
