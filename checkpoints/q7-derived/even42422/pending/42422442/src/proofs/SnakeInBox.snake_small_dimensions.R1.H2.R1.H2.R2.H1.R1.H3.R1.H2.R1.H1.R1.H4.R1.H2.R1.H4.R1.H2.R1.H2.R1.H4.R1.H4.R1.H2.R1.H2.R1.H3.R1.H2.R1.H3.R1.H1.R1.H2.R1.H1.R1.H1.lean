import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734173611149213724) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 6715398561528040243240) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162573) (lf 639052) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880275) (lf 1044926379994841126) (lf 16577880275) (lf 16577880275))) (node (node (lf 11342520455) (lf 5100822592) (lf 11342520455) (lf 11342520455)) (node (lf 4362461225) (lf 7822239236948668891180) (lf 4362461225) (lf 4362461225)) (node (lf 135804116164807) (lf 140747891343368) (lf 135804116164807) (lf 135804116164807)) (lf 9372063017957162926262)) (node (node (lf 10182981059645083369476) (lf 774704902110019612) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511056563710617616424) (lf 1144009971320061998) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 17114587295) (lf 1130531060959739942) (lf 17114587295) (lf 17114587295)) (lf 3219847)) (node (node (lf 10671546511) (lf 94568603549726) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 1135007169977614390) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863)) (lf 3391821))) (node (node (node (lf 1335443) (lf 89620801503262) (lf 1335443) (lf 1335443)) (node (lf 127554691580040) (lf 9150404808059149271080) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412365) (lf 14227767374) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641320629) (lf 140753058463800) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1155085) (lf 116561319460940) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 954857684640301100) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827037) (lf 747682759824424974) (lf 1827037) (lf 1827037)) (lf 140754200461544)) (node (node (lf 47830836371463) (lf 819740898383806492) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466539) (lf 9372080992216517935150) (lf 1466539) (lf 1466539)) (node (lf 942183) (lf 17181925432) (lf 942183) (lf 942183)) (lf 3277079)) (node (node (lf 1466531) (lf 98966650126366) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 109956263641152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835915945) (lf 1153035862943596552) (lf 136904835915945) (lf 136904835915945)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 11275624488) (lf 11074084997) (lf 11074084997)) (node (lf 7315234829) (lf 954855485617045544) (lf 7315234829) (lf 7315234829)) (node (lf 5839167571) (lf 136353669906516) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618382004) (lf 127556637229126) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 2080497671) (lf 15033172035) (lf 2080497671) (lf 2080497671)) (node (lf 134702859460757) (lf 138550008840236) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321749) (lf 140747891392526) (lf 6510321749) (lf 6510321749)) (lf 9445872513900345131228)) (node (node (lf 118208171532435) (lf 9371846795140289593372) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 98961281613876) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 1130533262130511942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173)) (node (node (lf 8412526037914533249156) (lf 109961766567966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 14227767360) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 90169483231246) (lf 16040943819) (lf 16040943819)) (lf 3309933))) (node (node (node (lf 2617434119) (lf 13087653934) (lf 2617434119) (lf 2617434119)) (node (lf 7449468967) (lf 783720897457799212) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 138004547862555) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775538359) (lf 17181802604) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 663567) (lf 6641539521041959993372) (lf 663567) (lf 663567)) (node (lf 135801968418967) (lf 9371765740242601426990) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 90170355810340) (lf 1826911) (lf 1826911)) (lf 9445881521099734106302)) (node (node (lf 1269899) (lf 138548935098396) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 100060793143350) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 16846340214) (lf 15906676901) (lf 15906676901)) (lf 3391803)) (node (node (lf 8486322024707362447522) (lf 9371909846634584522782) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595131529) (lf 954873077803106376) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324271) (lf 1153035863883120662) (lf 69826438324271) (lf 69826438324271)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 89620667285532) (lf 1106053) (lf 1106053)) (node (lf 3825541129) (lf 95668786282536) (lf 3825541129) (lf 3825541129)) (node (lf 61028331806795) (lf 14227767372) (lf 61028331806795) (lf 61028331806795)) (node (lf 2007157) (lf 108862791794726) (lf 2007157) (lf 2007157))) (node (node (lf 13490266249) (lf 117658683621440) (lf 13490266249) (lf 13490266249)) (node (lf 532525) (lf 9371765739143089799212) (lf 532525) (lf 532525)) (node (lf 1108007568553951430) (lf 137998104985612) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 66528440393785)) (node (node (lf 10537312389) (lf 9297933718055750565916) (lf 10537312389) (lf 10537312389)) (node (lf 516123) (lf 1116988373153202222) (lf 516123) (lf 516123)) (node (lf 193520556818524) (lf 1130537658029604902) (lf 193520556818524) (lf 193520556818524)) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 7379481342685233922078) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734143692805) (lf 1116992771199713334) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015)) (lf 3359055))) (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 1116985074618204200) (lf 11745468587) (lf 11745468587)) (node (lf 6510223439) (lf 14362001486) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028069) (lf 114362363281476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5167751181) (lf 1597516) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864357) (lf 954857684640317484) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 882790748645785614) (lf 1810587) (lf 1810587)) (lf 2072827)) (node (node (lf 10256777044238822162438) (lf 100066027552796) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056363) (lf 100067638165556) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 1130517868833275972) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 88255274378863047984037892) (lf 100066161770526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 5235114048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835670185) (lf 1153056753664835592) (lf 136904835670185) (lf 136904835670185)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 819749701120606252) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 1144006672785195048) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309215443) (lf 9150593984532266614870) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 127557308317776) (lf 2023543) (lf 2023543))) (node (node (lf 43433863667727) (lf 1135030264486920288) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675319574676) (lf 9372080991117006307372) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241820749) (lf 16845537300) (lf 6241820749) (lf 6241820749)) (lf 9335178535360133824700)) (node (node (lf 118209782145159) (lf 1134992876326453276) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091061) (lf 12080234548) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 1130538759688732742) (lf 7047258149) (lf 7047258149)) (lf 3309863)) (node (node (lf 88859811084653856798556166) (lf 1008893184392658974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 14362001472) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 114358739402766) (lf 68726792233005) (lf 68726792233005)) (lf 3285391))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 9150368781461153497132) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364932) (lf 1130493675550572552) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775440087)) (node (node (lf 1225023080049508360) (lf 86871887822876) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1107989974220161174) (lf 963865983540789294) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338079) (lf 11007123492) (lf 6510338079) (lf 6510338079)) (lf 141304359002361)) (node (node (lf 10478164998020038606868) (lf 9372080982320913285148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 1116992771199598646) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 1130534363923857512) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 1384489) (lf 138549069316126) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 1144024264971239496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773485231) (lf 8560036937906308562980) (lf 140203773485231) (lf 140203773485231)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 6715425583125804515368) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 14362001484) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 17181229094) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033287691) (lf 1597504) (lf 5033287691) (lf 5033287691)) (node (lf 12282405043) (lf 954857684640202796) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553853078) (lf 16845471756) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1693419988130267192)) (node (node (lf 14295408773) (lf 783712102170083356) (lf 14295408773) (lf 14295408773)) (node (lf 1548467) (lf 9298113871936450363438) (lf 1548467) (lf 1548467)) (node (lf 141302345490641) (lf 138001997414456) (lf 141302345490641) (lf 141302345490641)) (lf 3547567)) (node (node (lf 15033680028) (lf 8264925058224903012382) (lf 15033680028) (lf 15033680028)) (node (lf 97926681079912863791333380) (lf 9298113876334496874550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 140746615619592) (lf 1908841) (lf 1908841)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 878297596123529256) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 900812289685913640) (lf 15772016811) (lf 15772016811)) (node (lf 6510223433) (lf 16643981390) (lf 6510223433) (lf 6510223433)) (node (lf 136905641205941) (lf 130855037943876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 774704907278172292) (lf 123158389325902) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 1144008871808450604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826971) (lf 10403037198) (lf 1826971) (lf 1826971)) (lf 2072701)) (node (node (lf 14429642899) (lf 85767007764508) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 1008905279020466228) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1130533261996294212) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 125905692598437) (lf 954849988058808350) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044231) (lf 138546787221568) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150634525732254580904) (lf 666609714423037964) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195235))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 117659019165736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 138553498501216) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 135253889826896) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86871016292486) (lf 16912769148) (lf 86871016292486) (lf 86871016292486)) (node (lf 1499191) (lf 9371756733043346669614) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 1130511268676403222) (lf 6241755165) (lf 6241755165)) (lf 14093884496544365527102)) (node (node (lf 1220745) (lf 116558702215196) (lf 1220745) (lf 1220745)) (node (lf 1135011022027194524) (lf 117659824472116) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 7852564517) (lf 1071971070926241872) (lf 7852564517) (lf 7852564517)) (lf 3391797)) (node (node (lf 127005338443943) (lf 1144001175227039774) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455614661) (lf 1144037459110920256) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590573) (lf 1153056754067488782) (lf 139104127590573) (lf 139104127590573)) (lf 3211639))) (node (node (node (lf 11208351879) (lf 954863187500105782) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 810742496027377708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 1130511267736879112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310421687)) (node (node (lf 12013723795) (lf 756690503600504860) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1135002771931004974) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604047) (lf 1130537657895387172) (lf 8523604047) (lf 8523604047)) (lf 1157564759124410592)) (node (node (lf 14832345229) (lf 756691603112132638) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 7896107283534492270646) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 1130538762373087342) (lf 7986864231) (lf 7986864231)) (lf 3195205)) (node (node (lf 57727112241189) (lf 6641602578033813061672) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 117661166649416) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877742) (lf 107763145932836) (lf 131407344877742) (lf 131407344877742)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 819744752982736926) (lf 1597575) (lf 1597575)) (node (lf 92919873962120) (lf 7379517376979811090472) (lf 92919873962120) (lf 92919873962120)) (node (lf 100948774286038799349235726) (lf 17046683724) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329169461) (lf 13288128568) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624254603) (lf 13423370312) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 1135001672419377196) (lf 16308953267) (lf 16308953267)) (node (lf 761931) (lf 140747891376140) (lf 761931) (lf 761931)) (lf 141303956283625)) (node (node (lf 117110136348821) (lf 9297942725255005323292) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 136351119769646) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 138004279394360) (lf 17248821469) (lf 17248821469)) (lf 3293449)) (node (node (lf 417827) (lf 9371729702649489375262) (lf 417827) (lf 417827)) (node (lf 1026937276696404162) (lf 9150593966940080570422) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751456828358694338600) (lf 7674737322161552801800) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 107213658521640) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 9150485872852442087464) (lf 59926403964965) (lf 59926403964965)) (node (lf 1835217) (lf 1144050653250650190) (lf 1835217) (lf 1835217)) (node (lf 139104664330421) (lf 1153049061109858372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 774704907278172292) (lf 14228414548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573477) (lf 9371900847131911159852) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 1071941932995690510) (lf 2056395) (lf 2056395)) (lf 114852565098911132447113276)) (node (node (lf 12282159239) (lf 1116978477548437532) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 7822320306140008218676) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 140754334285892) (lf 1925315) (lf 1925315)) (lf 3473695)) (node (node (lf 99517413499013) (lf 1116979577060065310) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 639040) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 114358605185036) (lf 7315742763) (lf 7315742763)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 95662008434734) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 138549740404776) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 139654620758136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826975031351) (lf 1153055658985029712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206178758790) (lf 17046683715) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633258007) (lf 7896026214343152943150) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353237) (lf 1130534358420930582) (lf 16980353237) (lf 16980353237)) (lf 141304358953151)) (node (node (lf 253979) (lf 123155772080156) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 138550545711156) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 15838961772) (lf 15638241477) (lf 15638241477)) (lf 3178809)) (node (node (lf 100617059360903) (lf 1134993975838097438) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 1144050653250650176) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554371817644) (lf 1153035863748902932) (lf 138554371817644) (lf 138554371817644)) (lf 3342711))) (node (node (node (lf 13356032135) (lf 1116999922186387510) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 9297969755648862617644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 1130531058946473992) (lf 47834326425623) (lf 47834326425623)) (lf 9372063017957968363734)) (node (node (lf 1220629) (lf 9150341751067296202780) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 9298059828740921819182) (lf 66524816023607) (lf 66524816023607)) (node (lf 17114603743) (lf 1130512369261789222) (lf 17114603743) (lf 17114603743)) (lf 141304291852512)) (node (node (lf 10551816850382935736334) (lf 9371702681051725103134) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 614467) (lf 100060793241654) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1152998479547695112) (lf 7986798631) (lf 7986798631)) (lf 3293511)) (node (node (lf 31338833174537) (lf 7822194198753371848744) (lf 31338833174537) (lf 31338833174537)) (node (lf 128656485138570) (lf 138551887888456) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986913395) (lf 17181212708) (lf 7986913395) (lf 7986913395)) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 819744752848519196) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 783718698434543656) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 136347495546956) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 1107976775717552166) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490004103) (lf 10939383872) (lf 13490004103) (lf 13490004103)) (node (lf 385065) (lf 100067101294636) (lf 385065) (lf 385065)) (node (lf 135804653068487) (lf 140754333794312) (lf 135804653068487) (lf 135804653068487)) (lf 9372058511608756486326)) (node (node (lf 10537312403) (lf 774704902915325980) (lf 10537312403) (lf 10537312403)) (node (lf 11511308765289750364200) (lf 963865983540903982) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1843297) (lf 1130533259983028262) (lf 1843297) (lf 1843297)) (lf 3260675)) (node (node (lf 14966579351) (lf 6641611579735509680158) (lf 14966579351) (lf 14966579351)) (node (lf 1728707) (lf 1144014369366573110) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831)) (lf 3457357))) (node (node (node (lf 1597587) (lf 107212987547678) (lf 1597587) (lf 1597587)) (node (lf 127554691563656) (lf 900812289283194920) (lf 127554691563656) (lf 127554691563656)) (node (lf 5436465229) (lf 1117009263874179150) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 140753998102584) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946263563) (lf 622627) (lf 1946263563) (lf 1946263563)) (node (lf 64325255864371) (lf 11543347244) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 1130494775464869902) (lf 1810643) (lf 1810643)) (lf 2056315)) (node (node (lf 47832447049751) (lf 819740899189112860) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 7379517383576880857140) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 891820488761327684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293463)) (node (node (lf 29140078370853) (lf 9150395795362336374814) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 13422362688) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 127552476479496) (lf 128108608430249) (lf 128108608430249)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 11274911784) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 138552693194836) (lf 14430150867) (lf 14430150867)) (node (lf 9150688575524852891828) (lf 134153707094086) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3154370575) (lf 15033983072) (lf 3154370575) (lf 3154370575)) (node (lf 134702322458773) (lf 139649520484396) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321741) (lf 1130493676355878932) (lf 6510321741) (lf 6510321741)) (lf 9445872513900345131196)) (node (node (lf 118209782145171) (lf 954848888547278876) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107741) (lf 12080218164) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 1071965573368102982) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 8412526040113556504708) (lf 9298059819944828796958) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1117009263874179136) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 9529917454) (lf 16040943787) (lf 16040943787)) (lf 3211631))) (node (node (node (lf 4764917767) (lf 1135002771930857507) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 783720898263105580) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206597) (lf 1130481580922486792) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672231) (lf 17181818990) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 106505) (lf 711654507326717980) (lf 106505) (lf 106505)) (node (lf 135801968320663) (lf 95662612414510) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 137999715598372) (lf 6510338135) (lf 6510338135)) (lf 9445881521099733975230)) (node (node (lf 1286173) (lf 139648446742556) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 954863182198341686) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 2097307) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 8486285992611741450374) (lf 123155906297886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 963880277192065096) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438291535) (lf 17181098006) (lf 69826438291535) (lf 69826438291535)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 85767142006812) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 9150368779262130241576) (lf 7046897705) (lf 7046897705)) (node (lf 61028331806791) (lf 1117009263874179148) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329415253) (lf 114360350015526) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 900812293645844612) (lf 123158389325888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 532521) (lf 900814488306450476) (lf 532521) (lf 532521)) (node (lf 999917328870719638) (lf 1130511268005314572) (lf 999917328870719638) (lf 999917328870719638)) (lf 66528440295481)) (node (node (lf 12147990677) (lf 9371720694350722990108) (lf 12147990677) (lf 12147990677)) (node (lf 1007679) (lf 1135002771931119662) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 1130538757541249062) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251)) (node (node (lf 1302685) (lf 783713201681711134) (lf 1302685) (lf 1302685)) (node (lf 55531042086981) (lf 1135007169977630774) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 8560036922513145774088) (lf 16577781959) (lf 16577781959)) (lf 3457359))) (node (node (node (lf 2483101701) (lf 10603749406) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 1134999473396121640) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 1144031961552699470) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028053) (lf 8560226106682844512324) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 42334217805837) (lf 136352529055820) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 1008900880974069804) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827027) (lf 1130511268139532302) (lf 1827027) (lf 1827027)) (lf 2089211)) (node (node (lf 10256777044239291965446) (lf 9297978754052024352796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056347) (lf 900818886352961588) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 13154607172) (lf 1876163) (lf 1876163)) (lf 3440925)) (node (node (lf 88255274414891845003001860) (lf 9150404802561591132190) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 116553870311488) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 639588116658765836) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 94568939257900) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 116559507521576) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 138552827412566) (lf 14430134419) (lf 14430134419)) (node (lf 69827109511283) (lf 129756331606096) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 96217938911371) (lf 16643981347) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098977826827436180) (lf 810743594733699118) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369941) (lf 1130537656821645332) (lf 8389369941) (lf 8389369941)) (lf 69826975227999)) (node (node (lf 7896026205551422750854) (lf 1144000075715411996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 1144013269854961716) (lf 12684992669) (lf 12684992669)) (node (lf 7852630117) (lf 140754334302278) (lf 7852630117) (lf 7852630117)) (lf 3326247)) (node (node (lf 88859811120682653817520134) (lf 10603823134) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 1117010363385823296) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788191944845590572) (lf 1153035863346249742) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309935))) (node (node (node (lf 11208302727) (lf 100066497396790) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 9297942734051098345516) (lf 131403384971407) (lf 131403384971407)) (node (lf 990909030104334484) (lf 1130494775062216712) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905775440055)) (node (node (lf 1204243) (lf 9297870667660967264284) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 1008901980485582894) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376054863) (lf 16845668388) (lf 6376054863) (lf 6376054863)) (lf 141304359002337)) (node (node (lf 10478164998020038606860) (lf 6346436652957855711262) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 1135007169977516086) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 1130534364192292972) (lf 7449944167) (lf 7449944167)) (lf 3506497)) (node (node (lf 2751782949) (lf 139648580960286) (lf 2751782949) (lf 2751782949)) (node (lf 1044949476249747592) (lf 116561655005256) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203773452463) (lf 1153012775078117412) (lf 140203773452463) (lf 140203773452463)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 13087506460) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 7379508369780556333096) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556239) (lf 15033172044) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305913909) (lf 1153049059096592422) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5033517067) (lf 139648916504640) (lf 5033517067) (lf 5033517067)) (node (lf 12148170899) (lf 963864884029161516) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1130531059214909452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956300021)) (node (node (lf 14295670933) (lf 7822203199355556839452) (lf 14295670933) (lf 14295670933)) (node (lf 1548459) (lf 9371900848231422787630) (lf 1548459) (lf 1548459)) (node (lf 15101321425) (lf 138002668585016) (lf 15101321425) (lf 15101321425)) (lf 3383707)) (node (node (lf 303139) (lf 95668115193886) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 9371900852629469298742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 7674728314962298044424) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 810740302842593320) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 7822320299542938452008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15034097864) (lf 16912449614) (lf 15034097864) (lf 15034097864)) (node (lf 136905641074869) (lf 134153572876356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85771370446980) (lf 639043) (lf 85771370446980) (lf 85771370446980)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 16845488142) (lf 1728715) (lf 1728715)) (lf 14020088513050675347516)) (node (node (lf 10671546503) (lf 85767141982236) (lf 10671546503) (lf 10671546503)) (node (lf 4362575917) (lf 12080119860) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 1130534361507938372) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 99517145063557) (lf 963857187447767070) (lf 99517145063557) (lf 99517145063557)) (node (lf 963880284776317062) (lf 139646433067072) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129196200) (lf 738667308461096972) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3228003))) (node (node (node (lf 1006706695) (lf 878301994572759086) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 9150548923247225389096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 46734814781461) (lf 139653010145376) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975260759) (lf 17181573200) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 95667109314694) (lf 16912449603) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772698647) (lf 819750793988456494) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 1130512368188047382) (lf 8389369885) (lf 8389369885)) (lf 115457101795695841518534718)) (node (node (lf 10067542152) (lf 9298113862040845713436) (lf 10067542152) (lf 10067542152)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 140751448006736) (lf 6778560549) (lf 6778560549)) (lf 3424565)) (node (node (lf 100616656707719) (lf 954849988058923038) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 16643981376) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554371817700) (lf 738671706507608084) (lf 138554371817700) (lf 138554371817700)) (lf 3228023))) (node (node (node (lf 13355835527) (lf 963877534855512118) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 810742496161595436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653250196) (lf 1130512367248523272) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310323415)) (node (node (lf 14161207443) (lf 756690504540028956) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 1144009971319963694) (lf 31339772813353) (lf 31339772813353)) (node (lf 6375989279) (lf 137999849816102) (lf 6375989279) (lf 6375989279)) (lf 141304291885304)) (node (node (lf 103914386137229) (lf 756691603917439006) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702584) (lf 109963377180726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 140754334695542) (lf 7449927751) (lf 7449927751)) (lf 3293509)) (node (node (lf 3825541159) (lf 6715389554328785485864) (lf 3825541159) (lf 3825541159)) (node (lf 7181279307) (lf 9150548940839411433544) (lf 7181279307) (lf 7181279307)) (node (lf 139654017663150) (lf 108862657576996) (lf 139654017663150) (lf 139654017663150)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 89620801388574) (lf 1204363) (lf 1204363)) (node (lf 127554691580068) (lf 819747496393097256) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465358) (lf 1135043453861691468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434528969722038816768052) (lf 13959299128) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11476787339) (lf 1144024269602144328) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 1144008871808335916) (lf 16308920467) (lf 16308920467)) (node (lf 778323) (lf 698139315632504846) (lf 778323) (lf 778323)) (lf 140754200477940)) (node (node (lf 7822230220957683957892) (lf 9371729701549977747484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564843) (lf 138550143057966) (lf 1564843) (lf 1564843)) (node (lf 17248821457) (lf 138004682096696) (lf 17248821457) (lf 17248821457)) (lf 3408145)) (node (node (lf 1351843) (lf 6715425577628246376478) (lf 1351843) (lf 1351843)) (node (lf 954873085387358340) (lf 136351656640566) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757367775272) (lf 108860778528776) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3473755))) (node (node (node (lf 78582687194285503361908741) (lf 900827139132686376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 59926403964941) (lf 9298059825442386935848) (lf 59926403964941) (lf 59926403964941)) (node (lf 15034097864) (lf 1144052852273938510) (lf 15034097864) (lf 15034097864)) (node (lf 134705544077493) (lf 114362497499206) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 94568470126724) (lf 14228676692) (lf 94568470126724) (lf 94568470126724)) (node (lf 134702322573461) (lf 117659287601196) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663131) (lf 1130534357884059662) (lf 1663131) (lf 1663131)) (lf 141304224719085)) (node (node (lf 14429642887) (lf 1134992876326354972) (lf 14429642887) (lf 14429642887)) (node (lf 4094074909) (lf 109963242962996) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 13288824902) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 125906229502117) (lf 1134993975837982750) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 136347495546944) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 1153035863212032012) (lf 7449960523) (lf 7449960523)) (lf 3309929))) (node (node (node (lf 1543626759) (lf 900827139535339566) (lf 1543626759) (lf 1543626759)) (node (lf 3154468879) (lf 139649252048936) (lf 3154468879) (lf 3154468879)) (node (lf 12544200348022960848916) (lf 139654889193596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 113038991888536552793096246) (lf 1153056758496673872) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1006739465) (lf 17047249022) (lf 1006739465) (lf 1006739465)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 1130537656955863062) (lf 14832803997) (lf 14832803997)) (lf 141304358887647)) (node (node (lf 1286299) (lf 9150593952646429409308) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 9372080995515052818484) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 16846258284) (lf 15638241445) (lf 15638241445)) (lf 3211577)) (node (node (lf 127005875364007) (lf 116558836432926) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1144052852273938496) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554371768492) (lf 17181081620) (lf 138554371768492) (lf 138554371768492)) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 1144014371850010678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 9371756731943835041836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 1130533257969762312) (lf 65426781003799) (lf 65426781003799)) (lf 9372063017957968363702)) (node (node (lf 29139004465171) (lf 9297915703657241051164) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542185) (lf 954858784151928878) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321375) (lf 936839992360697894) (lf 15101321375) (lf 15101321375)) (lf 141304157634784)) (node (node (lf 10551960965571011592206) (lf 6420241643651337650206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 680003) (lf 954863182198439990) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 7674485120582419595272) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 57728185999399) (lf 94569274638376) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 139651399532616) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 1153049058962374692) (lf 16577896691) (lf 16577896691)) (lf 3506559))))) (node (node (node (node (node (lf 286739) (lf 89620667170844) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 783718699239850024) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344237589254090412032012) (lf 138546787237964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16309182643) (lf 140748628885542) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342520453) (lf 5235040320) (lf 11342520453) (lf 11342520453)) (node (lf 532527) (lf 9150404810258172526636) (lf 532527) (lf 532527)) (node (lf 122609976533143) (lf 1130493675819008012) (lf 122609976533143) (lf 122609976533143)) (lf 2039929)) (node (node (lf 12147925139) (lf 7822194192156302082076) (lf 12147925139) (lf 12147925139)) (node (lf 516157) (lf 1008901980485697582) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 1071947981182058534) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293443)) (node (node (lf 12819095695) (lf 6715398556030482104350) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 954863182198456374) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1153011673687425032) (lf 16577847527) (lf 16577847527)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 954852741804097566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008898681950699560) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1135023662652096590) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576181) (lf 7674737355146901635140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3020136461) (lf 1335372) (lf 3020136461) (lf 3020136461)) (node (lf 64324987412501) (lf 1135001672419475500) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 85221681070094) (lf 1810635) (lf 1810635)) (lf 1024123)) (node (node (lf 10256632915856606773254) (lf 7822239228152575868956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056371) (lf 819754093328646196) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 1130512371275055172) (lf 1892581) (lf 1892581)) (lf 3326231)) (node (node (lf 55528894275589) (lf 819741997895434270) (lf 55528894275589) (lf 55528894275589)) (node (lf 47834058006599) (lf 1117002666804314176) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 17180983304) (lf 136904835899593) (lf 136904835899593)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 1116999921246863400) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1134999473396219944) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309199059) (lf 9372081013107238862932) (lf 16309199059) (lf 16309199059)) (node (lf 9298262528114529304756) (lf 135253218738246) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5301854223) (lf 1117015865977405536) (lf 5301854223) (lf 5301854223)) (node (lf 846776247694688404) (lf 9298276000423524368428) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389402717) (lf 137998641856532) (lf 8389402717) (lf 8389402717)) (lf 9445872513900345000124)) (node (node (lf 100615985488007) (lf 10469605404) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 1116991671688069172) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 1130534361642156102) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 1368103) (lf 86866653708318) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1135023662652096576) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 107761669537806) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244399))) (node (node (node (lf 4765048839) (lf 1144021519413788718) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 783720898397323308) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330671253) (lf 1130485978969063432) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672215) (lf 17181868148) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 663565) (lf 711654508266242076) (lf 663565) (lf 663565)) (node (lf 855784546461073558) (lf 95662746632238) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338127) (lf 882795697320525860) (lf 6510338127) (lf 6510338127)) (lf 9445881521099197104318)) (node (node (lf 10478020865789331144716) (lf 9298275991627431346204) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 1008906378532094006) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 2097403) (lf 16443547813) (lf 16443547813)) (lf 3375425)) (node (node (lf 8486322021408760414342) (lf 9371954882630858309662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 13422411848) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438094895) (lf 747687701855387684) (lf 69826438094895) (lf 69826438094895)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 1008913529384468508) (lf 1204357) (lf 1204357)) (node (lf 7046766601) (lf 9297942731852075089960) (lf 7046766601) (lf 7046766601)) (node (lf 44535523106831) (lf 1135023662652096588) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415221) (lf 1153035864956862502) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1006739467) (lf 1335360) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 94563100786732) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1130512367516958732) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 66528306077753)) (node (node (lf 14295474325) (lf 6715398554930970476572) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558540946620442) (lf 1144009971320078382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 193520556818512) (lf 140754334040102) (lf 193520556818512) (lf 193520556818512)) (lf 3482023)) (node (node (lf 1843359) (lf 783713201815928862) (lf 1843359) (lf 1843359)) (node (lf 46734412128261) (lf 1144014369366589494) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781927) (lf 1153012773199069192) (lf 16577781927) (lf 16577781927)) (lf 3539279))) (node (node (node (lf 4630585349) (lf 1144003926154002462) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 1144006672785080360) (lf 15772000427) (lf 15772000427)) (node (lf 5436448841) (lf 15033172046) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028021) (lf 1153035866970128452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95118293049483) (lf 139651063988300) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325524299797) (lf 11543363628) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827019) (lf 891797947900542990) (lf 1827019) (lf 1827019)) (lf 2056435)) (node (node (lf 10671546515) (lf 9371765730346996776988) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 98961147297844) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 16845930564) (lf 1876131) (lf 1876131)) (lf 3473693)) (node (node (lf 99517413531813) (lf 86866519392286) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 622656) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425576) (lf 7674485122781442850828) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 94568939372588) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 9298113868637915480104) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309182611) (lf 139652339056726) (lf 16309182611) (lf 16309182611)) (node (lf 69827109511255) (lf 130855843250256) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 96217938911367) (lf 16644333688) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820701) (lf 1130494776001740822) (lf 6241820701) (lf 6241820701)) (lf 14093884496544902529086)) (node (node (lf 1237141) (lf 10469621788) (lf 1237141) (lf 1237141)) (node (lf 16980091053) (lf 8265096207105371308084) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 13959913552) (lf 7315693637) (lf 7315693637)) (lf 3195179)) (node (node (lf 100617059377319) (lf 1116979577060163614) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 15033172032) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429720636300764741676) (lf 127552879132686) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 900827140072210486) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 810742495222071340) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 85221278416904) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905775308983)) (node (node (lf 1543675923) (lf 6420223628153316507676) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220062870) (lf 11677466670) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604055) (lf 1130533259848810532) (lf 8523604055) (lf 8523604055)) (lf 141304358969569)) (node (node (lf 85837127663780156267462668) (lf 6420223629252828135454) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 1144014369366474806) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 1130537662727225452) (lf 7047274567) (lf 7047274567)) (lf 3522881)) (node (node (lf 31338833174565) (lf 9298275992726942973982) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249731208) (lf 9298113886230101524552) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139654017663206) (lf 11006312484) (lf 139654017663206) (lf 139654017663206)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 756694358199435294) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 98967321215016) (lf 128104447402121) (lf 128104447402121)) (node (lf 61029271330887) (lf 16643981388) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727329300565) (lf 936856480001851448) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9597722763) (lf 139646432993344) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 11543248940) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 1130533258238197772) (lf 778333) (lf 778333)) (lf 136905775554793)) (node (node (lf 99516339626117) (lf 95667980976156) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 117659421818926) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 1269816) (lf 17248821471) (lf 17248821471)) (lf 3178761)) (node (node (lf 319523) (lf 9150368773764572102686) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 117659958689846) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757368004648) (lf 107761266884616) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 819747502097350696) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 7896107275837910876200) (lf 1417261) (lf 1417261)) (node (lf 15034097864) (lf 17046683726) (lf 15034097864) (lf 15034097864)) (node (lf 139104664461525) (lf 135253084520516) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 94567463469188) (lf 1597518) (lf 94567463469188) (lf 94567463469188)) (node (lf 93091568025196665124454420) (lf 9150539918246993887276) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056403) (lf 1044920335231418382) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444)) (node (node (lf 12282224791) (lf 954848888547180572) (lf 12282224791) (lf 12282224791)) (node (lf 4362575901) (lf 1135006070465888308) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 1130538759554515012) (lf 1892515) (lf 1892515)) (lf 3408159)) (node (node (lf 125906229469349) (lf 1008893184392560670) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035937878814244998) (lf 116553870327872) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020815994978472) (lf 936825693676175372) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309923))) (node (node (node (lf 1543577607) (lf 95661806960675) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 123156577386536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135158293) (lf 9298276029010826690656) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975260727) (lf 1153049061915164752) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 95668115988618) (lf 16913031292) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424767508519) (lf 819750794793762862) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 16845553686) (lf 15101305045) (lf 15101305045)) (lf 141304358953199)) (node (node (lf 1269787) (lf 9371900838335818137628) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 9150593965840568942644) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 140754334384208) (lf 15906709733) (lf 15906709733)) (lf 3522869)) (node (node (lf 127005875314855) (lf 1008893184392675358) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 16912449600) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598572) (lf 107762072190996) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 1008913531129298998) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 7822230229749414133804) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 10402988040) (lf 1761367) (lf 1761367)) (lf 140204310323383)) (node (node (lf 14161436819) (lf 7822176177757792567324) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 900815588220796974) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523603999) (lf 1130511269750145062) (lf 8523603999) (lf 8523603999)) (lf 1157564759124410592)) (node (node (lf 8117414155484147122316) (lf 92369580261406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 9150485880549023481910) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 5239505895649074839560) (lf 7449927719) (lf 7449927719)) (lf 3162439)) (node (node (lf 2751782921) (lf 774711499179786280) (lf 2751782921) (lf 2751782921)) (node (lf 99740291179273090748661770) (lf 123158724870216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654017630382) (lf 114360215797796) (lf 139654017630382) (lf 139654017630382)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 89620801486878) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 7896026211044618059816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 1144050653250650188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028083) (lf 140751447654456) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 5235114051) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 109962706092076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778315) (lf 1130485979371716622) (lf 778315) (lf 778315)) (lf 136905708437736)) (node (node (lf 1237015) (lf 8264952078723155656732) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 139649654702126) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942032) (lf 138005084799032) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457297)) (node (node (lf 1368227) (lf 810734798640676894) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 138550679928886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757233557544) (lf 114358336749576) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 107213658619944) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 9371846801737359360040) (lf 3020201997) (lf 3020201997)) (node (lf 15034097864) (lf 123159530176596) (lf 15034097864) (lf 15034097864)) (node (lf 9298276040563618513108) (lf 8560226107782356140102) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 123156845821996) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956932425629850) (lf 1130537656418992142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224719069)) (node (node (lf 14429905047) (lf 1144000075715313692) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 9150485879449511854132) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 16845946950) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 125906229436549) (lf 1144001175226941470) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 138546787237952) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 17181016076) (lf 16040960235) (lf 16040960235)) (lf 3342697))) (node (node (node (lf 2617368583) (lf 95662746656814) (lf 2617368583) (lf 2617368583)) (node (lf 7449468971) (lf 9372062974519473537064) (lf 7449468971) (lf 7449468971)) (node (lf 12544308438262509879316) (lf 85221681618958) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672243) (lf 17181769832) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122893) (lf 6198817663272125448220) (lf 122893) (lf 122893)) (node (lf 93696104730989123407855654) (lf 9150404811357684154414) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353181) (lf 1130538756467507222) (lf 16980353181) (lf 16980353181)) (lf 140204310388959)) (node (node (lf 1302683) (lf 9371954881531346681884) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 900819985864589366) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 16846274670) (lf 16443613413) (lf 16443613413)) (lf 3277113)) (node (node (lf 127005338427527) (lf 9150539910550412492830) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035269) (lf 13422395464) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 747680005273993238) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 1122313) (lf 1144021519950659638) (lf 1122313) (lf 1122313)) (node (lf 4362461229) (lf 819749694476828716) (lf 4362461229) (lf 4362461229)) (node (lf 65426780905495) (lf 1130534357481406472) (lf 65426780905495) (lf 65426780905495)) (lf 9372063017957968232630)) (node (node (lf 46732801187861) (lf 9371702679952213475356) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023605) (lf 11677564974) (lf 66524816023605) (lf 66524816023605)) (node (lf 17114587351) (lf 11141341222) (lf 17114587351) (lf 17114587351)) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 774706001621647390) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 12214435894) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 78074452492296) (lf 16040927463) (lf 16040927463)) (lf 3293515)) (node (node (lf 57727112241161) (lf 9150359772062875484200) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 9372062992111659581512) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 1153056755543883812) (lf 16443662547) (lf 16443662547)) (lf 3539327))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 85766403784732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 783718699374067752) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 139646433083468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224480056519836713138) (lf 107763280150566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13490004101) (lf 116559171977280) (lf 13490004101) (lf 13490004101)) (node (lf 368681) (lf 9297978762848117375020) (lf 368681) (lf 368681)) (node (lf 135804116066455) (lf 1130494775330652172) (lf 135804116066455) (lf 135804116066455)) (lf 66528440393833)) (node (node (lf 14295408787) (lf 94568469331996) (lf 14295408787) (lf 14295408787)) (node (lf 1007677) (lf 11677581358) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348688) (lf 1130534359494672422) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391749)) (node (node (lf 14966579343) (lf 783713200876404766) (lf 14966579343) (lf 14966579343)) (node (lf 46734412161093) (lf 12214452278) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 747672308692598792) (lf 16040911047) (lf 16040911047)) (lf 3539277))) (node (node (node (lf 1089541) (lf 963859941058854942) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 11274813480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465225) (lf 1144030862041055310) (lf 5436465225) (lf 5436465225)) (node (lf 134706483601589) (lf 108864805060676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5167620109) (lf 622659) (lf 5167620109) (lf 5167620109)) (node (lf 31339638464533) (lf 1144008871808434220) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 137998239203342) (lf 2056413) (lf 2056413)) (lf 1040507)) (node (node (lf 10256777044239291965458) (lf 8264961085922410414108) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1400987) (lf 8264961099116549947444) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 936856485035114564) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 88255274414894044227608610) (lf 819741998700740638) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217785703672605851654) (lf 1144024264971190336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899561) (lf 1153049057083326472) (lf 136904835899561) (lf 136904835899561)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 783720904101576748) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 11274928168) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 123159664394326) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040562678857908) (lf 17181491270) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5301985295) (lf 1135030262339436640) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319574692) (lf 9372062976718496792620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321693) (lf 1130512368053829652) (lf 6510321693) (lf 6510321693)) (lf 9445872513899808129212)) (node (node (lf 118209782210711) (lf 1116978477548535836) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 1144013269854945332) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 1130537660177088582) (lf 7047258181) (lf 7047258181)) (lf 3260711)) (node (node (lf 88858040197222780681601030) (lf 954849988058906654) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 1144030862041055296) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 108861181181966) (lf 1941613) (lf 1941613)) (lf 3260783))) (node (node (node (lf 9597689991) (lf 1008913530995081268) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 738675560167014408) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672183) (lf 1153056760912593012) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 663561) (lf 7822131141761518780444) (lf 663561) (lf 663561)) (node (lf 1107989974220161190) (lf 954858784151830574) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8523620447) (lf 891802896575283236) (lf 8523620447) (lf 8523620447)) (lf 9408965512754617893054)) (node (node (lf 10478164980977407000588) (lf 9372062967922403770396) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 12214337590) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845)) (lf 3408193)) (node (node (lf 8486322024707295297670) (lf 136350046027806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 1135017065582280776) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503516619794991923246) (lf 91270471270436) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 9371729708147047514152) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806735) (lf 1144030862041055308) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727597867093) (lf 127554489745446) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 548928) (lf 2885787659) (lf 2885787659)) (node (lf 3691421747) (lf 94563235004460) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 10403020812) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1693419988264583224)) (node (node (lf 12147925125) (lf 783712101364776988) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 116559910174766) (lf 1564861) (lf 1564861)) (node (lf 193520556802128) (lf 138001863180344) (lf 193520556802128) (lf 193520556802128)) (lf 3514795)) (node (node (lf 1843357) (lf 7822203200455068467230) (lf 1843357) (lf 1843357)) (node (lf 55530505150469) (lf 116560447045686) (lf 55530505150469) (lf 55530505150469)) (node (lf 15503777959) (lf 1044909887320424456) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 774711505823563816) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 900812289551695912) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 1144037459110920270) (lf 6510223437) (lf 6510223437)) (node (lf 136905641205973) (lf 127556503011396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 95118293049477) (lf 117660831105102) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 1116987273641574444) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 1130512367651176462) (lf 2056415) (lf 2056415)) (lf 2056427)) (node (node (lf 12282159251) (lf 900805692213428252) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 98961281515572) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1130531062973005892) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 95119098552453) (lf 86866653610014) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 136347495530560) (lf 127007083520135) (lf 127007083520135)) (node (lf 1049465172316979368) (lf 1152999579327774732) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 11544059948) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 9371900844932887904296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929188018558074372242) (lf 136354475212896) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511223) (lf 134154378182736) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 783713206178758790) (lf 16644595832) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675319459988) (lf 9297969756748374245422) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369933) (lf 137998776074262) (lf 8389369933) (lf 8389369933)) (lf 14093884496544902398014)) (node (node (lf 1237129) (lf 1144000075715428380) (lf 1237129) (lf 1237129)) (node (lf 16980091037) (lf 116560312827956) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 16846028880) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 96218610196615) (lf 1134993975838081054) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 1117015860944044096) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639725) (lf 17181032462) (lf 139104127639725) (lf 139104127639725)) (lf 3195253))) (node (node (node (lf 10134610055) (lf 100066497511478) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 7379508371979579588652) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098995421161226388) (lf 137997836550152) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310421719)) (node (node (lf 12013707411) (lf 6715371533333206204444) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1116988373153087534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815)) (lf 141304224751841)) (node (node (lf 10537312397) (lf 6715371534432717832222) (lf 10537312397) (lf 10537312397)) (node (lf 17114325167) (lf 900819986267308086) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 1130537662861443182) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 22542605918217) (lf 6420241649148895789096) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9371900862525073948744) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983726) (lf 140748494667812) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 783713199668355102) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 819747495453573160) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197523471) (lf 16912449612) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329300533) (lf 13153894456) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11476770955) (lf 963880284506996808) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 1116987273641459756) (lf 12282388627) (lf 12282388627)) (node (lf 761939) (lf 1130538755796418572) (lf 761939) (lf 761939)) (lf 141303956300009)) (node (node (lf 117108525670533) (lf 9150368772665060474908) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056381) (lf 123156980039726) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 2056248) (lf 15101305041) (lf 15101305041)) (lf 3211529)) (node (node (lf 352291) (lf 9297942726354516951070) (lf 352291) (lf 352291)) (node (lf 125908377182341) (lf 123157516910646) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282128667113555558440) (lf 1153029265873731592) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 92369916002344) (lf 4630683653) (lf 4630683653)) (node (lf 3020251173) (lf 109962437656616) (lf 3020251173) (lf 3020251173)) (node (lf 1712328) (lf 1135043453861691470) (lf 1712328) (lf 1712328)) (node (lf 139104664461493) (lf 17181474884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 94568470126730) (lf 139651063988302) (lf 94568470126730) (lf 94568470126730)) (node (lf 99517816152213) (lf 9298113870836938735660) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 1130531059349127182) (lf 1728667) (lf 1728667)) (lf 14020088513050138345532)) (node (node (lf 14429708439) (lf 10469507100) (lf 14429708439) (lf 14429708439)) (node (lf 8389140541) (lf 1144013269854847028) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 125905424130181) (lf 10603724830) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466154191170060422) (lf 123151745400896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 107761535320076) (lf 7449976939) (lf 7449976939)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 95668450885678) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 136350717116456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 138555109113976) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162455) (lf 1153052360450097232) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 95668115988614) (lf 17046986878) (lf 95668115988614) (lf 95668115988614)) (node (lf 65424767508503) (lf 819750794927980590) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980386013) (lf 1130531059885998102) (lf 16980386013) (lf 16980386013)) (lf 141304358953183)) (node (node (lf 237595) (lf 117658213859356) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 136351522422836) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 16846225512) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 127004935774343) (lf 10603839518) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035271) (lf 17046683712) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233580) (lf 114359142055956) (lf 130307833233580) (lf 130307833233580)) (lf 3277175))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 98967589650476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003847) (lf 16845438984) (lf 65426781003847) (lf 65426781003847)) (lf 140204310192311)) (node (node (lf 7748434236364146507923) (lf 92369446043676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 109962840309806) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101321431) (lf 891803996086911014) (lf 15101321431) (lf 15101321431)) (lf 141304291885280)) (node (node (lf 1302559) (lf 9150341752166807830558) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 9371846809433940754486) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 7674476113383164837896) (lf 7986798663) (lf 7986798663)) (lf 3227975)) (node (node (lf 7046766631) (lf 774711500119310376) (lf 7046766631) (lf 7046766631)) (node (lf 15772246155) (lf 136352864600136) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 127554355527716) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 107212987531294) (lf 1597579) (lf 1597579)) (node (lf 1044928033423917192) (lf 100066832859176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 1144052852273938508) (lf 1712209) (lf 1712209)) (node (lf 136905641320661) (lf 2097208) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7453250302387237781643) (lf 13086867532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 94563235102764) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 738675560569667598) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140754200477928)) (node (node (lf 47830836371475) (lf 98966515908636) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056383) (lf 9298276001523035996206) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 138005219033144) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 1400995) (lf 810734799445983262) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 139650191573046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 8560226073697495678984) (lf 136904835915977) (lf 136904835915977)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 11274616867) (lf 10000343173) (lf 10000343173)) (node (lf 7315234853) (lf 92364211847208) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 1153035867104346182) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 2080497675) (lf 15033720928) (lf 2080497675) (lf 2080497675)) (node (lf 134702859460773) (lf 136350985551916) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810525) (lf 1130538755930636302) (lf 1810525) (lf 1810525)) (lf 141304224653533)) (node (node (lf 100615985488019) (lf 109961632350236) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 9298059832039456702516) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 1130531063107223622) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 8412490009117514285188) (lf 900806792127774750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 139646433083456) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 1153056753933271052) (lf 15906726091) (lf 15906726091)) (lf 3244397))) (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (node (lf 3154436111) (lf 6715398563727063498796) (lf 3154436111) (lf 3154436111)) (node (lf 134704470319301) (lf 2056219) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775538391) (lf 135255768875116) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 122889) (lf 6420178592157042720796) (lf 122889) (lf 122889)) (node (lf 93696104730989123407855638) (lf 9297978763947629002798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232471708) (lf 140754333909014) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445881521099734106334)) (node (node (lf 1269907) (lf 136349911810076) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 100060658925622) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 16846323828) (lf 15906676933) (lf 15906676933)) (lf 3359035)) (node (node (lf 6715398561535624495238) (lf 117658348077086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455598217) (lf 1144024264971223112) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 114359276273686) (lf 69826438324303) (lf 69826438324303)) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 10939367488) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 385069) (lf 819749695416352812) (lf 385069) (lf 385069)) (node (lf 12618104422856248672278) (lf 1130538755527983112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9150697582724241866934)) (node (node (lf 46732801122309) (lf 6420241642551826022428) (lf 46732801122309) (lf 46732801122309)) (node (lf 66524816023593) (lf 1135002771931103278) (lf 66524816023593) (lf 66524816023593)) (node (lf 14967038111) (lf 16845684774) (lf 14967038111) (lf 14967038111)) (lf 3195139)) (node (node (lf 10551960982613777399822) (lf 8264916051025648255006) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 1116992771199696950) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1152999579059339272) (lf 16577798375) (lf 16577798375)) (lf 3375437)) (node (node (lf 3825541157) (lf 9371720700947792756776) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 116553870327884) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 891803990382542886) (lf 16443662515) (lf 16443662515)) (lf 1597475))))))
set_option maxRecDepth 524288 in
private def p26327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3da62ae8f768f3306547b447938f261f743cc4f8d80e63b32789c5470ad6165a765c5bd0daa17b23ecc5bf09791f5603c8eca8907120c7c6448786fe01dc24383b68fa3139c78940058ae200123e2c7d50f891ec6120854d08063e4a3afc05901da1c82392c01b01b11c8616d847d0e423db2094c7f30ebe0c32002c5b70cb61f443ec87e10ec61ec43928523000a04a27d6c5a70a813eae1a282cc9f5317ec33c4fa78ae6105c1d34fa58a6e17c27d1c2d31ed93b060ce8ec088e719b4175446f88de128c2394fa18cda123a1cfc37d073d3e7e29385f09f3b15fc2d64f9b864209c27ccc5290cf13e5e16981ca9f2b0df4024839c8af306542bc4f938b6e17327c8c18101a13e3e1bb82db1ebe3db47b5cf6b0ef11c5e38b807e9f1b120425e4f8b830e03427c4c5830b593e1e32e85409f0b1f843d8852283cb06740f24f838ef2179c3cf87ca8173006c05c4f3d832a015c2bcc5791e793e062de85d69eff09842f34f7d86ea00b41c94f7b8b7a17c27bcc57d0be13dde2fd86bb0c793dd639487349ee708c41964f7182e6046a7b7c1950af20b6c0e54f6d832a15ec0e547bd8f7a1d2a7acc2d30d1a0aac3a28f589ed71e7c3a44f6984c207223f4c67b0bd21502248c37f07aa1fa2247c48f0956124276bc0791dad3d9e221848c9ecb17ec2b185408f5f0df43d74f63808a05bc7a34f6185b63d623dec7630f7a16527afc57708fa0ea27aec7bb0e3301fc176c79f0e310bae175831905d900d60c980349eb306547ac4f5b832a0b540fd81cb1e5e166a7acc56f00c2072a390c1290e8e0ed63e48720859f01cc1da42cb859e0c441654ec180f23b02783c13709fe123253cc10d09b611b2323c33706620ccc53c46418cce3c1a2edc6470a5219022ecc5db0a4e17627abc56d0b31118623084bc816302540584f558bf618fa7a9c36705c93d467248e4f0d1a386a7a7c11905913d3604a80b48d031aac35486f48cfb19f4298868083cf16340f34f4b81a608ac04a82548eaf1f743ab4f498cf619e4171848a9e8f02540594f4582c2056c0594f43888a181a3e7c7e10f9d3d0604a80d09e7f067c11580249e7b0b540e54f3b802e150279cc57b074f0ddc1d34f3786ee01941d44f3585220cb2799c19d0b121502798c59703923cbe2f987b69dff005477f4ccb9a3a0a9c66547e980860e7a300c5410d5a180425e47e58afa16b2384c7e50e121e8c28447df866a0dca3edc7e90d1e1c2e38587da87230dd41c847758fbe1dd20d4c19303511ace35286b29e531ab47944f2d86ea151c1e483909e5717c4114832c9e5317f425e4035854e152401a81aa8e8b0c0c3a287df0eb13c9e31c86c49e4b0fc426184049e4704dc27f8188817714041b886e4816f02dc00580ba9e431aac27e86770dc53c7e0ac8361019205fa78ec6350c46150278dc3410b921ada78cc7a90f561daa75dc6a909b218ac364470188fe3aec39b46c78d521b1436385fb0aba150237fc0070e021bfa78bc5c107f10ee603b83b89e2b1aac32e86e30956181a789c50b0da23c463f887a087730dfc243858b07713c3e1b786e69e1b156c10985ae9e1715ac2cd4f098a9206a2783c36b0dc13c1622f846309793c0e28181909e03026c13480ce9dff006c0684efd85320cb277dc6330d393be614882e69def145c21c4ef58e821d6a770c15b1dc11b9e35586e68ebb1f243ae4ef386fa066c02780249de30f4c7724eef9dda166265cccbb197212f2776c7410f713bae2b3804f07391dce3cf87728e831f843a04ee983020352773c3d71dcb160476f409f82c2027a771c09d01a13b8625e831702e90ece1bf83b29dbf0dfc1da4edd8b0e163c1394ed786fe3b5a769c1af00491cce76987329db7177413b47f988321c3439c47138e261cca3c5c7f90f153b662de85ec9daf163c1da4ed58b1a0792769c7f30f413b46083811100493b3e11482768f13139426384190e261e22766c37f07713b2e1bf858f07713b260ce858f03cd3b1e60986eb182d3b163f987888e3f1f2438f47bf8faa1efa3aac5fb0c791c4638887549d871aa436347718fc21dc2760c58f03c93afe39487a28e1b1c343c547138e261e842854ebd9cee1e8a75dc70b0f253ad675a89bc9d7316a41f64eb78ea61f743954eb5831624f2759c2291d193ac62d4869e8dc31aac3704eaf8ee21f843dc4ead82ba05840684eab8c220cf435a4ea98ea61f743f445b5845209ca2d9c5b30a4a16d2753c5310a6e17b2752c5250a4e17b2751c70f0fd93a8605085c71d313a7e3f887e29d270cec7494e9d864209ea74dc19f03420cb274cc22904a53a5e1448a9c9cfb1a9473e4e9580ce022c00580d09d271a9426986110d693a4673f83729d1f1d9c394c7e70e513a360d6834504991d463f387509d170e041c184bc9d13110422e4e8781f218242364e8585223a0e114834506593a060ab84d302d139fe73b87669cfb134c35a47af8ac60e7a2fac73f0be71f7c3a240d78be614bc2fa40d581aa004c06b476d8e221db237ec6fd0f5e148a3fcc7cd0ff139ee221846c9cf306cc10f4e778fce1f9273ac7651ce71fcc3994e718ff61cee3d5873a8fe31fcc3f84e6f8142094a736c345049d1cbe3f887f30ec91c3e387872e9cd713942854e6982ae131c19a81688a1f0564274835902f9143660a84211861125628784950a19) (q (ReplayFast.packedGroup 6 0x417e738817ea0bb161433c505b89e20fc482a50598142171c12950578bca1b42754cea905654156368878b0835414e190824ea0a3110c234504f8996183c35a47f78c1e39f2347c68f0e161fda826c6590d9d412e1af90498c9e1b3a823d043080905b607e816ca08b3a947e350438f061cb2820c58b1f711e163c287eca07f0fe425e47eb8fd61e0c203503d88d20134793503b8a6e174a81cc11d0c920ba281bc1cd04e140d638e8738a067156c805c041037d0f6e0ff900a876f0f6c1db4ef583560aa477a50318af60722817c0ef05391c960c0806f0e4a052a816c4f90dc540ae0398fb68a9f115c2a74f6b88ea0b447b54ed580e23b527d2c5311f4940a602381bea037159c80d50278bfe0a727b8c0451ee14096025856505860702242c4851d99408e2a4900aa043159c02783a09e2f026478b45c38ece0dca119c5c30465407e29b85270c8540762a4856b1ff2402a80dc04f073d406600583f8a02f0f447ca4f5d8a8e3d742cb474f8a8e1d3a7c8c06f1f211ebe2ac83dd1f291e6602687ae8e9f0e4c1c884c90882101c3c1874e8aeb15d43cc4ef180f23bc20d5c2a9035540562ab86990b550f5e2c083d6835715440d5501382260b22808c29105d13bd677a8302819f01bc06743d787ae0b3a7fac0751fe9403e2c781e2a01b0f0c2cb500b806208f40d45009806e0a9c0d541cb80c20b4c0e550078aca0702802c039077e06ac7768f56a0070a441b382e8a00312842464fff822639ea7fec13101ed3fee2ad81be9ff31d043dc85969fef0a5c1744ff58b06156c7f9c1e503c607043b181be9fe3159c0e04fef8636094a7f6c567037d287617582d314393cbe2b78f2e9e131b54784474b8af60194130840b0e953b561368ed49eef3ddc7a44feb889a180c07b4fe98f4214227f3c5090e0e1e8a7f2c29105893f8e14c8f429fc308c42a04fdf8aba1a827eec2630bcd119e23383a09fb714bc2e94f1b8b0a3c6a796c3fd1e593f662bf86950b593f5e1b5832c9fab150c2c94f978b0e3b327b2c0611f2d3cbe7978f649fa7151434685989e9300cc7a4454f8a9e0e4a7b5c1cb1ed60ea27e8c25f03913f3e0218559073937066e080e11be92c0e581812315ad3f3610a806b011516762bf86951f51166e39e849e87370e741cd856308d9147e2ce851f0b353f2e3db85929bd337a46f647af88ce1eba1d9c06d07651f7634587dc876f01b41db4fc982a211b27e3c57d0b5d3f162bf85ae9f8719fc33c83691f6714040c44fa381da1c827c7c5550b5d3dde7578f5e9e5f3cbc7af4f698eca0dca7b2c05d04be15bc0e44f5f8a8e165a7adcf6b1ed93d261ff8f2c8e971d2c79c4f318a8a1a342ce4f278abe0e72792c36705cd3c6e75386789e133a9c7bb477b8afa3b623a5c77b0e9607226f4c20b03e637a276ac58903c53aae6f983bd1be11c7e38f80068fe71f142f343b78b020eda3f4c4c70a1103ce74580f28fcf16143f447e18b1a3d223eec56f1eb51f5e2b78f308f9b150c7d947c98ade3b52390c0650e411ed61be8f648f6701947c747ab86ee3d7a3d4c0651f45064e0c98f088f3f1a9478d479d8d523c9a3cdc4211e4905a60ab816882f305640bc417f82b205fa35cc6a50d71069e0c981a68357064c0d5416b82ae05aa0b6c15702d905960ab816482cf055c0b3417d82b205f20bdc15902f5071e0ca81c687530ddc1d441c9832a0722366c6a70d991b4e35386d28d9f1a9c36747978d4a3aaa35ac6a50d691ade35286b68da31a9c368476f8d263da239ec76f0e791cc63b787308f2b1eac3d447858f561e121fac79f07e91c163cf87048ef31e7c3bc47238f3e1c8a3c1c7cd0f051c763e6871c8ea71f743a947078fce1c1a186c7e7061900ee3f3803a8f031f9c3c0474d8fe61d323bec7c90fad1c0e3f087028a471ed429147618f66148a24fc79d093d1d3e3cd849e8e9b1e5424f47078f2e127a1fac77d07e90c363b0830c844f1d3c11347038e9a089a01dc7070075001e38180068e0b1c140034fa780be3e9a7b6c0651ed90b3e1bf82ce9e871ab47a14f3980ca3ce2791c15d1e453c5e1c08f169e3f13cc78f4035840e00d2786c5831e193c060388f0081ef057c07b46078d5a181a119c19f04651b7e35586de8dc71aac37146e58d561b920f1c19d03c507860ce81e087f30e041fc417582b605d20e1c19b038507060cd81c0837f066c0df41df833a077a1cdc37d07350e861be83a08b8b1abc2e246c58d521b12361c6a90d851b0635486c0876f0dfc1db429d83420a72227c383089d06260ae81888d931aa43644e7d868639f21cec37d07390e661be839885c701d417144878b16121a790c36b1e4102ee35580ba9d9301e47644eeb86fa3baa7e0c32106360b9a7dfc26d01ad3ef622184889f7704b401242578df218ac37b425184a20c4c12b4edf87aa3b7a7dcc06d1dbd3cc60fb8f309f6f161c76f4fb58b7a174a742c55f1f291d8e1b38e84819f0604067474b8ec61d2a7d9c20b0b2d3e5e0fd8f969eef16147bb4f31832a09847984fb19e5e165a7acc4fd1e1d1e4e0fd8f5888ff127c3c9847e9dab07ec34585791e5e1662171c19d05c63b527d7c4590f461e3e3f3878e88cb00b403f40f39e5212f4079844e88c31194230439386ea0e4a0e5c19503953e5e0ca856f1f2d3dde36a867883cf01d40ce82e303cd) (ReplayFast.packedGroup 6 0x28a238bc5bd0e2b161c2f644bb9f6207221eec62b0d89014e0298c75221644f47a243a9829e12320d4c0390aa606a2191c0711e81014e88580531e89064e00c8f3a82ab16f418a84a9064503661ee8f2680a7002488e80470092009c633815500a612ec1d4871700b21c640c987d700fe036438a8775193d064e004911d008a064a38cc0df1949036606c87190e851c5e06f8cac8977002488e80492221014e02987170b0600446ac85550b7a12ec79947178e9e003c0088d5900a6155438b800921f6037c650474f82aa002488e804900a6319c6ac81c500ae44443a790fb1a0a1f0438a85f30aea07242bd8d428f83009c03f474f801e00442aa87178b7a15f42a084bb8ba616f40078011062a12a42f683239d960c8a0aac05300123b9c0738d4c81b3154c80440539ab2442c02983bb1d0a443c06c405380a60366885815d1e8a002406f8f411969014e029910b01b2055425d871702aa0dfc89787c100921f5a25dd10b00a603640aa837f097644bc0248c5c8977442c02980e701b205546ac815f02c23174779874f1bea354467d85490975317675687d781be32a23a7c55f202d036688580d902ab00247a240d982aa014c06c87179ab20c9c18e90f5224103660aa85471d5a037c65080d90977015c3eb415580a60dfc885912f008e12ec03c807d064e0c747568154897701e43e080df1961064e06f8c9a82ab09dc111900e81b312ec25884a9096e3ab465c4053a216055402980271e89014e0ad816101661d3c023800918ce08d402987410326037c88f40538e2e05840ae805900ae014c67b80d919591d3e0ad80b6882b15742eb4155a21612ec25884a9096e037c0738ce702aa32e47a283a980123ab20aac56d18ce056c0aa8f45016e009c0248047046a33942a48ff882ab15b402c80a118ce05540ae802d1e261ee43db87710eea0e9c1d4841508223d143a780091e823172673cc6702b6350c7a29137016e009c0238d23046a339c7898eed03250c8e258831d064612dc30386bb0dc5327e64f8fa719dd33861e88f2698cf35640f48c67221631b60238cfc98cf33a46708c6d18cd33f62b0824b037d33a668a8cfd00d607a488e81ff21f233a267ec1f319f944f6004803d223944ee1f2808a9607099c20b8b03131943e612590f8a27316142f8513780923d1289ac327062a056c0b080b3016e011c127513387820e9a898c03d011544be0af8161033a01e4012512d89ea05fa895c4d306861ada894ce7506e5403e03c900ea24f134c35b512582b605740c84ecb9d961b1a891c26115b51c7e17281f305a62802080c71f020144862c38f7aa21b1994244510b991e442c88e8067221a323a88fcead193d447664780dd1d5a32c21d9c48d07650f7e2af804307be0e7287cc04121f1446e09e866d05d13de62de8f78a1f70c9c18e90faa23308642d75117833a086288ac61d0c0d43ee13990fa99c308041048ce0a22715f42f651119a560f0469d510f879a34aa886c0dd1961442e0718c74a213161476550238406408a883c059075144162de8f32a20707e403f4a1185aa2842880c24115451f060b0815d01b309b406c47738f821dcc1c84c6d83fe31b287fc0d104ed43f627490c690c309844304d05a1fa098c12f8d04a1fb12ec25884a9096e32841308cb8a1f705840ae80d8a1f3057c0b081bf033614ac01250f786b20dca87acead04e143ce2c88220a1e3080c7fccff903251e7626c83490f3943be055816aa1db044c0a950eb87060dfc24550e98abe1574234476989fe19b40a3848c8eaf1d5c3b450e78d5e43962e084bca1c7067c0ce8270a1c3110c23550df8986426a86ec6250c6e150286dc4e720923c4428450d987da0f9c2c08ecca1af131c861504986be412286ac4c72186434e75f8508a1a310a427290cf898e430c866cebf0a15432e062842902fe43263998494895b12cc256848ca18f05fc862c7330a11430e19f80a502d538f627384e9137938ae1b886f89b3f38ac6cf83c11c7938e61e583c91b4d365e7168d97079e38e2860c34f0d893c5e78b84bca13b137484e50bf82160b2a0e7c1cf0431074e0e98218a17b0dbc13cc66509fa1b8a13ac279063609d285dc4410e99429e0e682ea967b19dc8534b23a1762cf417c8b22a1770bf41788b74a173043423550b7839a42d67e08272a16713e437690b186de1b92857c7830e7142b6308861317d907862c681e0a15713143cb50a9889603da853c13d05d142961b284f50da141a607c90689db702f476d50a3839a09ca850c5650ac21b22824c4e72091427e1af86cea13b0d3c761479f899e1e7a754c6191d51426e1f88406a1331bbc31686c49f0315747c0509783b23d4a84ac35b20eb13b483a509386b61b3a848c7ef0fed423e19e86190d6941fe26b834d09f21bac1b58ec30dc61b942e7907ea11b08a41b78276a1173b541755089835a0b12843c29105911e4631590848e231c443c85085869a1bbc26b86c4a107044c2364ea9867a3aa435a47378eae1cda840c563073941fe2c286c6a0fb1fc4368507b888e03da83cc7310f2141de73b86b4a0eb193436750738686134c2e386b6a0e3042c164506f8d76093a836c1ad058d41ae221848aa0d31824164506780e20092832c0810445091e123832d053a14a481d4b398c1e184459c50638f2a1412830c3650d9e))) (q (q (ReplayFast.packedGroup 6 0x47761b291dca3e70a441724dd19ba2037c6d4514f80d2453a8a2c343228946861a184d323411b5e33f86d720d547c6637820b18f133062bf86e69933193c8264c819982320406d8c98a3df16b43f2857f0dc147b62bf867aa1230d0c7408731212146b627783651aa2048c8d651eb8a5216b28f4c5e518590ade15b832ca3cf16a410f5059868641628f2c03d0499477611482710b6a02f42ee91dd2259478e13b82710b12478603581e4a3bf1ab42a051dd9ce242928b2c36f22c9476e3338ce6a3b302bc12651d58cda47460a382e8a283136c8a04fcb899e100435b41e18dfa3f2a0efc1e11d92077c03a848ea2c70a448cd87630d5a47528a2ce811cfa03e48b15065866e1ad267dc6770dcd1ace8a286b32292042c8ba8229069213740ba80af015a47443128637227a06b4162824f03420a4c2e788c30a8233ec8328024a3a3042c1a491d0a0cb15f48325145a29245d489e914512b208a42e383351d1a304c0508a0b09a21cb43c1909b1859475e27886cea3ab0a443b183670d5e423a8e9c63302260b2a845c34521160b128e8c4dd217e05d412586c8a2cb17ac2f49164a39f18c40da82caa39b108c61651cb86ce057409a8cb1065a09a43a751c99eea282a8e3ce8b0d8d47167ba914aa38706cc16251c183660b2a8dfc36f0bd609cc8dec58d22851ace3598c50a377073465851b99ce6452a8dbc3351415415e27890568d671acc8a451b586b2452a8d9d1210ff946c609d83ad091d33ee18c832119f546be78891ad9ce205f281ccf11207205f28d5c1130526463a8d4c14f0e9d46960a7874f0321468e0d091668d670d1419b91a52346042c89e81ad0d66062c16289e305222e5c8ccc35b2331469e8528edb22594696629917504520d1435886ab06de46248d1815b1d3644f48a288c3035a3a3485f80af0aba32942f485d2a34745d41148337227a45144ac8e8d0b8e134c05091a18d6e3a8c633519f8e1e282a82cce770e520d142698ee718ce1adc1909058a33b1abc116832ca3370d140dd8631058d456627a9158a3331f8c3f791979a2a44827ddc1331f754656033808a8d670d140d686b2a32705441655191837618c4165518f825a41ea359c2c5059632a430486b2a31b110c53c518b86c205fa8c4c15f05263a0a8c1c4d30686460c0b45171819a45c28c3c1b9021e0b2a8bdce0d1bc20b4c70e47858f3e1e148bd518581860d8488751839d4639f28c0c06d02a53c5e0dc8f4682e305c478b517f8c7a0b227a7c3471e9d45f673a817e8d67171c359517b899e1724898517986ae0d644c851778b523fea8bac285162d3e7e2928f9ea2e70c8418982c6a2e3032c012516f820a00928b6c5a90d4145ae14a8606a2d322fc46185409eb319947ac5167852600928b2c3451d063a6c14a8540a2c7182416651378cea44da8b0c27322ba09da8afc22f04f53f8674d8fe10659457603881e4a2b70a541965159818605fa0bcc12302f1455e29485250cfd455684582cca2a70cb474d822d0a81454602483a0a29f019c3a7514d87da0f940368ecca2970314279817ea2930a2455e514799ce44e405d5145868a0a1489e8b17035a41a28a1c50106e21b9a8a0c11902e944fe2f58540a27b0a2c52a51378ce21502899c1cd01120882898c0a92137108c84d512f86aa3a42890c76d06e5447e73e80f90c1211ba887c4ef02fd440e3b38729141543ee1b4832ca1f308b42e250f5824613bc0be50ef868a06b465482cca1bf044c23750cb89a6430a860c291026a0ba2847c5410cc2076c173508b86420952841c2b704a91986330866b0a8141c6044906d835a088a834c229049d1f4635387d0a00b1394865405780ae440a2a9c553200940362b6900c9feb084c7fa4f7787923dda797c3c91e5d3c9e3198f269fab15ac7ea506780b244ca59ec36b1679074e04081d2a0c3110c85c50538842437a826c4f520c140de1a39070a0670d14836501d840640727e8c05d1fa1089e0cb82268e07065c38143f586f20fd27b8c33f1ee13c4627a8f109aa30d7c6a84cad869232b2633c34318cd0f6603683d8a0630194818454f8996423a01bc0370a9d1eae03187aaa02f105c2b982630b6e179a0c2c56103091d0e15d874288cf158c233500986fe44ba7f6c04f1fd93fe626e90c09f9f085c8194fb387c23f3a7d8c3651ce61fc427a8f1102fa192408e848c9f0f0dbc2f581d10b693dc626890ee9e773bac742824c822f045c0ba4f2785223d3a788c3650d9d3b9e1a184d30e5239dc0b490691cf93b2e1a481130c720b226acc1cd1ea53546276904c9a8713e41b586e29a4713348614d1589ea39cc3f8817d05ae1b3a505c4d114153416273850899fb18cc2364cfb852632923f4c4e30fd1323e6488c8f09791c06380817c820314041b886e7026a422c3a7408d811a00bc0804cf78a1233be78886ce99d30d9c81b4ce78a020dc4371449f87e2132424f4ce5894212ac65cc633210532d678c850a996304d41b482e4995b18b43614ca986420c440d6824e994b09cc13b809520cd32861a29053058d327e1a281ad20a641b264dc337209d319e269816a98bb199434d4a0b814e05aa3ebc6631f0d1f0657b828517451d3e1b88fb2830b011c12581c282e706141b780d4817301140b980b91ee11d0e077902687b30f648984467809a119a38cca0b050a) (ReplayFast.packedGroup 6 0x3a6c4588e99049a173c0d788670d7e1c5e767925304e11afe359815d06da08a4354832d004617442e78e9b019645c41fc8439239a4ac407a80f10a8207442d085b50e2e161435f83dd1cb638346f08e551c7e48043d983bf1c59219e1b68229039a33a414b88670b6922c6359836d045222c45a68ecf04e2074466f85cf0bd9337e114836d04e20574354832d20d206bc109821119be02cc00d829d0c061a7266fd0270e8603c40a94b4d916205741b682290d520cb43598b4d0b6a3a9c943829c969b032c359815d06da08a4354832d00463a6c0e892b920d2173c2e88439239a3d1c2a083f9249a37d402480450c0a2d3435fc6bf19bd2d361ee8e591c5a376422b88c9855e2d32458c15d06da1aa474d8229065a073467482970b6a4adc433d1ff22e12036406886690eb495476748678dee48e49558229049a06c474c836d087247342e98dbb0b7a038c68685b4901b48e495588b11aa9170e40688671116232443a833b06b63a8417885c2a573032c0d780b29aab230c37b92ab06da48e411486b3048e3b3c1388439239a3a9c7528dcb220a037c8348d0d84223682123c36d02ba3d1c21c91cd001a06bc6aa824720d1337e0c384bc8ebf1bdc66f8ecd0d061a7c2d482170876109c6d08dd91c1a396c71f875f1bc1337e27f815309160224815472186da05747b9832d0bda34342c28587030235cc6a5872119bd4ac6356829b065922c61b682290d66073467485b50196177445892b91d3209342de819b036206bc95848b19162219c44588c909e20d6c36887fd10194ae61148ce9039a3d1c95bc1af007a0862011c53d00460a7295ac01b001a02ca959c24d25520862958c661028a429a367c35f09e21b3c3278c4ea49b17fc813924d250f00347a346b9a0d21b0c76181b10bfe4a1a095c331254d049e2e386090d71000e0958003024d4abe9348ea30a9d1ff61a187fca55b06bc04282228ffb1fd43fe91218e6e4482955d17517990f7626c83dc88370fc4211841aa3d347a46294eb781fa3ada8f4d1e9162d4aa601e80b2a54f0d6c952c2fd06e54a8e3b287f120e94a8617882f916a92e6617e8b98a53f314c6a88c46a53b1b5485352979ce61fc489690a5017a4a5a94dc2f1172d1b4e94b86d2a53318ac34d52978bba09ea94ac1350e9d4a4e2fd867aa523134484d4cfb86d633ea159c0fd0c260aca947c5810a814a3631586a0a51718ac36051db8dd2476a944c00901a5362e1b48d8aa50f136432152858b520882941c11d05634a0c674423984720ac2941c3211ab11cde1a18736a5030a5c6ac409b84d6026a7e0c1cd1f82429c0c08ce88203199c080527f83b209c293ec55b038149ee0a883eca34f39cc89650399ce61fc481c8321234d49e6336813d08e6403c24752778d662d4a93ac55b04a118be304869a8c3f18bc30f913ea4e701040a952718aae1912937c58322b949b61578e7ca4d718bc35052698676133407e81689d53134c07e8ea8a4cf1ca4932c76724c70d541b94ea18686134c3948e771d41469e1b291a6a44b48944f150f586ba43d2750cc671d421ada112c2a50142171c094822504a549862bf86829fe3013c7f847378e5239dc74082ab1cf90b7e09184ef05be1cdc0be525f8aae18fa75bceb705654976129824f008e401a92dc01d001e02ca6c7cde924b6080c1008d8ea4b707fc6f4525987060df42345257808e01141624c498c9e19646245215a42a1d9292ac2710b7a494e0e885eca27f17a489f52518b1217b2347c64f0d1d036e6e48db901b63672927c2c900960b1a926c27104ee47fc799524b82de40a28e6d1cd182549260098009016934561af8d150e4d491e27a836502f949161a4863909b21b22921c3651a2944b61b2912c884f109c6165241a4560104162515f8a6616148af8024a47f07ec6c6523d8b92304a8f7d1ef2477156c2ab82caa47345245e6504b86b613c41b9872f209548de2ee80bd04e948d629b852f0cfd109e2138bf4837b15742ea4115822a06f41655233818a4132918d1b30da148be0cf819d04e548b61a39141023240a282fd0a506ca13d482f432384ee0c8c13950e381a2438a915c2c5243206fa914c5610ba9489e14886310c42423a7b9c6af1ee509a61348f52a44b456c6164145828a04fc0125223a43e01d41385221852246ea8adc35d22950b661af84f51e220b640be495d8d5a456a4adc045008e0b2a493c95b124e193c4ae521f84ee09c4119c58903c9026e04d8232a43b18b43748ff8a3870d1c08a91c2a43718e47a751d586d2475290bc63309b6485a814d21920520b1281cc4f506ca39cc3f89038a15f42bc84d5219858a159416450fb852243ea90bc1191cf548563f88f10a383043c8e052138cce0ba273fce7f1cf9474614891d09b1713fc0a381889b0f162c33d4b3d85222cf26c0cd871b02081c6c55211894211aa907c4b5094e11aa906c1ad217d33062be8cc0a4173a3c1b952098ca21104380c4ef0e01481e89e8bcca0ab13c482a520580ce01ac13850978272425a901c3210572093a900c3a12042012412651d9868a06e48ec51ff8a6614e42f651e5868a06e48f251af8c9204748d751eb8afe47ac33d51fd814e059a8fdc343141547e63278e22a3ef193482651f586863a028b5c4490cbe18848b546b38d662f326c2cda7040636126ccc3bf1b31)) (q (ReplayFast.packedGroup 6 0x304c61691cd20b51b3e3678c2c9187133c609475798a62f3435988c3123a03ac5a692ab1ff21874314834f07ba427461e92390452173c9008c1322d216840e8822101122fd421e8756969b230c5e686b3123a2f3446192ab01d61acc5a98b970662498c3b287670fe239dc94f86b316a631442a78c3d09b60cc48a4834b1826133c35b86b50b8e182474c816f1cf5230e95580eb06ce073491c91dd1185247694d8b529187062c4f1488b866e1ada3abc42d070e3852300c58b0c011c862f2841a84930d9c0e6836509ea35648d782e6844b314491e8abc81d7481c0c88721255648e407582250d66222c5e6891d0eae09244ac8b971d8e440c931488b830a04d494e47578dd23142112c7210d62089437d42dd851e0d54931875705b9089691c80eb25561c843598b53118625645a686d51f82222c5e68f87255e17a419b88bf172e30f48b482f106aa187c1b98f43062208925a6d27712b2450c34b92ad211a032c0c28bcd087247340598b9718260bc40538db48e431c840c8491d86620cd448e4b31a392452a593c34d0c3a1b12493c01d002e438a464c5dd0309231e73a9262916306c41264721a47203ac95588b10d560dbc0ae88c7017617a4673872111862322390c6b3247203ac95588b10d560dbc0ae88c70e420d34628472182ba0dbc11486ab0e41232611481cd19d246ec89b80cb062206c495948c79d360d3446348c5869a0cb2458d27712b248e407592ab179a22c419b8c4f1d261fb48cf8c12916302ec2f48ce71f0e19748b4888b8362169c10d822304da46a243ad26d1d01089635287671cee1ca43b2815718ce3a0473e8225224d219e12685bd101b15842e9479386763adc934477b813a0fe200ac01b002a034a3afc6651ecd1c861968023045246fc05d8ce70bd2180c2a0829d0362006c006871b8166093238bc5c704a11ae633b8f668b873a843b340eb81d6314a2dac60508960a72075c0eb14a91136327921481d703ac0c8424984922cc49508b26849309249508b9884932f3c17a8b64848f0a641734187839a0d9c8ee4185839a0d9c2da413f86b648c2077c44d0c0d03ae91c80eb069a0c4495580ef027e092437b836d045206147678ce904e22e5c0e882111d4e19ec433875e830b06c40c286f706da1acc38d8b970b8616d48ff8ea70c7e1f9c0c381810f26054412345c38dee08446de80e31b49109e2e186b8848f1acc406413fa4724aac075834d01de1c5c09f825106da091c2da877b0435091e35992ab247203ac1a680ef0e2e0c4438d8b97027e09440c286f703a2091c0c38181084e0854390880d8ebe249c624864f1ece31545aa92af187d1d7e6d480e31b7d1c862aa903b0cf5170e07280e71af1109e359826d2472170c956822322e202240a8918f0876109c2ed8f508e370db40e68d5905ce16d40a38f1a8e2f061437b836d04521acc7678ce91d4a47fc7538b970c7e1f9c3598f231892388c6fe8e6725420aa459846bf811216aa09fd2ab247203ac188834d0dee03bc09f8b970d663d1c0228439239a37646fa8e1d054e4a8459842478a7a222c462867b254247e209fc0cb030a0db40e685b523fe073495b81451ab103be955923901d60d34188836d04521afc0d7813f01de3b3c13881d104263a9c12340efa55648e4075834d06221afc0d7813f01de1c5c9559239030a06bc1b685b523fe45c45cb80cd0dee060438d85a90876109c8bd471b83023a9c37b82210d3e05442c2868308961d7a38bc34d0dee1c8209fc18506da08a40e68ce91ab216d48ff813f22e11afe91c92ab01d603bc1b6822904a221d491c92ab01d603bc128834d0dee0db435f85b50b7a17b42d0821a8d7f1a1413685c30b52085421d84270d71170e11180890876109c76b8df51b7638fc72b8e550ae6152481185959dda1652077c34d062209248dd80ee830b0db429a853b0bda48ba077c6f706da08a40778ecf04e207447538185048f1bdc79186830d3d06162d482150876109c6e580df1b4103be05086f7172e02f435980ef0b5210ec2138e1d16a60bc45e640ef84461acc03e80890876109c70e80e90e362d4c4ac873718a103ae91c92ab0452061412681af03363a6435f836d02ba1be440680eb0d52173c19687170d66008c114824d035e066c8b88b9708724734078872122f503ae91c92ab0452061474c836d10ea1acc91c92ab0d7e1be41148185049a06bc0cd880d0b8606c41b6815d22e203ac958863f048e03c407788b10e43084421c91cd0d7336ec0718da0848f0db41148cdf03a21c842da418582ba4aac1b692390452091c354832d1d361afc35986f90d72173c2e88185169a1c5c0ae836d0d520cb47a38439239a493402480451bea376471686c51cb2115c26c88c8969b0db40e6880d0b6a00f42f6857d0439219e7918c48848f1afc37a92ab06da48e411488bf10ce2d3483488750d661bd41234b4d8d6648e495586bf0dea0db445f88670b8608a40d88b4d1d9e09c40e8821119be3a9c3f3829d01e2062427f8b971892374266fc36d02ba3dcc8ef832c969b48e495c92aa91631bd43c9c793042e054a3c9c221011210ec2138e1d1c1a378472a8e590f263762433c36d039a16d4752880d035e3ed4834480d86da07342da91ff045233a406680cb10ce009407587208d7f4aac1b6815d247208a440686a9065a) (ReplayFast.packedGroup 6 0x378c1698e109b6f1a141688e651dea37e26d9c6950ab6464c05c4a4b8172169c2ad929b23a6292a5a7c4ed21261fd439491f48173169c05c929b142908168d990928347139c831909281731a5c34a855b0ab202e40d1846f02a208120d1c1a30d2e2d3c1548e1e969f156c6fc41a38b4e289c2ac869508de1a5c2d2855b0aaa02ac95286490d860bc450f866d0cce04345288a5b11ee13b473e8e9f212502e634b86950b4a156c2aa85590b4e02ac95280b90346292a361c6971c3d02e634b86950b4a156c2aa85590b4e02ac95280b91782068e30c8e6481731a5c17d8e1e815742746568793187a1b0c0558bad16662a545d18a2717820e1c0d18df081572d3c51b893f16762fac54e8bdd05f603f40d180ab1ba602e46d94b4f969e23dc50a8a4b13f6290c07e80ab070e375405c8db6969f37b417d8b4f1c6d37b670b8ded169e068c559838715452d3e5a7838716854a962d38bd505162962950c4d508d14a7e255851ca53b10c42178bdc99df139c67742059c3e08146fc529b8d2e156c70f81ff1bf108161028da4a517135473d5155868a06b48aa47d9a1d2174c35787d89eeb47d47ba817ca5130cdc6828cf70f461eb473b876d250f41943448372a5030a4480947db8fb6419293bc62d23b91b861b786e0a4db0cc4952522f867605a28fec4d123f942e626d90b89e5f07dc7974c3d869a30f20bcc35d02f1463e083918ea0af0d8c82b4f27868e3c9a077c29b01dd0c9e19380530b8e0c541294ca5a45e329250ec11d143905562988154a4170cd4905507d89ce41f4284525586b60d5c1aa8ae0a4a736541e48da2a49b0d0435a523d827a3e8291cc4e709d225e2918c6830d39489654d90db14f9482e905816a9ffb04147fe49e189ce13a427189e09d47158c1d04da9818636a2737cea30f3d2ba67738c67064239ba3efc3590fbd2b4e5698af3235a2ba28c5c0c3231516c688185b09aef037c06e80e11aed35d607380e51ae93f5e7eb850aa40f163c2a0520394fa46b4549520189d21c9c3948e7323f31e8c0bf80e10a1518ee236846b0c763e528f8c4c30982290272dce5b23e2039c6be51f19cb637228efc4b3094a11b28eec3490d91418e83187fa99df33bc285507da0fa1e828e6c4e72125472618c830f058d46be00d800d01693d0e14a8f42a2df066c8b74f17868a093c78b8252a3531374364519f86b61f424adc95b1e8d291626284c3148945061a39140a2ff0f3471450fb82ba43ea8bec24b217d20e68f88209041a3462418c839050a20c28bdc33502d545be0cf824e9b7f130c2608baa92d736fc145896aa2cf256c7a64ffd88963ff247fd16712020a1447f5167851209fc4875159847e37d28a9c13d23e528be2188a2ea2a325bc8248976a24f155c2ad82c6978b13142608bc49797193c32c8bcaa22f24f40538bb29287131c26184c11285379e1a29202905f20bc14488369b130d2486e86c899ef139c67b4d839bce36240f58d829bcf08040fa8de6a207066c88b50e389d21c4c0bd484785120a144234889a1ea2222863c29106d60b92862c56120153ff61498ffca11b0b8c13a4949898a131c2618948a0c32b8c505890ea0b70d148a94953898a131c2608952a0772ebc54b8f7112710116022916ea07338ec72483c71b39409e2af91508ce30dac338824692130cd419983371211408e036804101153f5e399817c9f8313a4862817c9f030b4c77a4f5186b245f270ac0412329383e35582911fad3606271850883df07bc10781fb1b0137de0c0815283df37dc6d181ef1c1d280e70a8a029ddb06ec2ab8ca09d6f40746fa4ea58ac20b2a740c137091501be037807123e525ae144896a93eb131426189ce924f249c4fa4e75898a130c5d84e679d36459c1964e5b81be03846ce4a0392fa09fc4c349f594060a0c13f89f4940729841438a029cb314c4292863c9c4701bc033815292db388c142828b12d9388e4c3828312e1387664d83371d213856144828512f537f627483591ba3142c399817e9b7f25c4143897c9b6b07dc8184da986c243f2517c42f145d303626284c3098230325fac4e906b2431a5e7c2c90bf648648bf49ef8f2a1252493c289050a0a2c4f748b1a4d23dd487a479389b24a2a078c15d01e2062238bcff91f02427236ec4d91e3a1b12367c3430e5239dc633912701421c5a170c6130f25074e2218fb08047008c90340eb8272076417540238d661b3c955836f01d60b844f181d300461b8c37084e10bba2fd46168739018a1c3420d8c1280471aac955836f02b648e41a58229065a008c4938603179e03d477f908d0dba22c20e9c6cf0d560dac075815b24720d2c9558229065a0a640c285e919d23e1c17081d3036245a20e9c1d31e8209326aac10d02e934362258bce99bf159431f4c5589b64182078c0f1065922c689f817111610b860c580ea81e30b8407840eb81d607a49034c4980164a220e0c1c1187f002c00480d0987b174431486c28d7f086c35f821897eb48945cb40f181e22f3e301829c85bf0d7416f472189e2031c390416d867613340b64b99825e4a025b2c63320251b3e3679206822f136c1a580af022d2d561b19158969b13fc7b3491d86ce40e23abc28f0f251b3e62981e9179a1d5c3599239255624745a98c4f172e0cc495387650fe21b3a48ec22906b6061467480bd0bba)))) (q (q (ReplayFast.packedGroup 6 0x168c2be82e70bde1224355885b10c221b45bb8b710c9a35ca436c6ab05f22e9c5e58d7290c31aac5ba8bfd17e619646b9485b8d521bce35586f290a72c8c5ae8b2b05ea2e922f7c325063e0b9c0cd855b119e12bc25a85ef1a92122456e45ef878a359435486ab0de2072e28d8d4e80af066c2ad88cf0af6345c0e581c70d5e1ab4690854110a6349401683b303d21ab435580570bde1a5c6a5405799f2352479e874905da015a429c4af063e1aac19284b51a5a0f0442982e710b621842d4889b10da1964244889690c30c9418f82e703d21aac67f82d510fa21e4326852090b70ca418f8d0b10b609cc4308d7090a72d3c35686ab0bdf19e409e867a8a433d6c290457b9a26345c0e3819b18f2156c2f78d210af631c22f7cc6b06520c7c192857f0afa0b9c63f82730bde31f22bdc385119e31cc63586af0d5a15044298c7f076615ec03281e90d5a1aac43986791ed619ea439c6971905214e63586af063e1aac192864905ce347c42988729a3f0e141d948cf8d5e1ab41bf928e90cb1a346af485b8d5647fa429c329063e1aac2ee826104e6214c432885b0c9e16a44674d13838e43ca66ec7bb05da119238ac6ab0e2921ce2f68c7c88cb0f3423247bd8d0634d2345cd57078e31da0e5c325063e0b940e384af096a066c110855b03961ef42d0857d0b02124c6b0831f064a0b94345887315bb0ca418f82730d5633e46a282d515b921ce194831f04e6337466682d710e5337635582d519ba336456ec26115ba2b643268ae099bb0b54439c47d17291a2e194831f04e60c941728cf3199e344468d82db08fa1a2a3dec19b064a0c7c17281c70442156c0e586af0d5a34842a0837f064a0c7c17283b30f7a16a468b8cff06fe12bc25a849319aa1aac169887d10e621e43268d608f7b12bc25a837f09260c9418f82e50d5621b444b889b0b33196468f8d0b05a633721d9cc771a7a0f0469641cb8d5e1ab425786ab0afe1a0c8758540838f07a410881c70776344c0a783b32082072a2bacd2d0792353a0e5c325063e0b9419486ad095e1aac25a8dd50916072433e86830d0a16141398d17039633e46698d4505a6448a0e5c3c319fe0f7c0e580650f5215d466c43b39a26071c10881e9076637540e485991a790ece0a781c7077612bc25a83b28d17098456c45ef85aa448a2ccc3c319fe345c6b083df00ca1a2c2bc81cb8a861ef20e4cd3d077e34b20e3c217042207240f485990be6346468081c7029e335a0e3c6af0d5601840e582d30aea15a40e385f71ad107262cc85f303d21abc355814f1b4a15bc66a806103963d840e485751a36347c12c85ee9b4b084467f4d6d8d16345a2ccc217042207a43db85991aad348635786ad03360df42b385409a27085c6ab45f784b217da2ccc6af09720cac25784a70336344c1bf85990ace180468b87cd8a3e1a2c6b045998d5e1aac2cc8d0f1e261c5468d459986fe1abc25c86ad065612bc253819b0f9a18042a085690b0e16646998d350d163c2a2ccc5471e2616643458d708f9b15842b287cd0ade3cc468447cd8f9a3f4c6b64d138d5e1aac6d28db71baa374c12c8d131a42373c2c285ec9a4334847af8d249a431ab435580651b6a1d243bc852108ea348428f87dd0d0a417469a4d2180ca1aac2a387cf0f921a1478d8d609a271aa43558d111a1e1f3c2a38685201a344c690851b0de137562b6856f19f117be2c285ee9ba71aac06b4dcf99f233d4685868b0f9d36de35786ad03360df42b385410b0a36dc6798d0b0d16147a6dbcd3d1b67019468b87dd1ac1369669e8d5d0ada3c4c2cb85431a5a292e67f874b07bf356c1ef8d4e906f07dc03284ba80bb01740fb825f097520d603580410422022a3e7c547077e3d5a25dc56f09751ec61ad84c525111dce35591648eb703142148dfc8eb320d42d945518692135c84c43db85f2498a1c4c02d041e15b47ae4303868a3a0c8ce85f0804f1a5c41b8303004e085470840278d2e009c1c483d78ee6391a1c4c6970776009c18187b107ae0f6c76b8d8c86071a1434b86950d8620dc0138303077638dc7328e5307121dcc6d28e4707ae0f6e06f8dce871307a410b8df9007206ac39f85f30712121c723857b20623f4412c8ee91b9d0e267c08de2860707a41dd841f0f62186c10b8215090e384471b8e651bf2378c01c82d300c206ac39f85f30aea071c731825f2056373a013c8370d2e292c0138e11042a3bc441940278d2e292c0138833077620dc10b81e90d861a547328e471bf20aa42a883030e7e17cc3d4814f1bc50c0e0d383db047e36f47428e60804f1a5c34a8e65004e0eec7758df8804f1b0c34b83bb090e378c169883703d202ac34282a90aa2009c1cf845106061d6c3ac87cf0be60e22013c0271de92d3e34b8d6494973ecc5a786970f5e292a5a7c6971b491d163a28f6c9497038c6de4837877620d60558fc49067369472383c51ca5186e30d8e468f63369471b83cb1ca51dce6d283c11c6d186e71b83bd1ca5169e41a883705e220ca290c57b1e6d00ce20180330ee61ec21c4c61b0a42072a05cc23f035102ae2d385590aaa156c2d286950d2e192405592a501720b2c07c86c3071228dc5d182f716e642fc3368667127e2fc45a78bfa87131a5c2ac8e372536292c1c486c30d2a156c34b85a50b4e36cc6d283c11b6e287c72384871d82) (q (ReplayFast.packedGroup 6 0x300202fcd0300a3098458340378d5e1aa401b8d2f0ab60bb40168d29092634cc20584931a6615cc016805f006e34bc694807f0052300423f84010f96322c3bc80951e720e9c67a805100c6160c8ae8cd1026a0342249c05f00523b5467a825f03e6343a23fc0371a5e156c0cd847f0ad215f42c18d3319ea16dc7bf447f8d5e1ab423bc8b50a81017e01b8d2f005a34a403f8cab081a017c23b877680bf017c35786ab074e3e9c2b485ed1a6511de35786ab0f8a405c8898d32806f00dc12fc25f08ed0bb62e98d3084bf0bb4016807f00521abc356819b0ab611fc12f8d350afe210c2a0447f9a521abc356883b0a8215f4699840b1461097e2ad80290d5e1ab40cd825f005201fc176855b0d561a1452d8f890c9e19342908cf484bf210c12f8a5685db00a417681e107fa290a23bc02d074601fc01483e5146d0e466ad8c6d191d0bb60c98d5a83c300b46a741938d5e1aa440640558aca124a01bc20b1a1d00b603f81e108ee064c6968d170416345c62f85450ada1a8c7e987b90f6e1eec3b8877505da00dc0168cc902a231da016c56d005a3df402a910720ce0e4422084eb07e2132423f447783c235846af856509261a4c6b24465947628cc30c8a1283c334b40c981e11aba151c03f86af0d56345c232925119fd119603287c883c335940f085250d5e1aa42e9807f032635b46ad8fd50f6e345c6968547095e0e8c32484b50912107c014820b0a3615dc1bb86a30d521aac52d8a5914aa20fc52886cb098a141423b86530f421bf42db85bb18c21d320c9c1931aad07862bb864903260e8c1bb807f095e12d46ab8d2d0912151c0f085610aca356c6af85b70bf21a1c2c987b91f0a1a7446541e18a8e01fc35786ad0d521aac0cd854103c2174c6ad41e18b6e1ffc46d88bd0c9a194c0f0419388ca064c2ad83a300521abc35684af063e1aac19284b5033615ec32484890d1a124c6af8d170d12082452e8a53108a19642a08a210b060b9a346c55b00521abc356819b0d191c7e1048d168af711940c9855b00521abc356819b0af61a362cf85411a2e0824421457b8ab600a47ce8d60892700a435686a9204a483c31e44658052156c7e3807f06520c7c7868273146e0a0c57b441797ca17945fd419398ee156c1d180290d5e0ca435684af063e12d402083e31f8e38540458069106a09ec0c9857f082d097e2cf854080ff097c03f83bb08ca406c1d9446589261194014804b022649f228fc51f1a79124e23283bb0052124c2d9451f98ee0f146a7449384be01fc01484931fe20eca249c4a7096a33f2232c46504be01fc3458d3e88cb097c03f8c77078e34f212fc07f0052010412f927d1fe211940e48d3e88cb00a412f8ff1008249f403f8465039234ba232c3bf1aad0c061318b0684bf0c7c2328067095e01a40c4806b003201fc35783290d5a0c940cd8301195e33e466984931a7e156c2a082710afe097c1778d4905b62b5c062898489271194034807f19a601ac67c8067195e00a4257831f064a345c0c481fb05a60b944b780c514350c06232829f063e019c034806b00520ca419284931a2e0b9467f81fb19aa1ea416987470eba09c418082851401124e232831f00ce12bc034806b00fe00a419484b504e2147c2bd857f0afa105e249831f064a0bbc25781890d1a333466c8ccf193a097c20b81f3140d1a3638f8ca3194e1a3465f471f8e3e33cc6858d0708fa0b5c1318ad88e3f2c0c68d8d710d1b07cc23e8a1c8af70c7c1948271196e340412f8cd71a020c7c192871f1a31147e23280190d5e1ab40cd85410ab6355a232c02900820e261dd808a836707dc1308a0880ff01fc1dd81b283af196c2db87f30fa5071e3008d6083673bac696407f80fe0f341dd81b318ed06de63e8c6b06520c7c13981f700ad06ce014902280ff355c02cc19b0ab6233a02bc261140100a602b805907763b5c0148d3c80b306cc014805700b2084c69f8d1100fe071c0f486ad0d5206dc0eb906d0712147c3dc87bb0ee20bb42bd805508a2334c322814d1a8e115c66343898d5a1aa4342868d19be351a0ebc1b3005201640718c8d008e037c7a68cae836f06cc014805901c6323402380df195e06c47a641b380b2015c0cd8071036206dc0d9405580aa11920d9c0e301be32447a68cb280ff01fc02c802900ae066c692807900e206c40db837f064a12d407180df191632ac058809502de00947c880f680ff01640148057095e0c9425a819b0ace348403881d103aa075c2c6848901c6037c6468caf1ec6025439280f71de501c635786ad06fe481a02cc1c718ed00a60e38c770052015c1098d568053015c0f483c700e234842c68d170f9a015c0388d210b1a07a41e387b70eea1eec176805900fe00a40d9814d199106ce66a87ab1ac101c60f480710712343c68e87bd036606b407180df19123d3465343899a5a0f1c02c83888f7b159435686a919be191434284510f9e3abc2bd4071878e15b402b81e90d5a1aac4368d0f1fa61edc3ba910708ea038c64580df195601c47a080950302034c66881cd03a21eac3de486d83d20f1c02c8cdd10d9218635686ab10c121b62b68fd31a2d21862c686788bdf1ab43558d86806f0efc01b424b8d5e1aa472f8c97049648a22bdc547079a3df202bc1c7044215ec68b84af063e0c9425a819b0ab6233c02b85a10afe) (ReplayFast.packedGroup 6 0x99c28d851700fd099e1be8e2d1a52349c0fb426386b60dca12fc0890b59082e10588a8849714e4299852b0a7a45a2105c423116907de28a85191d1507863948e77223e47d20e3c4ff1d0106de3948e7723ea115c73e419386fa0e0c26a819308d606ce30480f92305064e1be83832541039e35584f91d15033e2e380a1234101fe1be8d371a72144c74540718a4a14bc2eb4069877615542bf80270b550166221921120d5011631c9280806f1a4c2ae86bb1ea900b62ae839908c6117c35d87d90a2210ca014c039072500060168d4f0002146c6b24001806e00a40008ff100b218cc35486ab008901668108000808b1bc46b240378002408401480011fe20c5c1929012805b01140008d2100b2163402880011a4201642c685850b1600b401b807f1a7a292c6ae40639ada358202ec3431d2244aa02cc059005200047f880450b223bec6b08d6d0802295a02cc02d005200042b3837d0d5e1ab424880591e66017452380631ab90176000856700b20114357837d0d5a3ccc17680010ace00b4248805d00c7102c0f080e5191901760008567005a124469080590b1a12bc25a848918521aac61a803700ba076c5c3865901ca092a02ec283160d01660148329063e0164139805d0d56296c5238a090bca357202ec051008901660008567005a12440228d2100fe161469e8db319fd01460fb820b19e501160168001008a0f846ab4045800200a47f8901b02260c5c19282c90c6616cc6ab402d805a0004690856706fa00a435784b9065612bc18f84a7064a066c0738c7318de016403886010b0e31e463582e718fe0b540db402d8746107c0008d21008a160c01640458002348402280e706520c7c6358c790afa09cc63e840b00a1011603f804501ce31ac63e81f70e95011607380011a42161403f8c6b18fe01943ee8c6e806f000469085670052066c0738069006e01740228c7280bb31e4194831f00e2161c6358c7d04e606ca022c02900023fb42e38329062e094c03f837d0ace34840738069006e31e42a18045012a15a41d1805d18d6018c0fb88370b0a096463f87b3019e319202ec3a300d2039c01b8001083e159c1be807f0d5e1ab47998c7d08160fac5f2404598f21abc19486ad063e318c02e8c6b0b1e3ccc6398c7d04ee071c1804037805200047f685c706520c5c1298037008a124a01bc02900023fb42e38329062e094c18f8037008a09dc0e38b070506291a022c02900023fc4027837d064a12d40cd8044806f064c01b8d44832700a400083d5204500de03485c7005200047f68329062e094c0c983d51a7e078401b8a4683c300040c983d500523fc4027837d064a12d40cd840f195e011603380951e823bcc7dd804501ed064e014902304bd01a6014800101ce34842b4804f00fe12bc18f86ab064a01642be857f0b06018c1f0901b011638540348f6703120bbc0c98267038f10342058cba83272f8c5f48b6f235a26fa031cc7318fa31ac2db840b04c23e0c79c4055891619f2016c3eb00fe00a441c8a368003000407381e0800307840168329062e066c000855b00b234946398fcf0326350412983fd00aa3514600847704c5015635786ad0afa22a42a04001805a000463981e1005a349469f81931a820ff4020807f00520c9425a819b00aa32340318cf903ee3cbc41e8caf00ce0ffa031c02d005201fc0f08d251a7e064c6a08055191a01ac0e38d45074e018c131c40f195d071e016802903c23b540708cae80ab151c01980dd00aa351476a8cae80ab33e46ea81c680030004131805503261abc38a8d6a838f07dc7bb405583c200a402a8d3118da039464540558ad6078403f854700aa164c3dc87711e9200a425c84af094e12d41c840558d0a01541bf86af09720cac25784a70336356c6af85610d0e071a131c00103c200a46b38c6d01ca324a000c26304f6355c696819b000201c42b281e1005211fc6b78ed501c232f223fc19b000201c42b284b5094e11a40f083fd08fe115c0a88cc888ff00a452084018416345a000c1e107fa01fc014840119fe07dc2b785870a861abc35585970f721dc479680010bee12ea200cd0703ee290a13dc27b03c1098e0f0826304f731c41fe80291072290a131c1e106fe01fc0148325096a066c020806d1aae150c13d83fd0066098c1ff8c9084c7290c2ee8329063e09dc8078afd04c611fa13dc54300da17741bf8329063e0c9425a827b07fe09dc655900f00ba33d21ffc0951e8e0094081814f01ed09ee2e38329062e094c64584012201099e6a2825f8082177403f8029065212bc18f8835232a022c67c8caf04f601a41338af5031203144c441e19a9e359402fc51b087100de1058d10805b078435786ab00be444c02f8037005a0ff41ff81931ace097c249402d805a0e8c03f83e517b9124e3578329063e1aac2f680d70b1209c212fc25f005a0e8c0148ed50926011c282820d099231aa282c1f704bd1326033913a892707dc643447f996e07dc651447780ce0e9e0208f4703163d0202fc05f074600dc03f86af0d5a12bc35584b50336064c6b583fd074e35a42ad88a918322f742a0857f0b3e35c460a864d091230421d3c05f04be0bb61058d1a80bf00b401b83a300be102c03f83e517c9017e20586af0d5a066c2ad84770ab6102c35786a90b06174c0318329063e09cc02f406387fa))) (q (q (ReplayFast.packedGroup 6 0x129c35484b5049a164c11e857b1f6611ac1d385570b2e29bc53a83871a59165e000859719c633c41558cc2874f1aa43568001064a0c5c16284b5094e11ac32283a714ee165e66582a9055e33122c9c5550ba915ee25384b5095e12e47708329062e00041268325058a1aa411e8fb3154a29c4481846b255e2a820f5c1ff03d633ca2bbc5a11f590f7e34b8576847f0004675823f07be07222bccc77079e353a2a6c4d324150e6e11f8d5a8483129c25a839a847b000411e824119d908f611f823d19290df60008329062e0934742837c8073153401c823f21e109061208c8484c300046358c6918fa31ec11f826114cd105e20b8af68aef1ab435591ec8adf42b459c8b3e8ad710a4735454786b20cd4263920102d5150e0088253049e0254769406f80220d9c11482910ec646240b0832724ae0094037927e8a7b0c8418982c48a7300442b091048a670044338913e8a57042c8444521a0ae39c478f44318862125228cc62d217d145e19a83da8a23193484945058df21e72264c4c71a0a3c64131420b9ce61fc4287820b212512ee27c86de84c70cd41314493898637f2248c4e700d1080e6f481ff040607ac700447f878238fa019c54d006511f61b185e5018e41521d3c00119d50dfe38486b686fb0ca4000824e867f38e46cb425f81f202840b341e1867e09040b54011802210e41d381e106fe0df41f385330a560dfc1be825f07c911de1788331118e43d2238c0c51b91118e866926888bf10e472943a783c20e9c448828b108511761e38d9288af0d6480244559e320dca229c34d1d8510ce1b88278882339cc87a440f80023fca206c3692181102e26686131d11100e934907908b90e4e1ad839288030d3c0ba43ff837e0b2a1fec62d077b0d24164439985220dac909439386624a8c95343898df2008a16fc28f05ea194416f438189b211aa176ce8f02d10b560d682ca84f70d6c67b421588363b14393420b823a192424741f78f4639dc2a741e38e12153a03fc6f70d3501a6217850a80cb18cc86f401f8c92473200cc731093d004600f806903c20f8c03f801f0a36006400880651d5a3202032c6a905d9004635480111e8a0bb200fc07f0d52007c10581f6803f019444c818f00fe039c03484d70a3a13dc29c852b042a175c1a686c50b3a004400f80b306fe0df41f383990a66053c04485ad0aa2401c6e0853306fe0064126822903c620c445e81ff03d637fc701847d1bb908561bf837d07ce01fc26b851d073214e429980e70bda3b0c1878313069a022413b892681cf135c27c86eb0a3901fe46a807f031e204a034c37d06fe07841f2851700ca14e4299852b0022007c10582ed01ce1aa418b8329000217b42e9824f016a085403488d4842b00046768d671ad6407464a420b803200447a2911c83c3019444c40b99d3e326a034c8a90b922142032c2d506fa0ff41c083bb0a6614ac2d5837d03c20e2416a83fd070208540328e0707fe085c1c981e9041638da032c37d05aa0ff41c481e107020ffc10b8393042a07a41dd853306fe0ef401c8e0b00ca02e4725861b00d24054728827b1c9d02e616a83fd03c20e241be8381042a0ef470583ff042e0e4c0f480b90e7e17cc3d4814f1bbd0ffe70b83bd1c350ff61dd843684f709ec2bc43fb8d2602ea1ccc019003e3e2a16ac3bb06fe07841c482d51c120854720837d07f6389a16ac37f07120df471383991c760f247208e1907fa37cc0f483bb1c8e14ac29985ab0d0a0dfc1be8e270072405434b8e431c8a0b5477a439987760dfc1cc43fd877607841bf837d1c4e0e2410b8e4107f70f2471d83999a7a34ec176843a87270dfc1be8eab1be90e260088019071207821c0c381070738a41df8e4887030f0c1de8e2e83c30eec0f0843b06fa0dfc1d9839303c20bb61c0838305d907861bf837d03c236546cd83bd1b3907861bf837d03c20dfc1be8e29078238ea1c9c37f06fa444463a439189d20d747eb42ed8a2e144c25e427b8bea06aa125c3cd1b31082e1be86850d32009c7198e3505520b543a241e187960f1471341cb9cde3dc20dbc19703320c320c9c4530e9901fe105807f0a2e1464729407f8022058c00f80b300fe082c0c981b70e6a078405381cb04963a2c07384fb115a227c40f8267818a44b2125cd4d0a36358a0e5c1cb1ac9064e0c988ba83c30e041c18c8f1b7214446de41938326092c0f0807f04ce1e8c3948e7718ce100c89542678416134c28584e109d2138c272837f070609ea0f0c20b092a01fc1be87a3036e0bb203fc267041601fc269837d07260e640f087a30722092a1f0c0a7208d0e461c8850a874f0dfc1be85a901120fa21ccc393041601fc0b186b106fa137c6968d2b1d150e4e10584d302ae1a9427083930a161e843d187291cee47d46338e7d22560e6422a874d07f6227c29c853306fe0df471b8e27082238c436d85ec87330df4270820b09a60e4c28587a303c222ea1c9c20b00fe092a1c8c37f0706138c27284e7115e443445b43018e521e8c24a42ed83c22282133c267041601fc12584d306fe0e0c63387290f46142c27084e909c6139413dc8231d0222ba133c0a7041601fc125826702c61ac41be84df092a07843d142679156099c07c909123ea228439887ef1cfa182492c426784ce27bc3f6426786860df41c18e7d209e182423888a080ff) (ReplayFast.packedGroup 6 0x17b427a83650d0e2014425886b067602940b287271ce61fc4923912d16aa0b5c05e86d310ad1a1e2f6833105e2212440180a502ca1c9c739826710dd0596007868b02ca03e406c45ed91260bc443d42f385e60bec43541ef8dde06740d082e505ce053c88181ee8baf03442fa41ef833a066c2eb81ef105d175e26b853b0a5a3f642eb86c08a2721a4377830f07ba0d4c28980e70bda1a248e288828bdb005c00e80d1061e14ec29a819d001e067c0cd85ed04ea1c6c42345138dde0c3c1ee853f00421a1c22784d7063a1aa429d801d0a2640fa346c88910d51a1e377830f07ba0674338868b0e4e39cc343468b8d120bc4401926910e11a264029269110d1a1e0ce867106a619e4178914b110519e68a5886e8ce304f423946618c5639ea06cc6ef09ae1e4c315846f0d4211b406c929e8c7f13f43af461f8df23b0a30cc4e909ea13cc617460390120314400453985e21d5a14cc367045209dc0ad834b065a0a5c14c8539015a02bc01246018c723ffa2fbc1cd1df117d66bb8d751af6038c6d6421f84ee087c13845f38bb6487a2f7c42913ad176e009800901651756894817c8b6308448f045ad82264a2a2cec4d1014e482a10ac2151415166619a87f50ff61ca439d816b01ba44b2081c4dd020605d22cac595031e2e5c2cbc4c316f916565b3818b1352063c5cb875b170d164e1f884230e3a1e0c38680e9080a106403e838507460fa22bdc5570ea915e613387330ad515de27183248283112c0a0848c8aeb19cc337803e8ad313a48c541e389ce13040f14539845209c474c8539049915762e3924485db0cd41768262882b137484e8ff9094e10522a4c4d709ee14743c9862b25164144835804d19c115163948e7723ea3a1c35a454189f2135c37180510dc9100e26680fd0805147e2bf8603007d12e62bf91188107021c041802489531b1425084a90dc63a6c11e421b8a5e0a4429885250435129e1a68b27187a3b0c2e7803e80a3161476185bd00a1121e3338d4288cb15f47c7432589821422046d1f5011a319a18bc3250d520c5c00082c50c8911462748fd6882f19fc707867887bf012481383a10ac61b22008c01120b50f660088d88878f00448d143b78022399a1d3c0110db905160088144873700447dd437f8022489a1bec011227d0ca6008861e863f00448b842a780221dca12ac0111fc1090e00891628483004489b423f8022329211ec0110fad087e00891048437004484741ff802219820aac01102a907ae0088ed08393004486e41ab802241fa0d4c0110fcd069e0088f3e80c7004478e405180221b1a01fc0110a8100960088024806b13f433286de806301b476f402d8a923bbc01a402b898a139c1bf4029805200b401581eb000212e425784a7096a33ac68b8549040e00fc69e80511eae1ee43a0803519921e646af837d0356069c0188c8f1d0a0e6a014c02d005607ac6968ed7000233ac68b82070a921ab43548d3d00a2154c7ab829f06fa1ee43b88741005206a422886450aba0e6a028c6ad095e1aac25a86850fc2018a01fced7005500b60f5802b1a2e00b4304821b00021514675820706fa3b5c69e856d0b2a34f41e185910d160004675823f034d00b668b8d5f005a3b5c0e4402d8022000467582070a92067435786ad0ac61e642a08cc90ad2163401a80630b2900ae0f585911aca0004028803f043e08f42bc8cff1a2e00ac63b8001065212e41958317095e129c19284b5079a33ac6af8d2d0ac61e640168f95058a33246ad8255191e0a9c12189f0805700042c8821f18ee000419283170c120b1c02883c719d634f4015837d035607fc39f84870be63d9466a423d83d61644000803f043e014451b421b90ca345a0dec76d00ab0bc4931403f83d6359401f8043063e0c940a782e50002164410d8051095e12d40de8055047a122c036808a847b0c94021831f05ca1ab425386ab096a1a0c29283a6837b164403181bd0d3a295a0dec0430f32090201fc31f064a35940f5814f05ca00042c8821b00a21abc19483170d5200fc02a83b7039215d41ec824d037a08f44fd4055895e1aac25a86930bde01521dbc6ab147a0c7c19282e5143212bc25a848d0b3228d201fc31f064a07ac0a782e50002164410d8051062e129c35484b5058e11a401f8a1908ca347468482d319b500fe00081eb0b22086c02881c900da0edc01f808a876f00041928317058e165c50a43b38d5a129c35484b50c7e176c2b1846a86fb0df468b43a79f920e7a0ffc325063e0b9c68b8cff03fe3582130cb5914ee17245a141ff83da28420f5cd5703d61aa43568d65074e15ec00086af06520c5c1db83df04c21554127800103fe345c675839b13e20df61548d5e83ff000438f8c6f03fe31a2130c6ad0d5e0f7c13085350b5d098600886ad0d5e0f7c7e386a9119e15042c183b306fa164c1be8329063e160c13986ad0d5e0f7c13084170a3e1ebc11e871f13f5105e2c18329063e09cc355841687670ca418f8fc704e61aac1d98417882e35721efc011220615da1dbc6a90de635921d3c01100021abc3568317064a0b1c8938699074e15042c182190b650e9e29a85b083d7355c6b284af063e0c9425a814f02a20e9c01e8fcd05ca0f7c24683b703d515ee34c925e83d700046648ceb1a7a335467f8d6103d63e8a1d3c001064a0c5c16286af0652)) (q (ReplayFast.packedGroup 6 0x13cc3fc817e8f771ed446c437b86f60de4268874d0e4e46dc44747b589ea0ddc1bc87b50f7622cc20c878d0e7a44b23ddc0c511651ee619b90f68f6f234c447818f0f6e20441ac86a502b20dec1bc84d30e9a1c1c393873522f603740bf47b789e622ca3dac8b30846229a3d9c33516611ebe39e914a8f57063c40547a989f21bb428e47018ca20d7409187008f330cdc1ac9286819313cc064837706f2107c20c878d0e7a3c7a3c9c4ff20d51de63bc80c70186275a3bccb07018a264a3bbc58b00611dd6515828315e11dce6c58fc283130c7c0c44771a28204641a3922d048a0b1205ac245016907e67108da703f2384a3afc367039a09cc1908248877b0a441de417b818a43240bd447d86c6126423e475d8e8a1d5e75f82f28e97133c248474786ce42da29fc5a1035a39b429f8ca1045a188401f436386c610a42f287d08e8b130c2484741809649f239fc3191d39169e37684ba8aff15fc34b85aa801f003c2d34083801e020a2bac00f0ae901460078050894f003c2534415801e10520cec00f03390a6600782988437003c10d406f801e01ba2a1c00f0a8514ce007853287b3003c1ec43a7801e0e9a0a2c00f02890e6e007839a8cf3003c33c437f801e0dfa1bec00f06f90ca60078328863f003c18f4243801e090a120c00f04811a260078688847b003c11e41ff801e07fa0f5c00f03d5072600781c88357003c0d541a9801e06a2392c00f0f69018e0078062807f003c01f4025801e009238fc0611edd1a1e27b8ecc801f003c343471d8cca450a007c235001d1c6e18e84b10dc90cfe6cb833f1caa0f346d041ed83da384a0f8ce211c0a07c46f747159e3215aa384c4c50ad506c60d890688dfb28944b88391142d159660f8a0b12d1103e03580410aca103a016c207005902ae055926a804f1a6c01386a08de70d3c8d446f189fa1994374836f0dc51b5e17e82648d8f03f417646b989fa1ae216ec33105b90c5e35683168a230d74363440b89ce14421e4c0fd0815092e1e4824a8d7304f435c451f80023fd20d0c1a10a3d198626c8660828313fc0a040458692011235fc5951251121e37684868d1b1b5c33d46898d52471a33cc58d22bd05c60ad817085bb0bc416e4603868e492a1bfc36706fd17b635591ca8a7f155477641558a7e05522d3c4fd0aea1b8a2a0c62b231914ee37483dc8a6b130c521452d8852291a25cca27051227ea22ad1d31fda0192132c4550a110676375854083371aa4462401d814e4682007c88d001e213a00bc36f0659003e145801d001e2344407819b0de221a425c80170a6a14b40ce819b108222fc43b82650d7d12e619a85a689270d6c02e401d869645bc29d852d003a174a203c4d12415067e27390cc803b00743548687069a067c8928e9a833f067c1b68492833f007429d85350a5a14fc24991691052101c0cf84b90986229225cc4e9033a142c3d08e730fe21abc46b4493911a0a1442f419f8d0e0d34344801d033e1aa40d09125065a0dbc29d85350a5a14fc8b48407111a22944148493097220a2179c33b141500760c7800f801e0074059819f03360bcc3434407885e2292132c19d0ce206740d082650cce0dac17342658c06203c2638869066a101c4f08265105a17b41b987370e6a47e22f6c82d13c2101c263833503361d943b3876b1ce61ca473b879502fe21d428580bd083e3702132c869101e180c20387fd13c21a9419a8157033a067c0d0819b239a1b4432486790eca1d9c73987291cee1cdc7348c6710ea1b3c89582a5014204a411d82e705d617b46f2830f023a0934132850f12f519e63fe91cd0c920cd40ce83730e6e0bac39a811d0a1e20a2301c19d034232c2289c6090d1909e63768278802f005c468880f0d0e1bcc466860306b2144a301c3351c3a1b2c45c86090cf2044c30146f3919a0bfc37946f1868a1bc2379c8410a6a14b40ce819b0d7d180e0d0819b1f55005e40788d1002e1bc41a286028de306840cd82c703660b1236fc2f10dbb0cdc89786b48db7132c30787da8da73af46c046cf898a4192365ce7f06e51a260ae86888d8f048c90446afa25a48dc85246a3898a1422346c0f925151a2e27386d08d131aac1b88e9a8803137420046878c06223233cc869119a184446841d389ee074a301c289109d17b60ce81a11e49005e00b88d1111a063c4348289050a0a2c420833d033a06840cd9103029e213c42f880f1ea621dc2d3c2f10d9e4992289c18d105112e6061885e880f0d641ad882c82cb029c84d411b851e3aa206cc5a90d39008626a851c802f063c43486ef031a005c40d925b01b2208440e8801001e008405391b709a20fc4211872d0f06101c2e38793104a046c07e8db0802f005c00e818d01a221a406c8165001e02cc45284b90c06370a25cc359066212e45988289109912e60cf819b05e70d341264165831a20140078017003a034444180c5016621fc0538daa81b321a437784d7033a03644008165061e0f7436288250c12206c17888190ce2209c172c441080507be04491e682cb206c17882fb103220540d0819d05ca053c88140d990d21bbc289816509f2121c13c86e305e6169c06c868d05e20d6433c40d98dde121c296819d001e066c39a87290d1618ac06c928d22da054425c41658a2621a4007819f033600740b2834d0e3505960ce819f03de) (ReplayFast.packedGroup 6 0x413439c86490e1a21aa09fc4e7139a267c4e2833105fa04ac2a3813f0eca262c2ee87f10452412440f89a690ff1d142b589c490fb0a144c6405586620152427c7b1109e27723c5c18b0696124426d810d022e19840ba80a1015a211c14c84c50986273c6028429018a1e2c03e8152908f04ec4234877a34e1f8a248c29905af130c2608c088533078c14c887105ae15e45a442d786620d6c1148579180210bc2488dfd0f421eb414580bd1ce61fc43b68a4719d2143c788837305ae1652438c57907670a14583429983c6062c1d9829913ad21364c7854713a50ece4c9854713ad0a66214856b0f5a1db442641e390e2078c43b8c55021a045c8c6856307660e7414c887b89862eb214cc85909ce15e42858bbb0f4239cc3f88569225a3c448248ae5017a19245b091b1053121de6df887103c615e41b284e70a06142487e8cf70f46030c73b8bbb165e2b94327879716c221dc5de487982ea20c6056883083c7062c1a581e318aa136c0868385135a05d4261849101421e8c3c0879b135d078e0c5899d1372140c4d884c103c6436c4dd89a510ee261c2a389ae90ef0d2c0ad822906ce1ab437c8ff9213a174432148758df2117a438c86f10ea04348c686610c12216473a84e70af2142c5978871177921d64378dbf10e715e45dc4103813e040a438c7a3067a41da437c18b136d214626088508f330a5c0cd40058f320012436c0ad004921ae20c83a3091d075e2b886cf111617e40eb40058fe23c44739850f0d9e222c3dc85f90a96490c00248698df23fe2432c7a31cee222c36782850b8e18244b68c9f1305217e57d854717fd21765d4836315c52166214842f1751215e26084c3138d21462618c0e909f0cdc2a786b513461824145920d12ed21364d0835b0fa21774198837305160bc44ba81850b29212e142899890930a144c948478262009220ac665082a123a422cb2d15961c84597452b869614aa421c33b1661210629e906f059520fe0d68e8d04a21aec8b9482981aa17d2320c4dd0c811efe6dc80dd1b911d0e3a187ff179230440c78957236e1c9c7398285162a20a4626835b0f7d20a61f0834d105120f61a683dc907730f411e48399d7e1d1241bc22924b91d0e3a18c46906302bc012482d89ba042c316927722fa10023a1c82d1792255c2638c290ad61e8c39491b7182119061da836f069e056c354921d0dd23fe484e861d0c5201c41be82550c821d0c14e91af080120be0e690c6905b2f240c589df18523044415c4c30eb50ed63748c3d094e2c9c1be86630dc1001e1da800690530a2455d48278cba0df2412c5d10b9e00fa3ffc7ff1895208e90a8516837b1eb419881bc90432474393458d8b1a1a0a40fc36706451ffe3ff818d17920cdc4ef8359031e255c4ef8c291662304240ec3370e6e43da3ffc7ff1792311c4ef84c50eb630a240dc5e30bbe20323a5d1fb1d7e1d2a3ffc81b103a2aec0c58bc90516311c4ab8a510ffe0cdc3d187ad1d421db4188834523762d445ca873724c520761448bc890372c541428bc890330cec0b548158ad239cc3d084e91027130c03448118bb63d023dfc18d0f7d203e09a81010cce429a406c44f1f25148e38285228e6715ac399915a901713142858ebd0f3d20263948ae8841f083c91f471389d21c4c2b447c58996222a3b0c5e70f8a1d82356c6ad1df9201e39391b68f7f30a48a589de8b9b1734227c7bf0ec10e7e1a282528193113c1cf408d81920232003c0c9000d001606480048ec303243b045238192148a402c0c91f091c1606487048dff032437f48039ab2053c110421589e6031410a478ba25a03a681a80e887cb0f942c5914c8e431c843c59056882f257420b40f1a33a03c400a829c8a8f10a423e40e58a8e03740728dfc90030a4477347ff8e1230a23f9c34d0339113e006844e8da7413c75e8324819f033c83442d986ca1a9c0ac8e730fe20b640944249852209220f0c4d30e4e1f8c0f0912a880f13441b284071a2a45ea1dcc58b0771032644786d30192131c45984e50a121e8c39491b7114d0c5639387a10fc6319c7e5850a801f13f418783150dca439c00746c189fa110c26c86a90d823b0c31a830f062a003c87286e4877b18b41de47e781ca45ea1dccecd077201cc3a747e18cd2197c01f47dd866a048c27785d48e371aac372871b061e1a2425e87db8b7e3b0a170c28f05ea0b823ecc5d10d911f5e09b863e8133026401245bd8df6008a20ac6e9006a42742c386e9006a16f420a4103869e1004081810900491f4e0a6840080a31b5402845578aae1554379411989ba110c31c811908d91f3e1b8867723a11f3637d8ce68f930cdc1ed47bd86e23c8a3ddc4e508311b4e40886d30193032446046d3911e062c4158359200a22ca2afc4c50da61e5a233c6f7004501361a784dd07be100402684670742157c37945139cee1ca48fa85131cf91ede27b8f668f6b1db409547ab8b160b3a201c31d062a06721f0c36f03390dee1ca90e086f3051c33b8b4c86ef184c20140c981920634415437585224752064c1590f6e0dd41bc841f0f76220444284f30192031442c837706de0c2c0ce837b069e201a1bcc7b70f6a0dd4073889486eb1edc3dd80e7083e0de406280c3113a21741ba836f10160d3c0ce437986b20ddc44e87ab06eb0dd41bc91b709a20f821bbc37706f2))))) (q (q (q (ReplayFast.packedGroup 6 0x20a637b88288c3720cc021861a910719943de9143205622060c0848e90f32ebc053893890cb0bcc91780fd1755214e5d98b3705e624f2427c42f0e25211e3eb81370dee0d340f148298a0605ca3ecc503000a06423e9c7bd1b1619ea38dc30f1fdd1b9e187824c8dbb0cc493482f124cd18a61a686290fb11b664298e1a82370bc408d463f978e0a1458945d78cca01422b9c34d0b3e1a6441286c88ac71ddc0a942d39c160b4c70d40178d5608a400b42db9bbe123c72882db1dae382a2abc35924d904261a58025106204240ba452785f21b721efc5250a52149c14e8f2a82e710f4009d29d1ca50016002834b002605cc26d81170c7e043442380ad02e909162748dd082e70014009866509fa0d2c281818b02e6091409d8131029a20c40ba84350946053c2448fb71eb220a2122c013000a1994247824500da054c00280130cca123c122807300da05cc281843b07a705bc2fa4173802600140c5866509fa0d2c8d88245026220c40a68175029e128c2448ef702e60f4c34e856307be0e820b9c005002619940c591b1048a04c4418834b029a05d477b84a5029e056c1f68eb90b4a05cc1efc00b0bad05ce09884fd108e069c04f817301aa1b9c153927d049909160c5866509fa1aac1a5815b10be123425688650892112c4188175021200940d3809f02e60354373832d04da19c48174051891e450c815874e8027001427e834b10f213740c5801b00263d9c221811718aa043433980510916213c1e884010e360eb405686d91096034476787791b91004e43c801b002500e64128e98803704ec09888310fa5004e43c80130ef6001426e84fd0d560d2c0ad8503110202b41ef84391096006c1fc88311c52394c01c848f00e601b472d403982b61aac27e84dd097a11241a586770ce601442ba84830db20a744128e4d0aae38ec0cd8e4b0ae6392412283bf007237d2440c40102a2140c21c884b1b3a038c6dc401390f21374432813b021600140099181091d004e26e88650276004c7fe810b09fa0d2c337867300a220941ec822d0b8a12cc0a9848b010641023bdc5cf203e1bca2e0c5c10ef521363378673104a0f64426919c90ff1de46e5487d850a2c6243cc5030df621c6425886d8a06117a435c28515f90bbe76a82ee8d5f137433486af094d21a61ad87a1232e1eb203fd0650c1201fa427c84f18a921961a5810b1ffa21e242fc4a32001213e840918c909b0c8484142ef85220bba107c20f03f1212e214842f1801207e34982c8856f000415b445d813e12b41fb87e08497367c125845d1c49205e2cf85a5007d1abe32f8693027d06261b681888c0f112424645cb885230d20f1cb4d03c63aea105c56b177d078e2e885cf0fc102be27f80cb015e0c7a08cc6f30ba2173c3f08119007d04fe41286f282331124303401b803602be225903e800b04fc00280af098a130c4288119183d02be09f8ffd0216082c0c5813f000a02bc27485cb176610bc28587a11ce63b1440f813f000a172c0c580af09d22ecc217850b0f4239cc2b48af30f4639dc5e38bd903c62f6c827830522962efa0f1c15b0d521d8c0f145cb831604fc00280af0b961d6c325c2851619172e09f8ffd039e062c00280af0eb60a2c52440af937a212c4de8ffd039e0a2c4bc4005827e3ff4085818b0696001425f84c5098605d405680af004a172c357864b1b7d1abe0858443023218ec8d88c050c9248ca325c0050986130442f813f000a3ff40e7828b23e1172e26184c510ae04644e74005827e3ff408580050417110c26d8117228218ec0568083108e054a002c00510de15e4105864b1ce615a4572420b827e082c002886f0af23ff40ad81cf0b96192e3d087451751172e12183639ce61fc49238f11023a19242e5848e841704fc002886f0af20d94273850921fa3f0467b87a10186047432487f115ca400c5dd904916c1001609f8363000a21c42bc8ffd02b6073c1058745051628fa105c24309ce1e8473987f10416172e76086ae800b00141b1857909ce04fc28487a11ce61fc42b48b0920922b5c148852b0516281a002c36309ce04fc2e585090af211d43d087a30f5a39cc3f88e770eda143c8968f11214a04740608649000a400c61b90491715172e1b184e7027e3fa40858401015a3ff405780250a0621a42e586f92139172e3f88e730b9e07240ee86ae86c704fc0c5829f06c620b42e5887f10ca265c2a389d88b973ff40e783d5851625d20e7c229039d0d8e0c58d050f4639dc1b183d5109e0a144cb43d58f421fc48e686491ffa08a422783d5039f3a340e791d910d9113e09e900286c7062c6828ffd0216056c35886a90802028405680af004a21ac273835b1a0a1e843f886d1239a1e8c3c08235109a21f41b1898b0ae20d8c3cd90530bbe265440b838b0b96192c227486b8ec60f540e7c1ad0102073a1eac7a10fe20a2c8a8413f831604fc1ea84c5098621440868bb313a22d1c60f83590cc2307493687652372301a1eac13f07aa2f5a40fcbbf018a0fc48ad841916da0e8c91e478b850a2b42248c28516390f561ea813f0eb630d21eac13f0533062c4f541e396da456c5df413f83160d2c0f1878b0532126425f84c30922043408b8175015a211c09f881f18aa045c8c68563073a02b4423810d1686139c095876504160f540a9481f89ce143460180c504ce) (q (ReplayFast.packedGroup 6 0x43c8f2815282d70a1448a41418ae61a72059c42f128901fe27283f10842106200fc005003e01fc0c980b317720504263856b0f421e8c739872905e626b42bc915b17661ae45af414189ca10a447180c50282130c49840b38326110c03f801f000a057427f819f0852139405984c7067615ac3d087a30fe23b143948e7705e648bc0b580f9038e3c1c1d1858b03c621e47498bb10d52136425e846d07de188c3c480bd0fa5078e78386490ed21d245af909f10a5067e00f8bb8828315e42b5824521c624f43d0835d023a13f476281411241064e00f807f177202cc263856b0f461ca443240b3800a007c49b407f803e2cca01cc4c702ae139450580a707e247f418381930f35007e42580050a06064403f81e3098e02cc2b587a10f461eb43f887290eda46dc1708443060200e400f819f1831007e00f8c1c8073078c26380b30ad61eb43b6807f0f421fc43d18729236e0b841808055088645ec0508e7706f22dfc749926d038e3c1c5c083570b1619bc1a6803915f90c0627f8b450a2e2c940a383790f563d9a170c1e3098e02cc2b587a30e5246dc3d6876d00fe0b849348301181e04ac6054301898e15ac3d6876d00aa1e8c3949269026e1e8476284e509fe1ef405e8141171d0b8603f850310ea078c26380b30ad61eb43b687a11d8a139427f807f0f7a02f45ab8517026e2ca40a0c6770e4a33ea059c1e309fe057403f8503083a02cc0a084430b22131c170819f18763a4c3f68613180d0b8661b8c390e96300a0a0c4c70282067c1808c26833f139c65a812a8283131c6118c39033e49a2059c4ff02ba050400286ab0f7a11f41a682e10886136425e809d038e3c1c2c583ad0cde034c0f5882521c20e540598e9885c311f41a6841d03c613fc03f814105c2051c33b8cfb091a123c42f844907562094364901f0c8617c40d8883685c312641708b8506030c0493442e185fa0d54170859d17fd126661186dd171111f6281841d03c6131c03f847d06f2126417e868917160d542ce8c048d133a4c30887ed0dbe2de4309c70f05e512665c4835505e21674601447d88fa126437d8f208933126461282e11715126695786110dbe2e1223ecc23255e30da20ec1e3092a1e8c39491b71681078e27f815d00fe001428181e30f161074221847d09321646354834d09b212f40e38f070b161be43ed86888933110c27281c71e0e0e8c32485911b1602f43098499098a10644b289690f6a1e32309c56b0f421e8c3f88e77239a25a43cb89668b2319244a4856b0f421eb43f8876d239a0154496447d883a110c3c581e309ca13fc0ae80050d561ef41bc80bd08fa136425e83ef038e0e8c20c878d0e1a1db43d380550ad6130c491447d8a06001420e837908861e2c0f184e500fe11f437d87bd017a02ec39181c688fb1e34386876d0f4e0154384892a883b01fc0f1878b028200144a884c10ad61e943d6870b0eda01544af86bf05fa184c936828b0d220d5c47b8591226624520f1c005129901fe425807e803f007c78341d788522d2203fc0050a0606444238141000a11f4263807f03c6075c272856b0f421e8c3d68ec50e521db420e91b724d201545bd41e3869a04dc0f141d7898e075c273875d0a161e8c394926917fd075e2198c2724d21ca43b38055171a19b41b48d8b028e1da47d084ad10be11241d58671223618a401f882506423efc2e2407f898e075c272856b0f421e8c3d68ec50e521db48db805500fe110c3b48b810e6e1d241318b8280ff131c2b587a30e5239a407c87ad0eda01549348e770f423b1427283310a0604dc3a4807f06b60dcc0a9828b0e6e0224526407f97260e0c336807e83af131c34284751102139c1ad87d10eba142c14287a10f461eb43f88e770eda473402a81d71809220644084430ed21f5c5c6835505e21674603488198664abc610447d800a11f442ec4c3128911f60028141108e2534272856b0f421eb4762876d00aa11f435f841d8cda0da46c581470ed23e8405e84ad10be11241d183ab223618a420e8825007e0c842ee85c488fb15ac3d6876d00aa139442e888112d224ac1ad87d108fa19b41b485dd12320a2c85b88fa910315ac3d6876d00aa1e8c73b854f050a220422187690d7d220649289130cda051c853828b11e921763d08ec50e91211e5a4878b098e15ac3d188458e5220ce8db8b428f5719248e68b468e931ef405e87488f17001448f4749826e19948a18725891e1c8e2ee83a30839039626380e48e3f110c26c834d0c56198481e8eba8db31314263893a8c7f131c2608934828300142818141032114c60618ae489031234244813b1f6d0e0e5ad8c4524d225a20a0c503253a050421d813702ba394c37c86fb1c561ef4028834d05b619bc33986770902128c41285b51c761b248ce90150e4a0e0c36c42db826e13fc78387ab0915050694e8503087605044238e5282830014281843b253a0b6c2988433092a05043d180d70e523934429894310ba2114179890f0bca24ca298c50311061bdc72942db906610cc94e8503087605dc002849502821e843d181370fe21ca414580030c9247344b1878b24d218fa001cddf08ea394424782db1dae000c70587230e921c7a0a0c13709fe0574114836d1e46066c0a08881247a343424541419dae19c416785310cd2050414e44338dd210ca419c5031106) (ReplayFast.packedGroup 6 0x1b761b58667001b04bc7fb4009801a00240a546cba4a63672322cfa51f3e1912140c28117991b1e2e886350de519f633e92930b161e4a348c69117a10a5e14b810720f51af626686c68d2314845db461fa2123d0c1be43c9869249dc30f42b387921c44159468f8c92113a344c6e90c3a3c52025c34f09ba428402541df804a07ac0ef454587e21512140cb17050229521dac6e907690ace19d82b28bef041408780248b871aec74c457b8dd232b431685cf0af61a6a1dac36f076a128485886e30bd215ea239c4430bed066617c8472832f065c0cc8128837306e401240b986b602e483a454589d642ea0cec349033911362e187b8867f0d0c2a241b3835a3a3419f81b30a79097e226812a83f720fc12f81fa8d030bc4239464f8c9e208a2adcde724b906c61a685d103610b3611483670f3103b62ad82cc811b03b404646118c220bf4291467782b60d2c00b46758dda42f22d3c6650b4d19be08e87b683771314445417b885205ea0a2c291028a0d140dd4669845e0092309c3f10e99183e5458f71125d09f613e898083ab0d340ea423f808e08fa0eac291233a0752254c29103750cae54a913117710c4e1828a0a85df1d341f88a8e84830a4490d422b868a1aac374862d195a30f42e784a883ab0a441b581d4837739dc3949144828b06b4355834521f608ac1b5829102ba46740dd81b9048205148a182ef0e9d075681981c90cea075477c4243845e17520cdc29106d205740cd822b068a467412142c786420c4c16442b7835a0cfc12f82ca848718b48cd924f03fe0514808414989c61394615414384860cac03741158cda0d9c0ad834704360a448b5900302923dcc01f814306fe486408a8025058e08bc15b449d893a0f6a300caa721a2301a2fbc4d921d21b02224c449222917c6217880a8bab0d9c79a45c586662b222dac337066a23aa18ac34309860c522c8c68f209116062728ab089132fb49348b3e86830d04369447f898611fa0f3c1e709110dee82b894c83bf13641bd41a7834e077a239c35d0fb90af61d68472856f0af415b457b8dd220ea207c3210ee10846108840e8a931bbc2a440c78662031a2b9c0030e85158e1148ce88ab31a542bd453186ce17da10dc367043512a637484a88a470cd436544b786b21752037c34500dd12d62638506893b1cbc824438d898e130c488438b871a0e2c291449b95be0e64567449989ca13a44d7447f90161e7c2e4849d0fd511f613f8a9688e72bb413f8a94883345ac318803e875b0a140e1c28914cd012e0e1804b008e1002193c4fd19f619dc20c405380a60eb419342098f4607d673b847283e707cc70281f51b2107ce10481f288e741cc404416f906205bc854420d9dd63cec1274201841a08046fd442181aa140c21c842088c7395c6dd8eb71ca91086425887e883b030405f8704883309b417543e780a6442c1d6c5c722690e8e1ae82448703110c1c0439f8aaa49d2107c4fd19f507f61f583e70ab21f920f3c1e7091507ee0d6884083e3010c75141ed83e207b40fd82071bd507e60fc820f1b2207f470241ed83da37ea1bcc9e9225623a20c9c19313250dd62928fda854f12dc153433f835a45cc7464303860635fc0718dae8607037c06e8d7883e707cc6c643018fc21a7a170c2530ac20932169cf2924e105260ec814908e50a9e25a85b50659077e0128831013d071e26284c3182d064e4eb854713d5034e2178afc818f0cf419d893a815f131c23140578c1e24e2001c00303262164436401f867e368471685ab0b0211fa002caed0ad226da001c003003e140c00280510df50016001801f0a06071c3eb87d880070014001401589fe04dc0c440038a061be400f86f70c5a1aa400187d909fe0db48c48137230e0622002c0150006140c37d8005003e08a42818191224a1ef41538f16802b007c00285030029014626c86008023004429889ae8023031406389868007140c0018005003e00442818005003e1be40c887bd224a1bec37c805105b619bc33984a3073e209411683d88007007c00285031ffa064409b84ff068a45ac06982e10dee18b400180af087219a434b882506f23c8c4ad83028007064c00f8503000a034c37b885903220dd409b8177087a035c70d8ddf1c9a000c0ef8e0b05a607cc02b40038c5a45ac0f48c9f000619a441242a789fa173c2e882a70aea3c3a0e3c3010ded01461b886ab026e014467381c70df5034e0698190810f021c0a9439f826e0b6c02884a309661b5433988250b8a0f62008c191026e3ff427f9125068a1a0437d86f91c561ef40e3866f0ce620946248f4706061af431b884d00220ae4845430398924774251848b075a069c1cf41c7826e0d148a1885f091e46c42c38f7b0606071c8ee43798d260c648e4881f204249ea1abcfb70bb6094a057c85f028100568b58191224a1aac21986650f7a137c8a1801506fa17a4057810f23210c1e142828b14110c068b5879d248a1c7c26c88250ae619a477d42e18886044c03281371e0e158c3c94193800a140c0c98190833f126c19241938326067a0f1d1b715f9067e0cf84c703c615ac3d18729236e21aa0f1c3b30327064c00f40d38f7a005662480150cca450c09b85d7091e46c42c380d3034e3dec04a839e838f0ae47a5419f800a140c0c8801f000a05ac0c9c36d04523ff409b8f23063e))) (q (q (ReplayFast.packedGroup 6 0x1a640798105021e053416082bb05860c7c0c48f73095e00fc196822f0bee01ec0ee83af1b1e1814517850a81e71c8c318850301c6115400984df06da05746fb8153062e060c07986a306da057415f82b9037e3dcc80c401386da140c09b8f230ca21a0c0878df7010e010421a853d00261a4c2478edd1f711c8e07185030dea21c238cc5030872109a385c2cb1f9e1bdc350434182a20b2c02081bf1ff60d0434e46058f461ca43d087f10c0a27fc6a889f28db7140c37b46a38a7a488a341cffd002902068d5839b004a02048764669898a131c4b2460f821e054c0438e150595038e42580e288bf183c42c40e3816e117c316850308721efc6dc80cb019a038c2fb8d9d07fa0b2c02083c68ca313fc09b8ffd0312043c93982ca8c7f13042bb84411f5d183e217842905122a7a302d0d7051223c222fc5030df2212c22f407b82a201ec2fb4167898e434c0b3407b83ba01ea24dcac31506436c55f43a3981a0e8c2ca414989ce05221e2c63109360df405d43b7878a390212ac62104a909ae1b6815d0196033413583b686ff3dcc1bf42018402361224dc6310c421a4c24d45cd836a0df22d1d21f0b0a0c8492745858cd2487a2a9c36d02ba02ec673826b0bd6105a2a3c321052a0df4139452186da05747b981c9059107460e885a3044112d6846914289370df48a1445184da46f48ae439983a239e203bc07703f50d0629485250d050c564b1852112990b1682c87f483cf3b240f342b797762ef45da8341151d09f626384c111cd05a63078ba082cb13142608c24824309f44db40b580562b32046c29116c900ae0b28145011a0af415b8121005602d41a286b10006140c37b870b161d02d62b982c50aee0a440b487a31cee1b3c3049033206e0a2c476402b856e05140468165057a04844cc84e7066e02d4015896d11be171c654852a82430d144c38e3d15e604845738ce50c664a0456992170886243c5718fb106290486579836502b221541a284c50d4a15cc001857708822b4c67b907d1f8243f43d18fe70522194c32b85bb0242047c05f878f1002243c81b8ae30c120e2c22c42b7828a02340b282bd13260adc57642c58ae60d64262857702d23f043d181231cee2434367828b0216182416a8a00856f15cc26283591f820474091839915b502d61a280b48413043c0a94165828a140c15e816503220234319811305aa20b4578828b141905960a28f03057a15cc2718345011a0514085882d10c6265c5788b1102ca2bfc0ac8359088210bc28384510f421e8c08e8123023e048473987f10f1e2b7c24d817f210e2c8405f86090d4e3c4483e84590e9a15c432985bb071501963198f4f052a450490b8f27068e474c032804f0a764914742807122ee48c20ddc1451e0505a61a284e9016b13141048508811b05140dd80b480b7016c04681688377140c0c881bb132509062b982bc8377042c27484c50a121e8c73b8aed03761b3c14582bd0b8e18248778a08813313f435584431ffa056c26d91412172000c92484bd072a026205ac1450b9a264c58d874315da2c641ac80e5122a02d47e081230b2a0a2c1448291141214ac53340b5892e13043808b0f0482165204bc2910692056c08584011c1e0b1492b809701690a7630482b682cb13142608b10828b05940a28aec82cb05940a28b32845b181414e40f18d5605748a3822d01e10ee68688b4a845738dc72e8df90aa6391a0fdc3b91f2e450a0b2c2bd028a151c0fd818b0b9a1d0c271850310b208ac3428585248a171c49b84c7096a1e8c3c08bb902ca2eb2115c63f04562f4a31fc1fb031617343a184e30a06161442c8937098e142c31f87a28b0b0d1437d85848c7f044c319905905aa1dd20fdc5cd0e86194434283450316161434285030df618fc1a289370fd21e8c394828303f6289a328cbd30b9a1d0c0c5822b178a24dc328856b0f4641645ea4651977a2ed482c85e58f4615da2e6c003057916161b8815d0176339c89c8585045a105a2c8c5e51771151e0a28bd70817151c5dc43ad8a9617320eac2f90ca1066e17c8590828b0a145668285033605141d685731632062c205891501a612543d6876d05161e8c394837102ba46dc28b81d48817034c205849483ab2b540ea8a0488171e843d187f10e52102c48d91b7160112a686691b6828b0a140cd86db03161c642b984a909c60d1439183370da61a8c3d187ad1cee1db4367828b07b618240a28913250224320a2ce770d9e18240dd85c70e5213140a28e6922f6280407c80a122a91c8e1a28919066a1fa43d187ad0e521db4734828b07b603e45068adf035a3f9238cc18b11fe1c64484828914ca1c243d187291416298a38cc91914d6434458546db963e2c2438487a30e5239dc0dd86cf0b8e182436d828b193e1c6236dca6921ae062c48b44a98952062c36d44a9868a1fa43d087a30f5a1fc43b6840b0516145c5908a0f15c206b425446db92321ec448d46518ca21b6a38fc64d19ed1c4626384c3128d16061448ab28387139c2c0419b875a15cc0e18285159a20b40cd822b01a60e3492a8adb163a196467741c3850a070c56641f58e521f9a0e1c1c303160d142b98b1b122a07d43d187e88e1b0d140ae8369052210348cd919d03fd1c2e3198b6525021a8434d829524c1171619b85c484570dc411547058b6e2032371c56b1719) (ReplayFast.packedGroup 6 0x1e8473980090d5204b407b915b21aa0a1c47940f789d2435435f40e380ae13a40168349010a1e8473980090d5204b4541915b1559015e009827d00ae17bc24a87a30e52430c07184e511c9038e86a828711b902164a1850880932a642628084805b0024009802d01ee038c009804880af004c4c040498db20124274810f00ae17c486a893080af13a428487a30e52014648091fb151901264be88e309324352016c0e30012012402b814900a200b45154051809213a426285090f4639dc3d08e730012015c0a480e300a1052608583470522490202bc04909d2038c02b810e825b0a440439240821f24ec86a8a9880af012427489530a121e8c73b80e300ad041620e822680af041486a924d00ae24d2082ca9112021fdc54b40f7a282180c2078291063203ce8f192051e81038e024828b01c629143ad40e385160a244fb40c9851614d2058c92121a22d82042ca7d0e662a3a03dc35d02461c0424b8fc080eb2d842bc8b6c80e310a40628244805b00b427485090f421e8c7398e770516014615b900522b60c145b18b6b209e2da2024c01312d5011e09184b6805b2f1422b81648013004c281800902160642004c02d0012021428181530082100426e86f90c060f240f9829118da01d403d40418a06004c0c8402d80121aa428180130082021402381130216021c0164047810a004c0048503008e012420084dd0df2180c1e4871706320c8403891608093002404281530026011c02480510059012628180130191011e2818041052240a4058400981c6140c0098041010a064437a810b02a6002409d804903e607942928583040206fc023871880f707942c182008093140c00981910216054c079813b1ffa038c03d9141245a315418c80491e9a161203dc0130a060644085815301e604ec04280130a06064408586f5008203dc18c80130a0601040c880850dea042c07180f7064229140a9811d244601ec05e8f410bba109c20f86fd21c6467c4bc40f78c0648ac61f830281e7140c00981910216054c07180c980820026004922b06320a4c06440e385220d9c28180130082021489281910dea042c81b8603245a486418b863d179e17541238f010605021e1489097010217da042c0130a06021c1b781910216100426e860306420a5404240c98012052c9158e2300ea3e6a043c08706de004c28186fb0322042c0a991ef023a03240fc82e300ea07942c486e0819314b45228595072225aa043c503002601043558291212e02042fb9029010e02c62008190810f140c0098291212e010435580810bee40a428186fb0e31021619185eb0bd20df40e48ea507b100b691c8085064a1e843d187f10e5200b404390d511de412447e408793fe41244f9402d805a27f2042c8f521aa27e2040c161048501ee8b082770a4a396461f83fe80830d1c0c8401386da004c020880f00b201ec06580cd0bee0b2c16380811f9e1a7435086630daa16c413940818082004c0a4807b80b2203c1b6874f0266053416582c7243e473c13b82710bd2084c11e869c80b318841e240418316004c03d914f0d56140c8d280cb00b217dc1a480e300820224042929d08761a0c1cd831f016202041e3826b03f6154c07b92190592450c3b7857f0bfa0324019ce4b1c5239247268e3b1b720efc01940418692032c8a7836d08a249041e38547008218dc16540598a06004c3e6807b229e032c2fb80f3026e1f3c34180870ce6021402180412082478430780590c1215644a9843504061bec30d818281e7004c03d914f019617dc28187cd01e64884042915707360c7c0408feb0eaa19fc16391be81e7004c03d914f019617dc28187cd020a455c80582cb0a7a17ec07941058026140c148810480f7062c00981dd0692043c03d81490e9e04b4099814d03da06848a185eb0bd2072429082cb052a17320d0c74f029a0d248ab9235034207c48e08399039107c6099812d06da05741cd8679045e105a0d0c3490a020db466081a10a4107b63a7834906da168c31b862506fa12d20eec50300261f34087807b22ae05243a7814d03ba07b437d80bb06fa189c8e082c723be0e6c05b809e83db05243a7814d0266140c3e6810f00f6455c1b6815d0eaa470416582c70df602ec7cb81ed0a3e09c20f6c50302e640841f441dd802605243a7814d00f6140c3e6810f22ae0db41719223058e17ec1be82748307286451d8a390a4e288a0a4c0cb019a17dc6fb410f852204d484b874f1bee032c2fb4105826a3d4c13686fb017503ce8df867e81c70a442f6402da1ae23e2009c18b0026038c28180f302a2041438580e3053e004c14891bb01e6041409a8f5323aa1f54342909702a2076c206815d0d26084434a810f01160eec70f8e471bf239746ed856d0059043e0218e1f1bf23974103822a820b0a448dd8151026a3d4c0ed840d0a061bd408282cb0082402c3418f98820b054414881351ea6076c206815d0a0608442fd8fa90ee61a0c04382cf04da00f402180590ab210ec94e861b08c5004e07180f300260224281882880f704dc104868280271c8c009807b068203ce05b80f30e3101ee391801308aa038c28186310c4201ec0f8900b01e605cc4a4810507c6212c729410582921d0c34f858d07ca07b420f86050a1503ce07186da80f702dc38c87230c4218c400981490e86038c4a4836d02ba)) (q (ReplayFast.packedGroup 6 0x62415e410b85122cb459787851669026e2638009154e29ec04cc7570a15001e003812480b7062c42584e300b6131c867850b0f461ca404c809b236e2a8a04dc009151a1d74536409981320bcc30040979216253c4a5878512d1024e15889fa808b062c022809315220114049814b1269024e2c080458126002402287bd00b6042c08a8101012e026c23e8aee812f1ef400480971776434454b410b80b6011404987bd098200240858145013649a439487a302020a142b58b08820349a439487a30201042e02d804501261ef42608009012e043c93487290f4615ac1448aaf0203067c1bb40978de20d4404b409b826e0dc421986650e3a175c1a88f070136191415380d90201025e1b8880f1eb2199404d82a71e0d011602280970e86138c2bb87a30e5249a40854097926e01163a184e30aee1e8c394804524d243540048a768127048404b80931522052e8688bb48243024c2c04097812624d404982891209024e260805b0126025c273811524d21ca43d188590a1504560048a6d21a22cba085c00921aa29b204bc009012e1ca43d184c10415024e02d815709820cd4085814524d203f4393872b0e521fc43a987670f4601542bb8743026e045435384e706b64734095850b0d1619242b88f07087e1d342dd840902420da4174828d0252024c12e85e70f861f1c381877d046e196c2fc82b482430a241428a5e822b051493487290f4613042b5864a8217016c260810b026a0454273812124d203f4393872905da1fc43d182fb239a142c32490a70a5904862608009051229cc21481a30c920a2c85389f0822b130400480970e521e8c2b582891561042e260810b021e49a439487a31a09043e004828914ed042e2608009012e1ca43b387a301320154371409980120ee453d4097a4d2348c53d40758e2a015202dc937008b0a2448340419aa21cbc02a4013851e0bd41594009853e00240098145024200aa009c29f001200ac0098041053e0024120847500560114085921d077a09fc1428160808b0a7c00481ba80830a7c00481451406010414f80090056004e00984c504fe0a1454c4041853e0024015827f00b60a7c0228009048211d401582850081016e02d829f00120514501405b853e0024015827f0026130414f800900560d8404b4013853e00246d4802a8013004c0048149136d01263948e730d4a05640bf819700b5010654b8a7d00f62a4a004c075029600240208f27242e13a442580490a1613145ea8289158101263a187a11ce605ca004c009029601d40898041022a043c04c828900ea052c004804102260454087809900921f8c0b287431b021314562807b150d05968c686090d9e2b0204cc0990e862f4c6c084c500f62daa087c7a100920a243d08e7300ea044c0048041022a052c0c18099a282136c08984431cea18ec04c810e809339cc03a81130012010408a80490a1e04740b281838e8605ce87a859482cb450426d81130886054c044863a809301d40898009008204540a58048822b0d1c08a80011fc901460288a98829701d4020806500ea0024765863902260b1c02081a122820c64922879d0026140c37c861f064503de425849480eb004c03a80f702930a244c04115868e0a445cc8081212e470c01240f780ea052a04bd005155101d60a48289008201d404b8149022a03dc3a1816303920d647e081230d7d0456085834702b60a441b3837f210d03de0a482890292140c0208075012e042c07b86f7022a13a40e4816515860d8c7f4416582160d642818fc1023a054c04481728293010403a8097178a042c0a480f70e8605940b1818282cb0dbc355810b068e056c148821b210e486412a414980ea010404b8bc5021f21cc5eb409782161374200862d0a320ff493b82c706320a542b09167043d01d603a8289021d01d60878359029201d42748097039214247e087a31cee04740048743024620bc5438a8119362a1204bc10f029201d402080970e8605942608ab500f62a020b2c35909d214247e087a1024639cc0cd410f821e01040858347001205941488bcf0a61043e0a480750082058c3a18097030613040878bc2830713a428487a11ce643d435f414982920a240c141a1836a42fa0c1c149030613042618aa0833746d453f418389d214243d08e73236a2ab20b2c4e900820adc42c80c50745052603a8b3d0082058c35f8dbf06ba01c45dc407580ea05240d080090e860d645618249235a2a0426081828293059403ac04102c600240f4807506660524124819b0982165424e8c4083370ccc274850910d21afa0a4c85106b20ccc2748bf51f82099405e811d029101d65eb82491b7e01d486d8bd282cb13a40cd8165037e072413d868f0935072626284c1156d06fe55c8ac9158e1714369416595362f141b281650d1e33da0cdc0410a06002437c8ff90c12068456182490936130455a819b150106860048a9b15220924260816483072a2438f8a8482cb489454b4161a4062a6a0a5c013136d052662c8a5b05f20ac45cf412d902e1a72016c3670059043e03d8b6281ef45ac3328f590bd617a41be841924761a72079ca9b0af22a3a071c2891275015e336844e805b07348a94009801200b402b8113248a18e486282ca80af002401686a9069204b40098057021610048148319064203ca02bc05709d2038c0168349010a) (ReplayFast.packedGroup 6 0xc2418583591396276c220861313ad01a600a818300fe3c0c14f89b702fe1d0c42c84950f461e84762807b1ce6041c8c5819b0d8e0d3c0cf812f16be130c034419f82be056c114836f0d5a0df4191419b95c6130c0348ae4830726dc0bf87431b7e36043d08ec50f462eb40348bb882ff000c00a407f802a000c3a1807f0abe0264620801500fe0cf400187430abe05fc0c1818b098a140c08686fb1b0214343d187ad087239dc3b68dd90d6a0aac3dc89e68307000c3a1855f17a505fe03f801500061d0c2af84e312be13140258c1480ff005403f817f031630dc33489650ad61e8c39482f3183501fe03f817f13da060c2618c1a83071d6c61b417f80fe0bf428186fb1c3d01fe00187431cea36043d1872900fe062c0bf407f80061d0c73a8d810f461e8476289bb17622ef4034c15909c60314038806907e201fc18584790e0d05fe49d82f3176105ee0c281cd0a6505a62b9801481e3140407841658b060baa074c0c501d2456a0b0c1ff0d3d057e26d8d54825f2eec09789ae8297199434f4139981e301c5ef84e5084a02ba09bc4c108560e1c28387a30f1e116c22c82af1bea4084714412f96c20b7c5974129a0b21cd2092c7a30f5a0484394876d24d201545c8412186761e8c89087ac822b1644576404980921d9a088c7631341043e28b89a8806b19942408034820b1314352835909d205641988dfd0a16096c3d187ad061a39dc3b69065054643da032c82d00c903d61b390b481e70c842ad408386b2020a054c15f0599029632f8448813f08d400a409381ea08b2015c29f005501a6271817a809710bc86691fa808f39cc0ac8365225a04140944043885e433200ac069152a011c025810d00d2024c054842f08fe010c5ea8401249200542818bb908723d04238404b80d2027c2818093014a0024023804b012601a46df8015136e01a427485090f461e0421785030872456419540a58bb21bec0528e60813f01a402380150012027c546897d14da130c0ac84e9085e142c3d087a31cee03cc54c86a5067a153c35a8a910c1229e421f82ee81e701a400a809f12fa2a34261884f14c2011c32080f2813f01a4049809f10b202a423f409f813e01a45ea410789c613a44d940b181622f02052c5c917a9027e004801500d2024c02380a5136e38f41a784dd098610bc28587a10f461d4408385c70d922ccc5eb809f0c120ce414782d9248608e2083c01500d2011c0528e3d0126130c217850b0f461e0419540a58c820af204fce7300d200545b38bd7123a0012021c0690085024e5d680698216024c05284e90512130c083809f00d20cc4261835909d21e843d68e730eda143c0bf926d21ee047405e8a8505f6213c4fe82b114d1041e26180a50512041a04fc4c309d201543b5879500d1024e14480a50012027c323810f02220d6427488130f421eb4739876d0a1e05fc02a90f7023a02f454182fb01260af2088c4c3020f0024083410f954a13143ad8a9e813f042c08780a509d2204c3d6876d00aa1e843f880a50512011c15e8641013d042e1448aa2820f1d6c539409789ce025a071c4e30dad036e1a7853a819727a44ed8099134102c604c8bd4815716ec2f383f50f95029614480151301027e14582bd13f62b0c02d8a82813307dc2bb409786b60992041c36506c22bca03bc12f052d018e495854f1249016e85285dd0ebd01462178098808f005478140458272054a021c015136d007e333801e806f0bec52c4033898e2172012c2f1008d007e0758367001a009200ac2bd0316212c28184390066007c2ec80cd008a032c0f58009002a140c72986fb006e386c6eb8e4b1c9e0aac1304037812e0ca48a1401f816e005428086ab008a057428184d90872029400f8043072a020c02880cb006e0c7c0c080bb2286463c14b8447053612f41fc852f0d1a1ddc6fb40518a02020c1b887bd234a1d3c03b839b07d608bc660809f23be0fdc0314043808a00cc021844305b5010e00a804509b2007c0528033006e450c06680cb03d601440219195063e0e745cc915680a337dc01940378a021aac0ae85c1097a111c222831f072e0df2019c84b0a0610e405b8015234a036a00fc503002a10e402284d9003e00cc06580cd03d60e04235805b21b100ce3de80510e9d007e02280150a0610e442580b7003e032c06681eb070211bc0fd86350c460df400a9143017615fc004804508de00dc019401f808a00542818439109602943de91a50e9e04d40a6807708de03dc31a86230f460df4394801f228502961b8853b0dd20c4405d8ce70d1202ac1be409b851628da00fd157003e3a5c0b4409786520fea041c107029a062202dc44701050146099814f21b1007e00f857f04950056022805b0e8613fc09b8f670316025c00a845f1292192427380090a16068c04d87a30cda1ca473b903b00a2042c86790ab01c5026e0d18cef06be02c453e4015808a016c3a181150cc2044408380150579025e02d8743008a172c0c5809b014a025c08ac4ff026e3d9c221848b02ba1aa426c8483022a362c14b82db00e602740ef411589fe04dc7b3815d0886122c26c86a90906162c0c580b70cfa19ec23684690a5214dc088839d0eee0fe41e8809d0be9026e0e1809b121502962e5818b022a025e04b90d1014a180423f8c3a822b016c3a18137008a13fc3308111020e)))) (q (q (q (ReplayFast.packedGroup 6 0xca01cc169008a46b42ca804500e200ac1b38169002a08a412c803900ea10bc01d8c0880eb00ac8cf8edb1bf901c60b48045235a1654022816906ca15e4271802b10b2142c67787a10c9239cc923811d20062cbc0158015008a0d9442c8245017a08a41b3816909c6142c3d0929703b205643538cef1ce6491c23d874d07de01c401c80b080e3137405480518212002c0d34045808a1d6c0028c34808b01140ac8169000a01c421480c50ad60c2c87187a100a20fc45d940519d8a138c3a684790f7501160028bbe807300541a5815f015a043426d802b04520d9c03b8109240a0112015c039005601d4028402b80ea0e34273807500560514069850b0f461ca4097810080eb01d4142840a81272eac3ae8934811b04d41754087926e1d745d6404b800a1ac40bf87ff09c61314607804b12a90216002896280eb0a1403a407b830649a203ac039002a15cc271802b028a010e002893d222e2ecc2638043103101662718005127a2f1c88b80fd02cd00e60c5802b800a064c01c802b04820d842b488151ce61cec3d087fb0aee00cc8d6907500120d145be8c09011a305201dc3650d4e13a40ac84c1088215e467b90fd20fa3f9c32b80bf015500e62748159007202d4069803b0d4a131419e850b0f4639dc35a86b70c2e183402883650af233bc3e881b70ae216dc3b0403b80a22bf40bf87430e8a1e84739924701a60d9426182450fa233bc2b886490ca611ec0ac84c309d21d143d086a71fce0fcc7399247023e02fc06080b5013e00ec02c8af0807702fc06087450f46130c2bc83650d4e05641988097036e037406f8fdd0f861bfc4028703071e069418682a10075016604f84c306ca1c7c3a287a11ce6491c08e87a30e5202d4577810100b218ac086869d08de3ecc0a9405982b2130c27487450f421a9c7f383f31ce6491c08f87a30f1e02d442a8ae70716116c31f80ff054a0ab40234051800a2c7201cc17f000a15a440a80c30e6a1cec73b87fb00721ac426287ff18322d0c451904d214a0cf404f86530cae178435a86b70c2e203201cc5691ce61e8406188150072413460b8c110c9219643268577086200545be8c1518122f741a683dd0c5613647f1814080732054019c005183100461a588311d3100163558503000a0dbc008800923120d141148003003e00cc02c80330d560014008800906de462400f857309c601fc01c884b038e142a01cc3450f421e8c03d8e731cee06b40e7906921ea171c1bc40338d560014008800906de462400f857304520d142bd807502ba062c4ae803300a21e843d187ad0e521e043b6808100720a2c52b851711ed00e65dc8937175a131c0538039213615745e040818d7e2d9c8db8b7c80eb004400486ab000a0dbc8c4801f0ae601d403f807b01ed00ce0198d8080ff1afc4d480e516cd01ee3d08e7321ea01a61ea89b680b30574280895d00d201648c3831f031204cc0a682d50b4501d6114834506de06b4746805120d20c8c0aa895c80d31bec3e680bb22ae06a2028c345035a3e1c4129068803f0d14040808705223f9484b81b88023007c008817f0e86138c5a184c3085e142c3d18729236e247c0c589a10eb62d2200fc0111665001600880b5050a00440a28859092a1e847398004802300542b984e3003e014414f806900f601fc2638011101e01d4025884b0a1604841aa8b7c80eb30cc03a8b9c802301fc26380150ae6138c008884b0a161e8c3948285025d01fe008805100fe0214407894d0d7e06f43844085802205aa03fc29f00a2005403d801112c101a600f801100fe00542b984e300d101fe14f8051002a2f5403dc3710dd2476c1a683b519ce19740784069898a24dc0258bac803f3c0c008c18b002a0144034801106620a7c001834b022e1d0c271884b00f6131428587a31cee1ad4304807f050a057c4c980ad14f219dc00f809280ff212c262850b0f5a1db402a833106b204146fe90f7017a0bec0388595160e158c523407b80d2014406d801113d230cc4158c1680d305fc3a184e30022212c0348c0d0a161e84739807b0132276c8da8c2080f7303414f80cb0eb630ca034c0510dd219042104011831605fc08387430022136c02880db002a04341a58e75022e05d442c850b015a1e847398069003e05cc4db40699cea26dc57688590e2500460bf8051002202c43a140118c820354374850310b2004421c8dca80a30214057807b002a01a4028817f0e861c4403f84d9053e36043d6876d00aa21f40668b9a80a305fc3a184e30e2224e40288bae815f0214034817f0e86138c620850d015e257a0c1c7290bc902160c5807b80d22f4c60a89e709861d6c6184069802a060c03d807f010a1364034884b053e125414287a30f5a1ca43b68055025e03345be91b70d7d04be0f18914819b08a48df834d06e2057494a80a90d5a0334097418380f6216424a87a30e5224dc1798bac825f2094364854324b90406487833b20c1038e49082f316bd02160b484e300f602143d087a30f5a1ca43b680e300f649b41858309128604bc08091b7181104be4a8894d0a8a2512071c07b1782040449b407b831601a600a807b02fe1d0c271806905fa0cc403f8f030d8e038c4e584c304ca0a2c424835512ea05ec2ca40e386620d6407190050986300203dc17f0e86138c03482fd06620b5c6c082650f42) (ReplayFast.packedGroup 6 0x112c02840258cca49e410786b90c8a036200bc18b031e00343a1800700361abc20a848f095a009401f8229002e3edc76b873f02de040a00bc4dd0c520ec403c806d094e010c39f80170231010e26e84a704520d2c7538ed9027e1a64110925c807f000c8f48053009645e430c80430e761fec3688008804b00343a1800700361abc256848f082a13743148541031e0d2c1d584a7004a187434c86bb002e00fc06b8231009a10e41f6808924b9009600d86af091e0eac8d884dd0c5204fc05280ef064220c422e8108802f187435d90f9007d001e0c7802500060e24003800d0e86006c27e80610ef6005c37985d10aea3c3c303837c802f056c1a5801700461aec02c4061801a1d0c27e836f0d52062c114834b0886057c0b8832280b317fc32181b101e5014e0018aeb0d2226d2011c0030045001e003800322e9012e00189911392279439089d48087000c8da918b16090036001800d0077063c3594025800616f2006c18f00062d4c00680050076062c00189e300060cf4012400d8006010c006818b000a00ec35884670dba199c075804b044a016402988c311150166001897f13921e144ea405380061f8c73991b505122aaa025c34b1062000c114828b05c205ec52a40438076000c35885bc8077000c0c589e3000a010c0028045000600340c5803b000a278c0018187227900ee01d804b00063142025c00d0c82002201dc18b0075011600191488087000c198802589de00945cb403b800a000c4f18003189e000c19882fd21ee1d9473991b5185900e637784a68067000c359400d801a063c015c003162d003614280068013000c62940078006063c5e64005979a000e002800d06b605a401984c70006354432c87f503ea33ba001c005000e00240158229000601141b6803b16fa20e40404033800a05a401c8d510ff61e5424a8033016500e60038009005608a4001804506da00ec35f400d80b2131c0028007001200ac1148003008a0db401d816909c62164006850a800b010c01c84c702d2138c0028c19085e12a2021c00517ad00ee1a2870d21f604d4206886123e5009e35480a9003d001e013816909c6131c00381d70a161e8c394800710662cca013c0070066247a00ac28b1475001e003801502d2009c3f487a10fe200ec6a887a30e5200cc02187370992038a021c169004e1fa43d087f1007635445ce403b804e05a43f487a30e521eb43b6833b09c6282c0198005008601545c14027804e05a427180330076131428487a10fe2354435f403b92760104495402782d2138c0198005125a25a426285090f421eb4739876d21ea015475a4015807600ac0038169002a131c3f487a30096009c1ad827b20fa0a2c32485dd0e8e2962013c015000e05a43f487a300962f5200ac0150076001c013835b006600ac00285030dee258470f84c505f641f446488f6804f001c01d805309ce00cc06380050a0624ec36c85090f4639dc35a86f70c12387c01386a105560aa44978ddb1bf245b43a0405382d200cc015805306b60e4c334827b20fa0a2c32485dd0e8e23e2029c0331276157c49c403b800e00e40b487e90f461ca401980c7000a140c37b8e1f0e6e1592003c053000e05a401d87e90eba1e843f88d5116f900ee0b4803301661254006c7a10f461fc43948d510101001e029800d00c600ac00a84c702d21fa43d18729103248bc07d80f9005e1e84114834d06ce136400285030eba028c00382570df21b2423786290b9e11b40ff84450d3a209409685830b423ecc775808d252e360c4b94007802a00ac114834d06ce0b4426c85030d8a3b0c311882503b64a5c01d8135109610e46f08e0d00c20654003403b807626b2031c015069a05a4029800d09b200cc02c839300c618ac75d86290b9e07fc7f1869d104a0a2c2d088f680c700cc4af4059806624da029c03902d21fa43d18729000a0bcc60c404b8e6e001428186f71c3d01160198f02801b00cc015817f128600343ff84e30a121e843d187f10e5239dc0228d51002a012c198835b012e41f417d85dd00a60614092806280a7014c03d81211499014e01988f5013223ea025c00d0066250c0bf87ff09c614243d1872902fe1ffc0228033012601ec04c893a808b00cc00283830132012a006c0331286011427385090f421e8c3f8872900b20d6c13d907d0c9217740b48d51010200ac07a81db06ce0054006834d0452014c356882504a608fc1274059808a00cc04340458066250c0b484e30a121eb43b6805900aa01140198005125a01ec5c94045800a00cc0b4894309c614243d1872900b2140c2e58439008a019403a807705e604e203bc03302d2138c00289551296110409b4075806600144a0807b17dd01960b4802b1c360bec03280718b5244ca032c033000a23f403d8a4e808b140c21c80050b961be47294039810a00ce019803910de062c0b48065008a27d41ad85ef19de196403f403b8bde00ea032c07500e221bc1ad818b000a140c2f780770986215c4cf80650a0901de00a818b02d233bc38f8659135620b44cd407580e21aa401580150316056c088407190de05a40c5804100fe01164378015031617bc01d84c3139500ee1ad802b0fa21774145818512e900e60028299006700ec0b48033235a165c01c403b807600e401980150056061c064403b90f600e2019c0390986)) (q (ReplayFast.packedGroup 6 0x1b417c82ff16fa290c1b5819d05120a14551804915f9009e03f805700da063c4a2833509da193404682f905fe0a241428b7d14862a8c57e8027009100be03f8bad005e305401a8c19012201fc02b806d031e251419a864f09ea2df4142813d05222bf48018d590c92290c17f808c806b305403f805700da063c5d68b3d16fa000c1aa82f91812387460b834907c221aa017c07f09ee00bc60c86ed029600ec21b803509461ea2017c07f00ae01b40c78945001e00bc5be82f71486154460b84d3066a0a24551818d1396490c8cc8727053a1ad202bc29f175a004e036807f031e251402d8c11002606344e5835900ca305400782fb1486015c60492690e4e39cc8c2910f15fa02f42b1810a80af21ac03f805d00ad019602d8c1100fe004c0c689cb06b2063c4a283930c22306460b81ab0215004e02d8c1100fe063c4a28b7d05e2003c60a80030026302202dc065182a01fc0c7894505120a141458aa315fa290c02d8c1906de06343f989cb182e0d64308405b982a251403f812b0eca1d9c3f8872924d23024001818d00b6272a032c00f05e200bc5be40578512003c55182fb0092290a023c28505122bf40a18aa2805f01fc023802f00da015c4358bac805f04f403f84f70cda3d9c6048671031a272c2438c1924d21c9c739912d175a01fc0c689cb05f6290c0e680c315f9003e03f807700da00bc60b84d70dde2eb40078093031e30244a2809716fa04f41448086801f003c0328b7c801f01fc0c78945182206344e5807700da003c4588c0880cb2eb403b806d00fe00bc60b818d1396063c4a286ef09ae121c60c8065181249a43938e73248e0a2408e8087810e2a8a032c07f00bb1bbc41e810a805f01dc036807f175a00bc243818f16fa25140078097181100be03f802f008f063c4a2402f975a306403b806d06b60cf41b987671cee153c60487651ce61a94451807f02ae134c03282ed0a460174289802f01f60a94608830d031a13b4047823b0b72272c8c5804680ef01fc0c7894500ee2eb2028c4d306b6098c29187670c1239dc028409780fe046c29c8c170c124214085407780fe154460b8289050a2a8c57e8345031a11344e5400f975a251404c809700da003c4e580770d02304204bc07f06aa0cd431985ad1822025c7b4409985e20bdc0368a43022618cc16a810a812f39cc03f90f5012101de03f8093182e01dc60c867510d5024e2a4814d0cc1003e0c6807e80072eb45be8945182a024c036835500fe184400780031832097c048400f86aa184460b807f031a272c32782df1832003c608409396fa2eb460a82f906aa251403f8093031a1e744e58c170a46066430485ad0e85024e60a807f01222eb419a82f924c61d9c03f864f033230643a18513000502460c689ca80a30144350408d86b60812043c4a70c5214bc335816502c102160028bd30dde2f5203ad0af236901c60428071031a2602038ca9500e2241c55d808700ea2a0a043c33521ea1cd43948a0b154501d654a8359010a121c561807515821544036828b13f6021c39a872905e62a8a043c4ef221e2d540be80bd2506299a03aca9509a60a142cc8a6700b60a2c4fd4071801a2aea036c06d00ea2682007c44309ae1aa427b84030d8211cc25e85bf001e15d41d384bb0b0e3ef2036cb3300e2247c03688450e6901b60368b328007000c763408580062af2040c003185901fe0018c1280f7000c5cb407786ca13d428987f50e6a3c440be86490cdd01d6001818d16a501c6001818f16a501b68da8b4880c713342cc4061822618e4236404986ce0734024818500c20c441738f5300c601c4899839f0a6604f478d4063809210dc0c2806300b20e7c0308311039a0d9c2be85ab05ce1a5c1288217084d018e024818500c20c440e688028093012403183110ac646ec408406586b61532031c1850ac6073411480950bb64ad47a392a90a8606bc7da85550439018611488671d3101662aa8fb480a7135c377851c80a31b0c3179064809b0144576403b80a601342d2803b15d9014e02685a900a30a0c513404d8b4a00ec2d4830680771bb401d804a8073135c01c404b86de40b201dc8272165001e001803b000d0126003852b0526073a021c00314a900fe27686a702ae134c0f081cb1ce61fc4923912d1e22429432b847b0e9a024420980aa804b000c4ac401b9c3a0d6426983350fbe12dc0248764802f000c0c78bcd000e063c02240118d96004472483cb1c5d00461e7917e800f000c0068743000e063c00886650d5e119a008c003000e062c00b803f001a1d0c012801b008608a41a5800d0e863d6477f8f410bd2004417085d2803700343a18007002e009401f82290316063c1a584dd003615042478439009a3d040ba81510046012c77285c30d39012e1f68eb90e82093201fc01703160352012c13b00e6123a00bc003002e00940c7800d0e86001c27e8665009600fc0a78131106210f42fa404b831e00343a180070cca04ec247806d004a10ec1e98152804b000c0128017802e010e0c78466804b009400b800d0e86001c1a5815b0d560dbc27e86651eb246c401f85e9027a04c41ef85d30021009600b8025031e000c2334025802e063c0068743000e0d2c27e86652362009401f814d026220c40ba84a3094a079c0d3804300060a02021c1af03dd00fe24684ad10be) (ReplayFast.packedGroup 6 0x121c002408b81ce0012043d0850009020627b800480ff13e4002407d8dd6001203dc4fb000901e6377800480e71bb4002406b993e0022033cfdf06010006000822280cb327c0364047808e000a030caad05122ee202ecc29186601c44a6803f1869015e0018c330b922ab2025c3350666241a01ecf510fbd004673e912b21960eb2005d04300250026035803d000a063c015800900220284005804d00d201741458061177224dc5b3800306de13cc8ad84d100fa1ce48f58592807b01f4002818f00560134034805700ba0194025803d00f60a2c64c8b6680cb001428d802b00ba01f402b8069009a0044002800900ca01e47a0874300ce01cc8fb81fd00f61454787407d805601a40268011000a063c408800b00c20a2c1a989371772000c4218b3100da0d0c0178bd480f700140c7802b007a0a2c5eb406b800a063c015806a80f300ac03c8095002101e68d880d080d72044008405780ae295a032c005031e01ac1458b67005626dc03280111772028407480778846000a035c02b0015019603e8e5a80c302dc11485f2808b04a40364011805600140c7805b009a002c1458bb9136e24dc5b3800306ba456c5988735065e1e0474c85c70025002e5138003143e23dc4ba8a4706aa1eca004c4370012002c2fa80111d8249bc00a4011801210dc02d800b0bea0114026822904e60c3c030820d00210186026805b0452002421b800b0bea0114139830f049a0b8438d802b0b663e3c1ba802f038101168158015073e3f1a005c04d00b608a421b80090056002c0308065061e09bc38d824d08ca408c02e804480cb016c02682291d2a478a005c229106a01ac119824d01160c3c00590fe80c308a413a82731c2a1b9a004c005031e00ac4088008807b00f44b88a17145a3264514403d94b6287c47b89750c9e295a004c005031e002401e85db011501166e48dc7008a3732004c009005601760218059977203144db40438516291c0628974801300140c78d7d00b6013402e8dc50012010c6e68dc71d8216cc3ac827500b2411202ec229041a176c187921e801b00343a1404d860e013202dc4b905160a1c54a40598dda012a02bc28b17a5013e189914a80130f340044047885a0022022c3c30011010e1e08008806b0be4825403189b20182017c551000900a6269833e804f00140c780050052009c21b80e6804f0014013802904f20c6c18786750b4e1bb415e820d005e10dc008402f801208341eb805906ad009e0028279063a1bb401384fd0cca0ea40a58c5d094612cc22182d28053001401d80050dda052a013c0050cca1bb4013869f0076169c2be8279061e0c6489385af0d360b0c0a6848f02a23b5c10c40278cea169c376866500521a7c7bc802680531bb4332827906320c3c2d3869f007615f42d7863101d9009e29f82bc800f05ac49b40018002013c76b83d10ace163c01880070bea0e84804858f00f200bc013815303d6027423080290009009e0a68181004e00ce26a8004804f11b42428026805f110c7c640279dc63c12003c04f004e3d340038f468053163c03c8686804f163c0188ed707a2396a012c915062a23a2008c01107da002200fc4d70009006e1d28008802b0fac00d800980122e8a009c0a7252100263e08289153a0014004802b13820014009836f0fe60d640128743003e00543b28e7321ea2dcc2438bf717f2184459d401f80520d148c4801f0e6a3a845fc401f805243d400f8b72804b00141b787f30cea2fdc01380250eca1d9c0198e730a2646d401740258052145c0124033800a19d45fb87650ece39cc73b91b5005e326c5f0402f86de1fcc5f34027800a19d45fb80150ece1ca473b80270ade39f42444027804e005600a806c804f00143b287671ce6144c8da8be68027004c5fd402580de2dca00ac00500aa155c5fb848716e5004e74b801317f20014004809b002a01b41a281ad0f82033c0d94015800a063c49f8015005600945b989c1050a00bc57b4025a55e004c002804100aa00943b340158026005401589c2802b004c002818f127e0a1457c802716e6061c00a402780260014178868100aa1af43a1876503a62fb2009c0050056004c4e08027050a2dcc57b8289153a00be0c3809a80570634002402797ee00143278008804b2fc45f5851317f1008e0538002802706344e08003002e1544036833106b2004c49f4017831e00ba009cb3117c900260c7893e800b00cc004807b000a0d54036801705e200942ce8002801300240198026801300ac0048369002604d4407874f0046011c01a90a300ae0012009c147064e362a004c00900560204278800506b6004c39387f10da20a2c02285dd030a010a009c005006601b4017802505e6004a015c02b050a001202bc28b0085011e1908268806b09b478482ea804f005c0c8401ba072006c0138d9a805f00cc00b40278786368a00dc3cf076d003e08a8bd68007015c0368bad005e3044001800f008e2df2007c07f005e30440018bad012201fc02b806d031e251400782f714860d542a88c1709a60cd487a84ef02461cd47ba87291cee03e48618c67154602840d682d5024e422a001c07f00ae01b40c78bad182a009c60c803500362df40018c0903aa144460b89cb06e2067200dc07f00ae01b40c78945031a0dac4e5819d06b213bc00d8c16806b009c60c807f00ae))) (q (q (ReplayFast.packedGroup 6 0x861ac80250ef20cd41428b31209a2c3200fceb10c9202242d4801106b24a140e8906d038a007c03682dd0062210c5c34011804e0234008803b0e8613bc017894d12c21afc06291b5099e11dc39c82850b2601b448a803f00110016006805306b2000c0028031066a46dc14280a7166200543938b07080e0082018c94d12c6258401a816b236a133c47b87351ce6061c73b87650d7e222c83280550b8e1824035806c800b0034000800302b201cc013808d011e00146a98743097e13bc017894d12a246d41f884410b3500be1ac8335236e2cc43938411170d001e006801713ae23a40ab800713d601cc0138743002227a435284d3005e00144ed80030a8a201a017c00713d6005c474808d13520d5400184370b3a00ec178806920e201b2008c00d00a600f421b4007801a005c01888e913ae1a9c2788049000e27a40178053069a025c01c809300da000c4ed84370b9e029c00880430e85001e4eb84f106b608d43588285008a264c2ee804100da050c0038051058a26a417b91d712ea19247588436809313c411a805f00f227a41428993008a1774003806d00830104023c075135101061ad87fd23ae134c353815700aa0bc436f86550eca1674249854b00b5001e4f4814313520b146a88743000e0104001404586b61b443fa87fd20b201b2011c01b002e008c001401b802e2f4c49b800309a2029c4db80011772016400d8bd706ca2cc44218057005e01b200dc3f109e6009c046874316ce05e400d87390076164a021c59f00cd00f61a6803c802b316c5eb8c3513d60d648a58289002a2b0a011c95f0046279a020d1b70e621fbc394876700d227a40248e7d1352182402a8064807f02847594019803e006401985cf0b3e058201ec07d0122007c3318eb1009900d600b804e80630cd4018401f803e129a019c01f08a5006603c8c3c801f00cc234400d801a00f419a8019001e02043a1807b00fe12bc4eb89e713d60e4c01a806d135205240378848807b01ec00789b6801b01ec0078081001a23a200cc00f0102003403d801911d100c619885b5005e238200cc00f01021d0c03d807f13d626dc01889e90512260400c89a900823544162806c803301ec00789b700fe27ac1ad803113d20a244c082851326138425884af0ec601b43fe80188063020403d800f136e01fc4f58743005e01b402089a900620bcc0014031801e01ec4db807f13d60d6c27087270fe2006636885dd00e900460ab8441003205b2007c03100fe00440418081001a1d0c03d8779221e1cd439d87290ff6025482f800f006f46dc0014031802200c403f8490806301fc5eb40118102003403f8011186a2f5c4b1802986b20cd45988002802b39cc3b28735103a0112008c0810e860d94006807b094212ac0088bb9126e01648a591f7209a1cd45e98649002a2f04014808525322f5200ac3651772452c39a872901021d0c03d805923ee2f4c0068937002a348c0388bd4802300c40408743235a0d9412c800d00f612842558047002225345c38c21186600a401f8735155a443c0c380428023011c0408743235a0d943538159001a03148a5828920be47dc82687350bbe178c32987291cee00dc19b81b70516004435f8907030e23da008d1b7002100de040800d09c212842558c5712c22e745608c43197200f40c3803700d9011e0408743235a0d943538159001a1384220804700ba03148a5828920be413439a873d0bc6194c394849f010e315c4b08b9d158249a403140879cee0cdc26587c520ca06dc30a870480bb0964040800d00fe25346188b87186601749578063828601b2023d1f7017203146194031810200343a18031008e42548fb80c500c62532023c0810e8611041b286a7008e0a240388023000501c6017807100da021c30482e4808f0564040800d09c225348a5873d093e000a018c081001a1d0c018894d12a2031414491f7120e024c4af403181021d0c8d684b1095e12ac045806d00622e3c1248046811702043a191ad06ca000c42182f310422e1a03ac06902920614424405b8fe20d6c27886d1032e206a02bc33506862f52027c28b126d011e026876300b500765988906802b0d0c06284cb0d4a05641b2826720be2cc439a85e30bbe1ca473b81b70d6a182c008400180ee107c00080750056022c00b800313ae253461a91b70e4e39cc00e40018006108c03a8017129a00045c3802b002a275a00ec0e12259005603a8423003a0a2c1428057013201245834001883e005c211894d236e1ca43b38c33066e011c14583db0132013c04485a91d72000400a40998006108c523401b89e6006c3fc8178812f007c761409586f62452027c003084630c2009c0130efe1e1c7398731009d01d60018423177100761ac833516620074619402386b20cd45988c30804324745c340078056171c00b8021000e008c47440078042025c19b82890516171c00b8075012a23dc4838007030e1afc8cc888b099e000a011c023234101d604b80270042005c4b184d30b8e008c00180751869025e01589b7002e171c013802117ae24dc04ad1a12256037443b40218102014c5ea808100a6005c4b0802b13d2009c62d80211ce6099c6194021866a1c9c505800280030004110400580420012049c791000900ee01d800480a7014c002403980720012048c3e10009023e3d48004811b) (ReplayFast.packedGroup 4 0x52007c007136e004c0088017000e00642ee88e900361d943f8800e803700140038517008d0066003801300221b343fa8729002e005601b88e880270d6c008c00713d50036002800705fa0be40068849135200b4036400fa3ae275a006c007005601a2003c00d000e00a400a4007802a003400180a70026006400785c70bba001c598832f012e015a003c35306ca001c5eb400f801a01dc00a8163018a05dc0088811001d006600a800d018a13cc10a841b060a1ebc3c64015800a005c00680c502ee24dc1448907051623dc00a8963004a32640c386be802b001400b800d126e0a2448391b51ce61d942ab806d0d56005435f806f02d500560028017001a24dc1448907236a39cc3b2855700da0d143e4828512c2024448a401180be3722006c00d002e2532006c00d00c1003e02f8db8801b2ee4006835900063594007400d801a216c5dc83590006003e002859d07660be417e83e7170e1d8c036400d8d0a001601580048017002c505400989a2029c0ab86a523f61c9c39687310e9a1e0c3f7843f080a39f41c28609001d001e00686e4800b006c01180050292000c00b800705122ab2003c04b06b20a2400e4005802e001c002805f000610dc00f8009003e004400c8031002a46dc393891d0099007e00885a91d6219240109133003d)) (q (ReplayFast.packedGroup 2 0x1f419a89d70006002c2e38033029100060038005001e00044ed87f70fda1c3c01b4001800e0014007800d000600048db87430e521ae43b3810e8003001c00089d700060fc42758008801f001c4f4400d800e26dc002800f002219343a18013002e00341314017800e005600b88e88027001c00b87670e52) (ReplayFast.packedGroup 0 0xac00389b7000e0054003800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26327 : (runProg 6 (evenMask 217) (s26327,get4 s26327 0) p26327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h76 h80 h92 h96 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4122,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),Z5328,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1940,(R (R (R (R Z5792 u56 56) u102 102) u103 103) u120 120),Z1940,Z1940⟩,⟨(R u113 Z2933 113),(R Z7582 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4519 u96 96) u102 102),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1206 24),Z5447,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2229,(R Z6026 u64 64),Z2229,Z2229⟩,Z3050⟩,⟨⟨(R Z483 u12 12),(R Z5091 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1434 u12 12),(R Z5558 u102 102),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2424 109),Z6428,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3320⟩,⟨⟨(R u80 Z755 80),(R (R Z5218 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5678 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z6793,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4222 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5360,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2032,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2032,Z2032⟩,⟨Z2976,(R (R Z7722 u64 64) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z247,(R Z4596 u102 102),Z247,Z247⟩,⟨Z1310,(R Z5474 u102 102),Z1310,Z1310⟩,⟨(R u109 Z2313 109),Z6118,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z530,(R Z5127 u96 96),Z530,Z530⟩,⟨(R u93 Z1493 93),Z5586,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2496 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5243 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1763 u102 102),(R (R Z5708 u96 96) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2663,(R Z6862 u64 64),Z2663,Z2663⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4298 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),(R Z5383 u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z2084 45),(R (R Z5847 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2995,(R (R Z7776 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4695 u56 56) u120 120),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1352,(R (R Z5504 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u45 Z2330 45),(R Z6166 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3205⟩,⟨⟨Z551,Z5156,Z551,Z551⟩,⟨(R u29 Z1509 29),(R (R Z5617 u102 102) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),Z6584,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3489⟩,⟨⟨Z933,(R (R Z5273 u56 56) u120 120),Z933,Z933⟩,⟨Z1822,(R (R (R Z5734 u56 56) u96 96) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2719 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4408 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1155 24),(R Z5420 u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2171,Z5934,Z2171,Z2171⟩,⟨Z3029,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5060,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1402,Z5531,Z1402,Z1402⟩,⟨Z2382,(R Z6358 u92 92),Z2382,Z2382⟩,Z3259⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5188 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5655 u96 96) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3591⟩,⟨⟨Z984,Z5302,Z984,Z984⟩,⟨Z1860,(R Z5761 u103 103),Z1860,Z1860⟩,⟨Z2802,(R Z7376 u64 64),Z2802,Z2802⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4158 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),(R (R Z5336 u56 56) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1980,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1980,Z1980⟩,⟨Z2946,(R (R Z7598 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z187 76),(R Z4530 u96 96),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5453,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2236 u108 108),(R Z6060 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3056⟩,⟨⟨(R u76 Z496 76),Z5100,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1475 29),(R Z5563 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6440,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3331⟩,⟨⟨Z776,Z5225,Z776,Z776⟩,⟨Z1727,(R Z5684 u103 103),Z1727,Z1727⟩,⟨(R u113 Z2614 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4238 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R Z5370 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u8 Z2039 8),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2983,(R (R Z7741 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u8 Z263 8),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1322,(R Z5481 u103 103),Z1322,Z1322⟩,⟨(R u109 Z2317 109),Z6130,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z536 u12 12),(R (R Z5134 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z6540,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩,⟨⟨Z906,(R (R Z5254 u56 56) u120 120),Z906,Z906⟩,⟨Z1789,(R (R (R Z5717 u96 96) u102 102) u103 103),Z1789,Z1789⟩,⟨Z2674,(R Z6883 u64 64),Z2674,Z2674⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,(R Z5396 u103 103),Z1138,Z1138⟩,⟨(R u109 Z2121 109),Z5854,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R (R Z7797 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z320,Z4704,Z320,Z320⟩,⟨(R Z1356 u92 92),Z5508,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2334 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3209⟩,⟨⟨Z558,(R Z5163 u102 102),Z558,Z558⟩,⟨(R u93 Z1533 93),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z6596,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩,⟨⟨Z959,(R Z5280 u102 102),Z959,Z959⟩,⟨Z1830,(R (R (R Z5739 u56 56) u96 96) u120 120),Z1830,Z1830⟩,⟨Z2754,(R (R Z7145 u44 44) u108 108),Z2754,Z2754⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4454 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1186,Z5428,Z1186,Z1186⟩,⟨(R Z2183 u108 108),Z5976,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3033⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5069 u56 56) u120 120),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1409 u92 92),(R Z5536 u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2386 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3291⟩,⟨⟨(R Z694 u16 16),Z5192,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5660 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,Z6660,Z2575,Z2575⟩,Z3616⟩,⟨⟨Z989,(R (R Z5308 u56 56) u120 120),Z989,Z989⟩,⟨(R Z1868 u108 108),(R Z5767 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2828,Z7495,Z2828,Z2828⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4175 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z5340,Z1018,Z1018⟩,⟨Z1989,(R (R (R Z5803 u56 56) u102 102) u120 120),Z1989,Z1989⟩,⟨Z2959,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4540 u56 56) u96 96) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1281 93),(R Z5457 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2240 u108 108),(R (R Z6076 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u76 Z500 76),(R Z5106 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),Z5570,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2469,(R Z6500 u92 92),Z2469,Z2469⟩,Z3339⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z5230,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1735,Z5691,Z1735,Z1735⟩,⟨Z2628,(R (R Z6838 u64 64) u92 92),Z2628,Z2628⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4260,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z5374 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u8 Z2048 8),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2987,(R (R Z7750 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R Z294 u72 72),(R Z4632 u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,(R Z5487 u103 103),Z1329,Z1329⟩,⟨(R u109 Z2321 109),(R (R Z6142 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3158⟩,⟨⟨(R u76 Z542 76),(R (R Z5139 u96 96) u102 102),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1501 29),(R Z5603 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z6552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩,⟨⟨Z922,(R Z5261 u96 96),Z922,Z922⟩,⟨Z1811,(R (R Z5723 u96 96) u102 102),Z1811,Z1811⟩,⟨Z2678,(R Z6906 u92 92),Z2678,Z2678⟩,Z3767⟩⟩,⟨⟨⟨Z88,(R (R Z4356 u56 56) u120 120),Z88,Z88⟩,⟨(R Z1144 u88 88),(R (R Z5404 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,(R (R Z5864 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3009,(R (R Z7801 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4714 u56 56) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1360,Z5520,Z1360,Z1360⟩,⟨(R u45 Z2338 45),Z6256,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5174 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1552 u96 96),(R (R Z5639 u56 56) u120 120),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2531 49),Z6614,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3564⟩,⟨⟨Z969,(R Z5284 u102 102),Z969,Z969⟩,⟨Z1845,(R Z5746 u96 96),Z1845,Z1845⟩,⟨Z2778,(R Z7172 u64 64),Z2778,Z2778⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4486,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R Z5434 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2187,Z5992,Z2187,Z2187⟩,Z3038⟩,⟨⟨(R u65 Z446 65),(R Z5077 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z5540 u96 96),Z1414,Z1414⟩,⟨(R u45 Z2396 45),Z6392,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u80 Z712 80),(R Z5197 u96 96),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1595 93),Z5666,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),Z6696,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3633⟩,⟨⟨Z993,Z5314,Z993,Z993⟩,⟨(R u45 Z1873 45),(R (R Z5775 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7524 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4206,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5353,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1999,(R (R (R Z5813 u56 56) u102 102) u120 120),Z1999,Z1999⟩,⟨Z2965,(R (R (R Z7698 u44 44) u92 92) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4576 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R Z5462 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2299 45),(R Z6098 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3089⟩,⟨⟨Z504,Z5113,Z504,Z504⟩,⟨(R u93 Z1489 93),(R (R Z5581 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2477 80),(R Z6512 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5234,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1759 u102 102),Z5699,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2652,Z6848,Z2652,Z2652⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4272 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,Z5379,Z1102,Z1102⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R Z5836 u103 103),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2991,(R Z7758 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4658 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1342,Z5493,Z1342,Z1342⟩,⟨(R u109 Z2325 109),Z6154,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3183⟩,⟨⟨(R u76 Z546 76),(R Z5145 u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1505 29),Z5610,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R Z6568 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3464⟩,⟨⟨Z926,(R Z5265 u96 96),Z926,Z926⟩,⟨(R Z1817 u103 103),(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2688 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4379 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z5413 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z2157 u44 44),(R (R Z5870 u56 56) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,(R Z7816 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4719 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1376,Z5526,Z1376,Z1376⟩,⟨(R u109 Z2361 109),Z6280,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3244⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5183 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3581⟩,⟨⟨Z979,(R Z5290 u103 103),Z979,Z979⟩,⟨Z1851,(R Z5751 u96 96),Z1851,Z1851⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z7271 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4504,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),Z5441,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,Z3046⟩,⟨⟨Z459,Z5085,Z459,Z459⟩,⟨Z1420,Z5549,Z1420,Z1420⟩,⟨(R u109 Z2411 109),Z6416,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R Z745 u16 16),Z5207,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5672 u102 102) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6730 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩,⟨⟨Z997,Z5320,Z997,Z997⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5784 u56 56) u120 120),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2895 49),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1002 24),(R Z5329 u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1943,(R (R Z5793 u102 102) u103 103),Z1943,Z1943⟩,⟨(R u113 Z2934 113),(R Z7586 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4522 u96 96) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5450 u56 56) u120 120),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2232,(R Z6028 u64 64),Z2232,Z2232⟩,Z3051⟩,⟨⟨(R u76 Z486 76),(R Z5093 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1437 u12 12),(R Z5560 u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2435,Z6432,Z2435,Z2435⟩,Z3323⟩,⟨⟨(R u80 Z757 80),Z5222,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5679 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4224 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5363 u96 96),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u8 Z2034 8),(R Z5820 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2978,(R (R Z7732 u64 64) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u8 Z249 8),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1311,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1311,Z1311⟩,⟨(R u109 Z2314 109),Z6120,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3105⟩,⟨⟨Z531,(R Z5129 u102 102),Z531,Z531⟩,⟨(R u93 Z1494 93),Z5588,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),Z6534,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3428⟩,⟨⟨Z894,Z5244,Z894,Z894⟩,⟨Z1765,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1765,Z1765⟩,⟨Z2664,(R (R Z6863 u44 44) u108 108),Z2664,Z2664⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4300 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R (R Z5386 u56 56) u102 102) u120 120),Z1114,Z1114⟩,⟨(R u109 Z2110 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2996,(R (R Z7779 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4696 u56 56) u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1353,(R (R Z5505 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2331 45),Z6180,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3206⟩,⟨⟨Z554,(R Z5158 u102 102),Z554,Z554⟩,⟨(R u29 Z1510 29),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),Z6586,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3495⟩,⟨⟨Z934,Z5275,Z934,Z934⟩,⟨Z1824,(R Z5735 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2720 113),(R (R (R Z7121 u44 44) u92 92) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4413,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1158 24),(R Z5422 u102 102),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2179,Z5960,Z2179,Z2179⟩,⟨Z3030,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5062 u96 96),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1406,(R (R Z5533 u96 96) u102 102),Z1406,Z1406⟩,⟨(R u45 Z2383 45),(R Z6360 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3260⟩,⟨⟨Z671,(R (R Z5189 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1568 29),(R Z5656 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3613⟩,⟨⟨Z985,(R (R Z5303 u56 56) u120 120),Z985,Z985⟩,⟨Z1863,(R Z5762 u103 103),Z1863,Z1863⟩,⟨Z2804,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2804,Z2804⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4159 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1007 24),Z5337,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1983,(R Z5799 u102 102),Z1983,Z1983⟩,⟨Z2952,(R (R Z7605 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R Z190 u72 72),(R Z4536 u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5454 u96 96),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2237 u108 108),Z6064,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3061⟩,⟨⟨(R u76 Z497 76),Z5101,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1476 29),(R Z5564 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6444,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3333⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z5226 u102 102),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1729,(R Z5685 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2615 113),Z6812,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4239 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R Z5371 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2041,(R Z5827 u103 103),Z2041,Z2041⟩,⟨Z2984,Z7742,Z2984,Z2984⟩⟩,⟨⟨Z267,(R Z4612 u102 102),Z267,Z267⟩,⟨Z1323,(R Z5483 u103 103),Z1323,Z1323⟩,⟨(R u109 Z2318 109),Z6132,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z537 u12 12),Z5136,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1498 93),(R Z5598 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3454⟩,⟨⟨Z907,Z5255,Z907,Z907⟩,⟨Z1799,(R (R Z5718 u96 96) u102 102),Z1799,Z1799⟩,⟨(R Z2675 u120 120),(R Z6890 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4326 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5399 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3000,(R (R Z7798 u44 44) u108 108),Z3000,Z3000⟩⟩,⟨⟨Z340,(R (R Z4709 u56 56) u120 120),Z340,Z340⟩,⟨(R Z1357 u92 92),(R Z5510 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2335 45),Z6224,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3228⟩,⟨⟨Z564,(R Z5164 u102 102),Z564,Z564⟩,⟨(R u93 Z1534 93),(R Z5631 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2527 49),(R Z6600 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩,⟨⟨Z960,(R (R (R Z5281 u56 56) u102 102) u120 120),Z960,Z960⟩,⟨Z1831,(R Z5740 u96 96),Z1831,Z1831⟩,⟨(R Z2756 u56 56),(R Z7151 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4470 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,Z5429,Z1190,Z1190⟩,⟨(R Z2184 u108 108),Z5980,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3034⟩,⟨⟨Z406,Z5071,Z406,Z406⟩,⟨(R Z1410 u92 92),(R Z5537 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2393 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3293⟩,⟨⟨(R Z695 u16 16),Z5193,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5661 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),Z6676,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3618⟩,⟨⟨(R u24 Z990 24),(R (R Z5309 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1869 u108 108),(R (R Z5770 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2831,(R Z7500 u64 64),Z2831,Z2831⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4176 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,Z5342,Z1019,Z1019⟩,⟨Z1993,(R (R (R Z5807 u56 56) u102 102) u120 120),Z1993,Z1993⟩,⟨Z2962,(R Z7622 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u1 Z213 1),(R Z4550 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u93 Z1286 93),(R Z5458 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,Z3079⟩,⟨⟨(R u76 Z501 76),Z5108,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),Z5571,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2470 80),(R Z6504 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5231 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z5692,Z1736,Z1736⟩,⟨(R Z2649 u56 56),Z6840,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4262,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z5375,Z1091,Z1091⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z5833 u56 56) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2988,(R (R Z7751 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4635 u56 56) u103 103) u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1330,(R (R Z5490 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2322 109),(R (R Z6144 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z543 76),(R (R Z5140 u96 96) u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1502 29),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),Z6556,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩,⟨⟨Z923,(R Z5262 u96 96),Z923,Z923⟩,⟨(R Z1813 u103 103),(R (R Z5724 u96 96) u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2679 u120 120),(R Z6948 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4376,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),Z5405,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2145,(R (R Z5865 u56 56) u120 120),Z2145,Z2145⟩,⟨Z3011,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4715 u56 56) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1368,(R Z5521 u96 96),Z1368,Z1368⟩,⟨(R u45 Z2339 45),Z6260,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3237⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5176,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1553,(R (R Z5643 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R Z6627 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3566⟩,⟨⟨Z970,(R Z5285 u103 103),Z970,Z970⟩,⟨Z1847,(R (R (R Z5747 u56 56) u96 96) u120 120),Z1847,Z1847⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z7204 u92 92),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3853⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4492,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),(R Z5435 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2188 u108 108),Z5996,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3042⟩,⟨⟨(R u65 Z447 65),(R Z5080 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1415,(R Z5541 u96 96),Z1415,Z1415⟩,⟨(R u45 Z2397 45),(R Z6408 u92 92),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z714,(R Z5199 u102 102),Z714,Z714⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5668 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),(R Z6712 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3639⟩,⟨⟨(R u24 Z994 24),Z5315,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u45 Z1879 45),Z5776,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7532 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4210 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5355 u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2001,(R Z5814 u102 102),Z2001,Z2001⟩,⟨Z2970,(R (R (R Z7705 u44 44) u92 92) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z232 65),Z4588,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R Z5463 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2302 45),Z6102,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z510,Z5114,Z510,Z510⟩,⟨(R u93 Z1490 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2481 80),(R Z6520 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5235,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u102 102),(R (R Z5702 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2653 u56 56),(R (R Z6849 u44 44) u108 108),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3738⟩⟩,⟨⟨⟨Z61,Z4276,Z61,Z61⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5837 u103 103),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2992,(R (R Z7769 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4660 u56 56) u120 120),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1343,(R (R Z5495 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2326 109),Z6156,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3195⟩,⟨⟨(R u76 Z547 76),(R Z5146 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1506 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩,⟨⟨Z927,(R Z5266 u96 96),Z927,Z927⟩,⟨Z1818,(R (R Z5729 u96 96) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2693 49),(R Z7015 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4384,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1151 24),(R (R Z5414 u56 56) u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2158 u44 44),(R (R Z5871 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3023,(R Z7817 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4720 u56 56) u120 120),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1380,(R (R Z5528 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u109 Z2362 109),Z6284,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3245⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5184,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z5652,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3582⟩,⟨⟨Z980,(R (R Z5294 u56 56) u120 120),Z980,Z980⟩,⟨Z1854,(R Z5752 u96 96),Z1854,Z1854⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨Z139,Z4510,Z139,Z139⟩,⟨Z1200,Z5442,Z1200,Z1200⟩,⟨Z2205,Z6012,Z2205,Z2205⟩,Z3047⟩,⟨⟨Z465,Z5086,Z465,Z465⟩,⟨Z1424,(R Z5552 u102 102),Z1424,Z1424⟩,⟨(R u109 Z2412 109),Z6418,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R Z746 u16 16),Z5208,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5673 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z6740,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩,⟨⟨Z998,(R (R Z5323 u56 56) u120 120),Z998,Z998⟩,⟨Z1934,(R (R Z5785 u56 56) u120 120),Z1934,Z1934⟩,⟨(R u113 Z2921 113),(R Z7556 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4146 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,(R Z5331 u102 102),Z1003,Z1003⟩,⟨Z1946,(R (R Z5794 u102 102) u103 103),Z1946,Z1946⟩,⟨(R u113 Z2939 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4523 u96 96) u103 103),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5451,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2233,Z6048,Z2233,Z2233⟩,Z3052⟩,⟨⟨(R u76 Z488 76),Z5095,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1468 29),(R Z5561 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6434,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3325⟩,⟨⟨(R u80 Z758 80),Z5223,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1712,(R Z5680 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2612 113),(R Z6805 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4226,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R Z5368 u96 96),Z1042,Z1042⟩,⟨Z2035,(R Z5821 u103 103),Z2035,Z2035⟩,⟨Z2979,Z7733,Z2979,Z2979⟩⟩,⟨⟨(R u8 Z261 8),(R (R (R Z4606 u56 56) u102 102) u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1317,(R Z5479 u102 102),Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R Z6126 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z533 u12 12),Z5131,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5589 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z6536,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3430⟩,⟨⟨Z903,(R Z5247 u96 96),Z903,Z903⟩,⟨Z1770,(R Z5714 u96 96),Z1770,Z1770⟩,⟨Z2668,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2668,Z2668⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4304,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R Z5388 u102 102),Z1127,Z1127⟩,⟨(R u109 Z2115 109),Z5852,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2997,(R (R Z7780 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u8 Z309 8),Z4700,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1354 u92 92),Z5506,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2332 45),(R Z6192 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3207⟩,⟨⟨Z555,(R (R (R Z5161 u56 56) u102 102) u120 120),Z555,Z555⟩,⟨(R u93 Z1531 93),(R Z5622 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z6588,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨Z936,(R (R Z5277 u102 102) u103 103),Z936,Z936⟩,⟨Z1825,(R Z5736 u96 96),Z1825,Z1825⟩,⟨Z2731,(R (R Z7130 u44 44) u108 108),Z2731,Z2731⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R Z5423 u103 103),Z1161,Z1161⟩,⟨Z2180,Z5968,Z2180,Z2180⟩,⟨Z3031,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z5065 u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1407 u92 92),(R (R Z5534 u96 96) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2384 45),Z6362,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3261⟩,⟨⟨(R Z692 u16 16),Z5190,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5658 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3614⟩,⟨⟨Z986,Z5306,Z986,Z986⟩,⟨(R Z1865 u108 108),(R (R (R Z5764 u56 56) u103 103) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2807,(R Z7490 u92 92),Z2807,Z2807⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4172,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1008 24),Z5338,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1984,(R Z5800 u102 102),Z1984,Z1984⟩,⟨Z2953,(R Z7611 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4538 u56 56) u96 96) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R (R Z5455 u96 96) u102 102),Z1254,Z1254⟩,⟨(R Z2238 u108 108),Z6068,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3067⟩,⟨⟨(R u76 Z498 76),Z5103,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1483 29),(R Z5565 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6448 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3335⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5227 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1730,(R Z5686 u103 103),Z1730,Z1730⟩,⟨(R u113 Z2616 113),(R Z6817 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4250,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R Z5372 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u8 Z2043 8),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2985,(R Z7747 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z281,(R Z4620 u102 102),Z281,Z281⟩,⟨Z1326,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1326,Z1326⟩,⟨(R u109 Z2319 109),Z6134,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z539 76),Z5137,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1499 93),(R (R Z5599 u96 96) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3455⟩,⟨⟨Z920,(R (R Z5259 u96 96) u102 102),Z920,Z920⟩,⟨Z1800,(R (R (R (R Z5721 u56 56) u96 96) u102 102) u120 120),Z1800,Z1800⟩,⟨(R Z2676 u120 120),Z6893,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4338 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),Z5401,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3005,(R (R Z7799 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z343,(R (R Z4710 u56 56) u120 120),Z343,Z343⟩,⟨Z1358,(R (R Z5517 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u45 Z2336 45),Z6244,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1535 93),Z5633,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3519⟩,⟨⟨Z967,(R Z5282 u102 102),Z967,Z967⟩,⟨Z1834,(R (R (R Z5743 u56 56) u96 96) u120 120),Z1834,Z1834⟩,⟨(R Z2757 u56 56),(R (R Z7152 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4476,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R Z5432 u96 96),Z1193,Z1193⟩,⟨(R Z2185 u108 108),(R Z5986 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3035⟩,⟨⟨(R u1 Z408 1),Z5074,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1411 u92 92),(R (R (R Z5538 u56 56) u96 96) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2394 45),Z6384,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3296⟩,⟨⟨Z696,Z5194,Z696,Z696⟩,⟨(R u93 Z1593 93),(R Z5662 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z6680,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3619⟩,⟨⟨Z991,Z5310,Z991,Z991⟩,⟨(R Z1870 u108 108),Z5772,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z7515 u44 44) u92 92) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4190,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z5348 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1994,(R (R (R Z5811 u56 56) u102 102) u120 120),Z1994,Z1994⟩,⟨Z2963,(R Z7689 u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z221 65),(R Z4551 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),Z6084,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3080⟩,⟨⟨Z502,(R (R Z5111 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1487 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2471 80),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5232,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,(R (R Z5694 u56 56) u120 120),Z1753,Z1753⟩,⟨(R Z2650 u56 56),(R (R Z6841 u44 44) u108 108),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4266,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5376,Z1095,Z1095⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z5834 u56 56) u103 103) u120 120),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2989,(R (R Z7752 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z4636 u56 56) u103 103) u120 120),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1332,Z5491,Z1332,Z1332⟩,⟨(R u109 Z2323 109),Z6146,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z544 76),(R Z5141 u96 96),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1503 29),(R Z5606 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),Z6564,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3462⟩,⟨⟨Z924,(R Z5263 u96 96),Z924,Z924⟩,⟨(R Z1814 u103 103),(R (R Z5725 u96 96) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2680 u120 120),(R Z6984 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4377 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,(R (R Z5408 u56 56) u120 120),Z1146,Z1146⟩,⟨Z2146,Z5866,Z2146,Z2146⟩,⟨Z3012,(R Z7807 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4716 u56 56) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1369,(R Z5523 u102 102),Z1369,Z1369⟩,⟨(R u109 Z2356 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3242⟩,⟨⟨Z618,Z5177,Z618,Z618⟩,⟨(R u29 Z1554 29),Z5644,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R Z6628 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3570⟩,⟨⟨Z971,(R Z5287 u103 103),Z971,Z971⟩,⟨Z1848,(R (R (R Z5748 u56 56) u96 96) u120 120),Z1848,Z1848⟩,⟨(R Z2782 u120 120),(R (R Z7250 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),Z5436,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R (R Z6002 u44 44) u108 108),Z2189,Z2189⟩,Z3043⟩,⟨⟨(R u65 Z452 65),Z5081,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1417,(R Z5543 u103 103),Z1417,Z1417⟩,⟨(R u45 Z2398 45),Z6412,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3313 u96 96)⟩,⟨⟨Z722,(R (R Z5204 u56 56) u120 120),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5669,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z6713,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩,⟨⟨(R u24 Z995 24),(R Z5316 u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1894,(R (R Z5779 u56 56) u120 120),Z1894,Z1894⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7539 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4218 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),Z5357,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2002,(R Z5815 u102 102),Z2002,Z2002⟩,⟨Z2973,(R (R Z7711 u64 64) u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4591 u102 102) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R (R Z5469 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u45 Z2303 45),Z6108,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z512,Z5122,Z512,Z512⟩,⟨(R u93 Z1491 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u108 108),(R Z6524 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5236 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1761 u102 102),(R (R Z5703 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2654 u56 56),(R (R Z6856 u44 44) u108 108),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4280 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),Z5381,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R Z5843 u56 56) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z2993,Z7770,Z2993,Z2993⟩⟩,⟨⟨Z300,(R (R Z4680 u56 56) u120 120),Z300,Z300⟩,⟨Z1350,(R (R Z5499 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u109 Z2328 109),Z6160,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3196⟩,⟨⟨(R u76 Z548 76),(R Z5147 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1507 29),Z5614,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3467⟩,⟨⟨Z929,(R Z5267 u96 96),Z929,Z929⟩,⟨Z1819,(R (R Z5730 u96 96) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4391 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1152 24),Z5416,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2159 u44 44),Z5883,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3026,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5057,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1382,Z5529,Z1382,Z1382⟩,⟨(R u109 Z2365 109),Z6288,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3254⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5186,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5653 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3585⟩,⟨⟨Z981,Z5295,Z981,Z981⟩,⟨Z1856,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1856,Z1856⟩,⟨Z2787,(R Z7321 u92 92),Z2787,Z2787⟩,Z3861⟩⟩,⟨⟨⟨Z141,Z4512,Z141,Z141⟩,⟨(R u24 Z1203 24),(R Z5443 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2209,Z6016,Z2209,Z2209⟩,Z3048⟩,⟨⟨Z478,Z5087,Z478,Z478⟩,⟨Z1426,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1426,Z1426⟩,⟨(R u109 Z2420 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3318⟩,⟨⟨(R Z747 u16 16),(R Z5211 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3668⟩,⟨⟨Z999,Z5324,Z999,Z999⟩,⟨Z1936,Z5787,Z1936,Z1936⟩,⟨(R u113 Z2927 113),(R Z7566 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4147 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z5332 u103 103),Z1004,Z1004⟩,⟨Z1948,(R (R Z5795 u102 102) u103 103),Z1948,Z1948⟩,⟨Z2942,(R (R Z7590 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z182 76),(R Z4526 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5452,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2235,Z6052,Z2235,Z2235⟩,Z3054⟩,⟨⟨(R u76 Z489 76),(R (R Z5098 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1472 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6436,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3330⟩,⟨⟨(R u80 Z759 80),(R Z5224 u96 96),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1723,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2613 113),(R Z6807 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3679⟩⟩,⟨⟨⟨Z35,Z4230,Z35,Z35⟩,⟨Z1065,(R (R (R Z5369 u56 56) u96 96) u120 120),Z1065,Z1065⟩,⟨(R u8 Z2037 8),(R Z5822 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2982,(R (R Z7734 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u8 Z262 8),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1321,(R Z5480 u102 102),Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R Z6128 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z535 u12 12),Z5133,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1496 93),Z5593,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),Z6538,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩,⟨⟨Z905,(R Z5249 u102 102),Z905,Z905⟩,⟨Z1788,(R Z5716 u96 96),Z1788,Z1788⟩,⟨Z2669,(R Z6873 u64 64),Z2669,Z2669⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4314,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1131,Z1131⟩,⟨(R u109 Z2116 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2998,(R (R (R Z7781 u44 44) u64 64) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u8 Z310 8),Z4702,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1355 u92 92),Z5507,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2333 45),Z6200,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3208⟩,⟨⟨Z557,(R Z5162 u102 102),Z557,Z557⟩,⟨(R u93 Z1532 93),(R Z5624 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z6592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩,⟨⟨Z957,(R Z5278 u102 102),Z957,Z957⟩,⟨Z1828,(R Z5737 u96 96),Z1828,Z1828⟩,⟨Z2734,(R (R Z7138 u44 44) u108 108),Z2734,Z2734⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R (R Z5427 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2182,Z5974,Z2182,Z2182⟩,⟨Z3032,(R Z7852 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5066,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1408 u92 92),(R Z5535 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2385 45),Z6366,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3263⟩,⟨⟨(R Z693 u16 16),Z5191,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z5659 u56 56) u96 96) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3615⟩,⟨⟨Z988,(R (R Z5307 u56 56) u120 120),Z988,Z988⟩,⟨(R Z1866 u108 108),(R Z5766 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2810 u56 56),(R (R Z7494 u44 44) u108 108),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4174 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,Z5339,Z1009,Z1009⟩,⟨Z1987,(R Z5801 u102 102),Z1987,Z1987⟩,⟨Z2958,(R (R Z7612 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4539 u56 56) u96 96) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1255 29),(R (R Z5456 u96 96) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2239 u108 108),(R (R Z6074 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u76 Z499 76),(R Z5104 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6496 u92 92),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3337⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5228,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1731,(R (R Z5689 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R Z6833 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z5373 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u8 Z2045 8),(R Z5831 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2986,(R (R Z7748 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z290,(R Z4628 u103 103),Z290,Z290⟩,⟨Z1327,(R Z5485 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2320 109),Z6136,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z541 76),(R Z5138 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1500,(R (R Z5600 u96 96) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2511 113),Z6548,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3456⟩,⟨⟨Z921,(R (R Z5260 u96 96) u103 103),Z921,Z921⟩,⟨Z1801,(R (R Z5722 u96 96) u102 102),Z1801,Z1801⟩,⟨(R Z2677 u120 120),(R Z6900 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4354 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),Z5402,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2133,(R (R Z5863 u56 56) u120 120),Z2133,Z2133⟩,⟨Z3006,(R (R Z7800 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4712 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1359 u92 92),Z5519,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2337 45),(R Z6252 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5171 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1536 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2530 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3524⟩,⟨⟨Z968,(R Z5283 u102 102),Z968,Z968⟩,⟨Z1837,(R Z5744 u96 96),Z1837,Z1837⟩,⟨Z2769,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2769,Z2769⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4482 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,Z5433,Z1194,Z1194⟩,⟨(R Z2186 u108 108),(R Z5988 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3037⟩,⟨⟨(R u65 Z440 65),Z5076,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z5539 u96 96),Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3302⟩,⟨⟨(R u80 Z708 80),Z5196,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1594 93),(R Z5664 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),Z6692,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩,⟨⟨Z992,Z5313,Z992,Z992⟩,⟨Z1871,Z5773,Z1871,Z1871⟩,⟨(R Z2835 u120 120),(R (R Z7521 u64 64) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4197,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z5352 u96 96),Z1031,Z1031⟩,⟨Z1996,(R (R (R Z5812 u56 56) u102 102) u120 120),Z1996,Z1996⟩,⟨Z2964,(R (R (R Z7690 u44 44) u92 92) u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z226 65),Z4568,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R Z5461 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2298 45),Z6096,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3083⟩,⟨⟨Z503,Z5112,Z503,Z503⟩,⟨(R u93 Z1488 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2476 80),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5233,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1758,(R (R Z5698 u56 56) u120 120),Z1758,Z1758⟩,⟨(R Z2651 u56 56),(R Z6847 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4270 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1096 24),(R (R Z5378 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R Z5835 u103 103),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2990,(R (R (R Z7753 u44 44) u64 64) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4648 u103 103),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨(R u109 Z2324 109),Z6148,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z545 76),(R (R (R Z5144 u56 56) u96 96) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1504 29),(R Z5607 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩,⟨⟨Z925,(R (R (R Z5264 u56 56) u96 96) u120 120),Z925,Z925⟩,⟨Z1815,(R (R Z5727 u96 96) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4378 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z5412 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,(R (R Z5869 u56 56) u120 120),Z2156,Z2156⟩,⟨Z3016,(R Z7814 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4718 u56 56) u120 120),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1370,(R Z5524 u103 103),Z1370,Z1370⟩,⟨(R u109 Z2358 109),Z6272,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3243⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5179 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5647 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩,⟨⟨Z972,(R (R (R Z5288 u56 56) u103 103) u120 120),Z972,Z972⟩,⟨Z1850,(R (R (R Z5749 u56 56) u96 96) u120 120),Z1850,Z1850⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7265 u44 44) u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4498 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),(R (R Z5439 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2203,(R (R Z6004 u44 44) u108 108),Z2203,Z2203⟩,Z3044⟩,⟨⟨Z455,(R (R Z5084 u56 56) u120 120),Z455,Z455⟩,⟨Z1418,(R (R Z5547 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u109 Z2409 109),Z6414,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z724,Z5205,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5671,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6723,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3645⟩,⟨⟨(R u24 Z996 24),(R Z5319 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1917 109),(R (R Z5783 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2839 u103 103),(R (R Z7546 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4220 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1039 u92 92),(R (R Z5359 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2030,(R Z5816 u102 102),Z2030,Z2030⟩,⟨Z2975,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z2975,Z2975⟩⟩,⟨⟨Z244,(R (R Z4592 u102 102) u103 103),Z244,Z244⟩,⟨Z1307,(R (R Z5473 u102 102) u103 103),Z1307,Z1307⟩,⟨(R u45 Z2312 45),Z6114,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z525,(R (R Z5123 u56 56) u120 120),Z525,Z525⟩,⟨(R u93 Z1492 93),Z5584,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),(R Z6528 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5238 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,(R (R Z5704 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2662,Z6857,Z2662,Z2662⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4297 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),(R (R Z5382 u102 102) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2083,Z5844,Z2083,Z2083⟩,⟨Z2994,(R Z7775 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4694 u56 56) u120 120),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1351,(R (R Z5503 u56 56) u120 120),Z1351,Z1351⟩,⟨Z2329,Z6164,Z2329,Z2329⟩,Z3198⟩,⟨⟨Z550,(R (R Z5153 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1508 29),Z5615,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),Z6580,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3488⟩,⟨⟨Z932,(R Z5269 u103 103),Z932,Z932⟩,⟨Z1821,(R (R Z5731 u96 96) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R Z7036 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4406 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1154 24),Z5419,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2170,(R (R Z5926 u44 44) u108 108),Z2170,Z2170⟩,⟨Z3028,(R (R Z7825 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5059,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1383,Z5530,Z1383,Z1383⟩,⟨(R Z2381 u102 102),(R Z6292 u64 64),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3258⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5187 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5654 u96 96) u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩,⟨⟨Z983,(R (R Z5299 u56 56) u120 120),Z983,Z983⟩,⟨Z1857,(R Z5760 u102 102),Z1857,Z1857⟩,⟨Z2801,(R (R Z7370 u44 44) u108 108),Z2801,Z2801⟩,Z3866⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4518 u96 96) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5446 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2212 u44 44),Z6024,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3049⟩,⟨⟨Z479,Z5088,Z479,Z479⟩,⟨Z1431,(R Z5557 u102 102),Z1431,Z1431⟩,⟨(R u109 Z2421 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3319⟩,⟨⟨(R Z748 u16 16),Z5217,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5677 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6747 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3671⟩,⟨⟨(R u24 Z1000 24),Z5326,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1937,(R (R Z5789 u102 102) u103 103),Z1937,Z1937⟩,⟨(R u113 Z2928 113),(R Z7579 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z3958 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26327 ok26327)
