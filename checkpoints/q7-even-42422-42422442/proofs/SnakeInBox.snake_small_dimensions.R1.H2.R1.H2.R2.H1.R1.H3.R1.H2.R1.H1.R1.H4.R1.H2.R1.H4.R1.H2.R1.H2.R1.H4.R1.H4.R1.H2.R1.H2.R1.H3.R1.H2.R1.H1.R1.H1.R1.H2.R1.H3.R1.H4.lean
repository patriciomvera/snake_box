import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 1071964475265761348) (lf 57349)) (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7822284278442500816950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 6789032397843495747592) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740061023700435124228) (lf 3178857) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 25841409253391) (lf 112163071557696) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 138002668584987) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 6124985642184786214924) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9346855575561) (lf 1335374) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 9371765731446508404766) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 747682760227078164) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 7231799298206673846292) (lf 16443416757) (lf 16443416757))) (node (node (lf 118208171532435) (lf 7822131135164449013776) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 116553870327848) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 138001864065092) (lf 15101305037) (lf 15101305037)) (node (lf 17114783983) (lf 792724804888477732) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1335431) (lf 3359035) (lf 9076680890955053170744) (lf 1335431)) (node (lf 8486322024707295297670) (lf 17046683688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909065) (lf 918839882334961728) (lf 15503909065) (lf 15503909065)) (node (lf 16577798375) (lf 7674521149379438624776) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 117661435084876) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 138000521560072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291503) (lf 1044931879969292300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114908697043081) (lf 100066497314856) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 1134993975838097438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653250196) (lf 96767426347030) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880247) (lf 828759098391986196) (lf 16577880247) (lf 16577880247))) (node (node (lf 1515657) (lf 6641611572038928285712) (lf 1515657) (lf 1515657)) (node (lf 12953559213) (lf 810742498443296812) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1130517868027969592) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 7674674287159932289060) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 8707908152260916215888) (lf 10000343173)) (node (lf 11745468587) (lf 105564793733166) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 9372081002112122585152) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 9002758780282980319240) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 105564995960976) (lf 123159664394326) (lf 105564995960976) (lf 105564995960976)) (node (lf 62128917192783) (lf 1130538755527983112) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 6051207674188580175886) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 1135006073083625524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 94565516541992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634376) (lf 1130511269615927332) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2023609) (lf 8707908119275567382548) (lf 2023609) (lf 2023609))) (node (node (lf 12819095695) (lf 864770298527350800) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 864786791201767470) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 1130537660042870852) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 936845490657034278) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511141) (lf 117659824472116) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 1144026463994773580) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930605) (lf 8707745983091911983112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43432789794827) (lf 89619861667856) (lf 43432789794827) (lf 43432789794827)) (node (lf 64324987412517) (lf 1144001175226744862) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734856) (lf 1130537656284774412) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329300533) (lf 8560036925811680657422) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 30238650327059) (lf 105562780467216) (lf 30238650327059) (lf 30238650327059)) (node (lf 1581241) (lf 1144014369366392872) (lf 1581241) (lf 1581241)) (node (lf 2056415) (lf 882796796832153638) (lf 2056415) (lf 2056415)) (node (lf 68727329366077) (lf 9076545764274534137878) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368227) (lf 954842293356625936) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 9371954891426951331886) (lf 1581247) (lf 1581247)) (node (lf 1089999768121016482) (lf 1071986464089030764) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3408159) (lf 8781587019075087368230) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548869) (lf 3408175) (lf 1098992670099800144) (lf 548869)) (node (lf 30239724199943) (lf 11543085096) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 900819988549009462) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 6051171642093026263048) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152083120300038) (lf 3309929) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11142328850567594852390) (lf 123158187999296) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8707529812508821061644) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 15033172003) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002839869819446395028) (lf 9371810767442782191646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 1130504671472320532) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 792723704303091732) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 864770297587630096) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 116555749425192) (lf 1400987) (lf 1400987)) (node (lf 1135030266232471756) (lf 138004279984232) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9408965512754617893054) (lf 8560036937906308562980) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3375425) (lf 9002947957855609290808) (lf 1089541)) (node (lf 31338833174537) (lf 105564659515436) (lf 31338833174537) (lf 31338833174537)) (node (lf 15436792008) (lf 9298077853035035983936) (lf 15436792008) (lf 15436792008)) (node (lf 1958119) (lf 792723703497785352) (lf 1958119) (lf 1958119))) (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 139651667968076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879407095882) (lf 1130511267736879112) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 110621361574202983892762670) (lf 7674674273965792755724) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879456905) (lf 7516741672) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 9298122870339612098590) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667543) (lf 1044920335768289302) (lf 7986667543) (lf 7986667543)) (node (lf 16577781975) (lf 7231952420594004721684) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302683) (lf 7527055287578597376016) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 8264961094718503436332) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 1130533261190987832) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 8781532974780047196196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 9003074085033454960744) (lf 11074117765)) (node (lf 15772016811) (lf 116559910174766) (lf 15772016811) (lf 15772016811)) (node (lf 14027399365) (lf 1144024264971239496) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 936845488643768328) (lf 7449976939) (lf 7449976939))) (node (node (lf 774698310208405636) (lf 3473789) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 15033303136) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418185) (lf 1130494775330652172) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792527921232) (lf 7674521152677973508110) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1243039680132456466) (lf 1008906383028650038) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 31339772813353) (lf 1144009971319816232) (lf 31339772813353) (lf 31339772813353)) (node (lf 778333) (lf 1044925283906158628) (lf 778333) (lf 778333)) (node (lf 16443580601) (lf 6125057705276382412822) (lf 16443580601) (lf 16443580601))) (node (node (lf 1581215) (lf 9371810759746200797200) (lf 1581215) (lf 1581215)) (node (lf 12819292319) (lf 900815588220796974) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 1062963871671484496) (lf 942147) (lf 942147)) (node (lf 3457297) (lf 1107982276497424422) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 139650057355316) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772246155) (lf 117655261069390) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630988) (lf 8781587002582412951560) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81605370723237347941498886) (lf 10940039198) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325524299813) (lf 7822194193255813709854) (lf 64325524299813) (lf 64325524299813)) (node (lf 123159329702032) (lf 96767426281486) (lf 123159329702032) (lf 123159329702032)) (node (lf 13724904574675183108148) (lf 882802293517877262) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10256777044238822162438) (lf 116557896908816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516139) (lf 105560632983592) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 1044926383417786406) (lf 1728667) (lf 1728667)) (node (lf 16980549869) (lf 1044931880640380950) (lf 16980549869) (lf 16980549869))) (node (node (lf 29140078370853) (lf 9372080975723843518480) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953526449) (lf 8265006135112823734324) (lf 12953526449) (lf 12953526449)) (node (lf 7047258181) (lf 1108015258624950299) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 9003056034351061729318) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 1099005864239333480) (lf 155659)) (node (lf 88859811084653856798556166) (lf 13422362664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907571875973) (lf 1008906378532208694) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 7674485120582419595272) (lf 1892455) (lf 1892455))) (node (node (lf 9731907717) (lf 3195245) (lf 9731907717) (lf 9731907717)) (node (lf 97318524510375) (lf 13422411848) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960662733) (lf 1130484879457419272) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826572574823) (lf 792723703766220812) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731956877) (lf 1335408) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 8265060166213724373022) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 1130531059751780372) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975162455) (lf 8560027921910960783380) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10134659209) (lf 1143993478645350416) (lf 10134659209) (lf 10134659209)) (node (lf 1548349) (lf 139646433361960) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 138004682637422) (lf 8523620447) (lf 8523620447)) (node (lf 2089185) (lf 882802294994272292) (lf 2089185) (lf 2089185)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 9076861034940148318264) (lf 4630585349)) (node (lf 57728185999397) (lf 116559775957036) (lf 57728185999397) (lf 57728185999397)) (node (lf 15436791942) (lf 105560633098304) (lf 15436791942) (lf 15436791942)) (node (lf 1892519) (lf 8707601867903835865096) (lf 1892519) (lf 1892519))) (node (node (lf 42334217674763) (lf 3162487) (lf 42334217674763) (lf 42334217674763)) (node (lf 8781505959233624260750) (lf 917582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407095822) (lf 1130531058946473992) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1144045712696983726) (lf 8781587004781436207116) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7674638247921714299016) (lf 954857689941966892) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135801968418983) (lf 1144001175227334686) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 1130534358420930582) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 8781478922788425629716) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 34636696838159) (lf 9371729694952907980816) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592303) (lf 954857686519414828) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 936856485035114564) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 9002947946860493013028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 138550143057966) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 954875278705459276) (lf 14027399305) (lf 14027399305)) (node (lf 15906726091) (lf 1098975075229401096) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 3383707) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 17046683760) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1130504670935449612) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 6125057700878335901710) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408787) (lf 123156241842254) (lf 14295408787) (lf 14295408787)) (node (lf 1405158271937331240) (lf 1008905279020367912) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 104576584825608356753915930) (lf 1071946881670430756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 8560027923010472411158) (lf 1024123) (lf 1024123))) (node (node (lf 1843393) (lf 9371846788543219826704) (lf 1843393) (lf 1843393)) (node (lf 17114325151) (lf 7896125293534955274286) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1130538760359821392) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 8707691956389057855526) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 130304812884109) (lf 12214452278) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710789) (lf 139646433361998) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 8781695088973470040072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 11543273516) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 9297933719155262193694) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1044920335231418382) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 8560172033800502018062) (lf 16443662517) (lf 16443662517))) (node (node (lf 14429642899) (lf 138548129792016) (lf 14429642899) (lf 14429642899)) (node (lf 1564861) (lf 109958679560232) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1071947981182058534) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1107982275423682582) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414891845003001860) (lf 98966650126366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 7822338320538517733428) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1099009161364930670) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 936849889374634040) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 7674728341350577111096) (lf 1204357)) (node (lf 127005875364007) (lf 14362001448) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284611965060) (lf 9371909859828724056118) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986864231) (lf 7674512142180183867400) (lf 7986864231) (lf 7986864231))) (node (node (lf 900799099506311300) (lf 3211631) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403519221927) (lf 138551887888456) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 1130493675550572552) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 7231871351402665394188) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879456911) (lf 17046986878) (lf 11879456911) (lf 11879456911)) (node (lf 65424633258007) (lf 954849988058923038) (lf 65424633258007) (lf 65424633258007)) (node (lf 990909030104334484) (lf 1130534358286712852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798700558169410289718) (lf 7231871355800711905300) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12416376969) (lf 774698305979777040) (lf 12416376969) (lf 12416376969)) (node (lf 4094074925) (lf 7379508371979579588652) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 138005219508342) (lf 6376054815) (lf 6376054815)) (node (lf 139654889996480) (lf 1071953479344177188) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 9076734940747651481668) (lf 2483200005)) (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 963875880890449984) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 6789149491433807593480) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017446539126980612) (lf 3309943) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 123159530176596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535523155985) (lf 1130534357481406472) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144045712696983726) (lf 9076861010750892507148) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10134659219) (lf 864790095440904244) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 918828887084204072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 138000521789476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 8781532965983954173972) (lf 2023669) (lf 2023669))) (node (node (lf 10551960982613777399830) (lf 9297969740255699828752) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 819750794927980590) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1062957274601717828) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 9076843009546522525732) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543577607) (lf 3277145) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059404) (lf 109963242962996) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 963882477960216652) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 8560117987306438590472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 918821190502776862) (lf 16308920467) (lf 16308920467)) (node (lf 101553901350691461298487368) (lf 1044920335097200652) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9224480056519836713138) (lf 8560027918612425900046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295670933) (lf 94567664025616) (lf 14295670933) (lf 14295670933)) (node (lf 1515703) (lf 100060793061416) (lf 1515703) (lf 1515703)) (node (lf 2056413) (lf 96768164585510) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 8560036930209727168534) (lf 2089211) (lf 2089211))) (node (node (lf 319523) (lf 9371864802941729341456) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 7896161322331974303790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 1130534363923857512) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 8781532975879558823974) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133315338247) (lf 3228003) (lf 40133315338247) (lf 40133315338247)) (node (lf 8707709976289488486540) (lf 12214730806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1008923971792142422) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 9076861008551869251592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206245908618) (lf 12215148598) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702859493557) (lf 6715425577628246376478) (lf 134702859493557) (lf 134702859493557)) (node (lf 1089988771796639890) (lf 1130537656418992142) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16980549845) (lf 8707908115977032499214) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282159239) (lf 6420178585559972954128) (lf 12282159239) (lf 12282159239)) (node (lf 2056381) (lf 954875276826345512) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1130538757541249062) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 8707745990788493377558) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 810742502000967812) (lf 112160789856286) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 98963563331636) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304034852) (lf 1130538762775740532) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309863) (lf 1098979475960266808) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 1044949474571255888) (lf 90117)) (node (lf 1368103) (lf 10604118046) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8265006136212335362102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 7674476113383164837896) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34637770711055) (lf 12885540928) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 129752774959212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 792714907673067532) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44531361898509) (lf 639043) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 7896071241543333707806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241820693) (lf 1130494775867523092) (lf 6241820693) (lf 6241820693)) (node (lf 139104664461525) (lf 7674521155976508391444) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 9297870661063897497616) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 123151745400872) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 114361021718608) (lf 14832804045) (lf 14832804045)) (node (lf 17114783967) (lf 6789149506826970382372) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1204363) (lf 3391803) (lf 8560226100085774745656) (lf 1204363)) (node (lf 31338833174565) (lf 95669054717996) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430052487) (lf 7822338327135587500096) (lf 14430052487) (lf 14430052487)) (node (lf 1908967) (lf 8559964864919107715080) (lf 1908967) (lf 1908967))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 123158993305676) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 828747552714588168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438094895) (lf 1071953477733564428) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11879456909) (lf 109955995164712) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1144001175227056158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 138000521674774) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 882802293920530452) (lf 17114783975) (lf 17114783975))) (node (node (lf 101165137297544) (lf 6715398548333900709904) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 1044936279022436408) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 8560118002699601379364) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 9076843033735778336848) (lf 11074084997)) (node (lf 11611234443) (lf 109962840309806) (lf 11611234443) (lf 11611234443)) (node (lf 5436416009) (lf 7822338331533634011208) (lf 5436416009) (lf 5436416009)) (node (lf 15638241481) (lf 9076545756577952743432) (lf 15638241481) (lf 15638241481))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 105564995944592) (lf 14362214486) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750412305) (lf 698136016963354636) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657386792662171752) (lf 6124994650483552600078) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220629) (lf 1144013272338382900) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1144008871808172072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189121772027976) (lf 936838892849070116) (lf 189121772027976) (lf 189121772027976)) (node (lf 16577798329) (lf 9003056024455457079316) (lf 16577798329) (lf 16577798329))) (node (node (lf 14966579343) (lf 7822284257551779889168) (lf 14966579343) (lf 14966579343)) (node (lf 12953575607) (lf 7822284274044454305838) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 1130538759554515012) (lf 942183) (lf 942183)) (node (lf 3162383) (lf 1044931881714122790) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 1008922871206674510) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722466349) (lf 9076680864566774104072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789794823) (lf 810737552788455440) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339638464533) (lf 6715389548831227346974) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 1130538755796418572) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68727329169461) (lf 8707610878401625505806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 109960827043856) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 918839882200645672) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 1130511269750145062) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 828759098526203926) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400995) (lf 9371900831738748370960) (lf 1400995) (lf 1400995)) (node (lf 106115557171377) (lf 819754093462863924) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 1130534364192292972) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 9002947947960004640806) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 1107999869354557520) (lf 155655)) (node (lf 56628540203047) (lf 11677319208) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 918834387058524214) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 6124958618387998687240) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205152083120300036) (lf 3342697) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11142328842320922066958) (lf 12885819456) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 121510062301381) (lf 698136016694919176) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574827) (lf 8781316788803793485836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1225023080250851340) (lf 15033720928) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857884217955877012) (lf 8265042151815214858270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1130511268542185492) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 6789140490831622602772) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 79170072018960) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 1135023662652096552) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 129754184507500) (lf 1826911) (lf 1826911)) (node (lf 2089213) (lf 8707610890496253411364) (lf 2089213) (lf 2089213)))) (node (node (node (lf 872488965) (lf 3408193) (lf 8707908139066776682552) (lf 872488965)) (node (lf 57728185999399) (lf 109962706092076) (lf 57728185999399) (lf 57728185999399)) (node (lf 14362935430) (lf 954868679756595264) (lf 14362935430) (lf 14362935430)) (node (lf 16040911015) (lf 6789140484234552836104) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 14227767374) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322848423588720623630) (lf 936833943771676680) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 140203773485231) (lf 8707691942095406694412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940553) (lf 138549404860456) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669479) (lf 9371909846634584522782) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 1130531059885998102) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781943) (lf 7674674278363839266836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 783705505234534416) (lf 1269907) (lf 1269907)) (node (lf 1135012671898681516) (lf 7822338316140471222316) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843297) (lf 1071957876786708536) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 8560226089090658467876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 9076861061328427384936) (lf 13221601413)) (node (lf 15771984011) (lf 117659421818926) (lf 15771984011) (lf 15771984011)) (node (lf 15638012101) (lf 1144024264971518024) (lf 15638012101) (lf 15638012101)) (node (lf 7449960491) (lf 1044931879700856840) (lf 7449960491) (lf 7449960491))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691405331) (lf 138553498501216) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192781) (lf 96767426265100) (lf 62128917192781) (lf 62128917192781)) (node (lf 1990771) (lf 8559964868217642598414) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645083369476) (lf 1008911880586788928) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558569) (lf 819754091852234792) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 1130531060825522212) (lf 761931) (lf 761931)) (node (lf 1908921) (lf 792723704437309462) (lf 1908921) (lf 1908921))) (node (node (lf 1843359) (lf 7527172381168909221904) (lf 1843359) (lf 1843359)) (node (lf 17114325175) (lf 900815590502498350) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1130533262801600592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 7231952430489609371686) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 128656552321162) (lf 123152819290190) (lf 128656552321162) (lf 128656552321162)) (node (lf 110016824881924623630630956) (lf 9002947931467330224136) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 96216999387275) (lf 10603749406) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 7895981169550786134046) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 828747553117241358) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101521842143284) (lf 936845489046421518) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10256777044239291965446) (lf 117657408552976) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 516123) (lf 1144019866924613672) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 1130531060959739942) (lf 2056395) (lf 2056395)) (node (lf 16980549821) (lf 1062946279149895702) (lf 16980549821) (lf 16980549821))) (node (node (lf 55528357404677) (lf 10603528222) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953526449) (lf 9298023803242437673012) (lf 12953526449) (lf 12953526449)) (node (lf 7047258149) (lf 1108015261108060268) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 9076843010646034153510) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 1071986465498316908) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 13690830888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 1144014369366589494) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 8559928836122088685576) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 3244397) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318524510351) (lf 116561655005256) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 698140414741495816) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856897103) (lf 7231862344203410636812) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 97316511015053) (lf 917571) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508519) (lf 918821192918990878) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 1062934734143586324) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975031351) (lf 8707601874500905631764) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12416376981) (lf 6420241635954756255760) (lf 12416376981) (lf 12416376981)) (node (lf 4362575925) (lf 1144052852273938472) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 134152231018612) (lf 6510338079) (lf 6510338079)) (node (lf 2089153) (lf 936845490522816548) (lf 2089153) (lf 2089153)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8560226106682844512324) (lf 1409392645)) (node (lf 57727112224777) (lf 117659287601196) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1144019866924728384) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8781388844198808289288) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 3211639) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751783085) (lf 16912449614) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1062934733338279944) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 9076734909961325903884) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 810743601377476654) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 9372080983420424912926) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716439) (lf 747687708499165220) (lf 16577716439) (lf 16577716439)) (node (lf 140204310323415) (lf 7674728321559367811092) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 52228882882575) (lf 7084360451406527102992) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592287) (lf 1008900882047959084) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 1130517868833275972) (lf 15101305041) (lf 15101305041)) (node (lf 3383707) (lf 9076734923155465437220) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 139649654702126) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012041) (lf 9298113888429124780108) (lf 15638012041) (lf 15638012041)) (node (lf 15906726059) (lf 1107982274484158472) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308936883) (lf 139654889193596) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 1130511268005314572) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 792723703900438542) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 1144037461594194016) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405158271937314856) (lf 864791188308672552) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1827037) (lf 1130534359360454692) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 792724803948953622) (lf 1040507) (lf 1040507))) (node (node (lf 15101075601) (lf 918813494055895056) (lf 15101075601) (lf 15101075601)) (node (lf 1581121) (lf 918829989012013102) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1062977065811017832) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 7674728331454972461094) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3539297) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 116560447045686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 1144052852273938510) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 9003056017858387312648) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6420178585566483398790) (lf 11678277678) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573477) (lf 9371720695450234617886) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1130531059349127182) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 8781532962685419290638) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546503) (lf 139647641436176) (lf 10671546503) (lf 10671546503)) (node (lf 1548467) (lf 1135017065582231592) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1130534359494672422) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 7231952421693516349462) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044026257412) (lf 100066161770526) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 918833287546896436) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130537662861443182) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 1044936280431722552) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 8560172056890246201400) (lf 1335429)) (node (lf 1035927981531652258) (lf 15033172008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026932878649892996) (lf 1008906379606097974) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927719) (lf 8707529810309797806088) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3244399) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 139651399532616) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132676) (lf 747682759421771784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 7674593209172499939340) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114910844559503) (lf 17046683715) (lf 114910844559503) (lf 114910844559503)) (node (lf 65425170161703) (lf 963857187447881758) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653364884) (lf 1130537656821645332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086115580952630) (lf 7674593213570546450452) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1220745) (lf 774698308261478416) (lf 1220745) (lf 1220745)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 882806692436803640) (lf 8523604047) (lf 8523604047)) (node (lf 3162371) (lf 1098975077108449316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 8707908145663846449220) (lf 4630683653)) (node (lf 3020251147) (lf 139649520484396) (lf 3020251147) (lf 3020251147)) (node (lf 7047028805) (lf 9298122889031309770816) (lf 7047028805) (lf 7047028805)) (node (lf 13282128667113555558440) (lf 7674593206973476683784) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95117487743115) (lf 3342711) (lf 95117487743115) (lf 95117487743115)) (node (lf 105564995961004) (lf 14227996756) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412361) (lf 1098963530357309448) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 6124985643284297842702) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 98966985883700) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 94563234840616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272597) (lf 828752501791981604) (lf 6510272597) (lf 6510272597)) (node (lf 16577896681) (lf 8560226080294565445652) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960982613777399822) (lf 9371756716550672252944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 819750797209681966) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 1130533261996294212) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 9076861023945032040484) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3293529) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856010252) (lf 112162266251316) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 1008918474234003532) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 8707691939896383438856) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 86866653413406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901283135817486237712) (lf 1130531059214909452) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007157) (lf 792724803412082702) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 95667175669776) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 1008906378532012072) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 138000521805862) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 8707610882799672016918) (lf 2056435) (lf 2056435))) (node (node (lf 352291) (lf 79172354031632) (lf 352291) (lf 352291)) (node (lf 175926223028284) (lf 954858786031042606) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 1099005862830047336) (lf 1990891) (lf 1990891)) (node (lf 3293463) (lf 9076680881059448520742) (lf 3293463) (lf 3293463)))) (node (node (node (lf 22541129293829) (lf 3260771) (lf 22541129293829) (lf 22541129293829)) (node (lf 8707709974640019669132) (lf 138550679928886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1135030259722092640) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 792711609138135052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206245908614) (lf 12886237248) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973625493) (lf 7084369466302363254814) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1130538755930636302) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 9076861011850404134926) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 7084261372214724771856) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 112157702848552) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 101166882185272) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902398014) (lf 8781532967083465801750) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1026919682631049378) (lf 10603839518) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042021381) (lf 954862084565925940) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906709733) (lf 6051162634893771505672) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 1107986675215024184) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 1062963873080770640) (lf 155653)) (node (lf 30239724216359) (lf 138549069316126) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 9298023804341949300790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 8559919828922833928200) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 116561118134336) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 138004682096667) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 6789068428839538032652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361898505) (lf 14228414548) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759972) (lf 8265006123018195828766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 96767426330644) (lf 7852433477) (lf 7852433477)) (node (lf 139104664461493) (lf 8559964871516177481748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 810727101253877776) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 7516831784) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 138002669371472) (lf 16980353237) (lf 16980353237)) (node (lf 17114718431) (lf 7231871364596804927524) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1335435) (lf 3506491) (lf 8707800052675719594040) (lf 1335435)) (node (lf 22542605918217) (lf 98967589650476) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794311) (lf 8265060184905422045248) (lf 15503794311) (lf 15503794311)) (node (lf 15638257831) (lf 8707538817509052563464) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 13691125836) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 1130504670667014152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361578709332567834670) (lf 1098975075497836556) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14026940557) (lf 7516520483) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 8265096195010743402526) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667603) (lf 828747553654112278) (lf 7986667603) (lf 7986667603)) (node (lf 17114783959) (lf 936845489449074708) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 7084333429808762830864) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 7379517379178834346028) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1130531062167699512) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 7674728330355460833316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 9076861048134287851600) (lf 13221568645)) (node (lf 15772000427) (lf 112161863598126) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 918844282663174216) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 828759097586679816) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 1130484879725854732) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657386792662171728) (lf 792716007318929422) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1243022085866012676) (lf 864791194952532022) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1515577) (lf 95662746484776) (lf 1515577) (lf 1515577)) (node (lf 189122443133000) (lf 936838890701586468) (lf 189122443133000) (lf 189122443133000)) (node (lf 2007273) (lf 9003074038853966594068) (lf 2007273) (lf 2007273))) (node (node (lf 8191210140077751713934) (lf 864770300809052176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 864786793483468846) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 1044949473161969744) (lf 843843) (lf 843843)) (node (lf 3211535) (lf 1071953479478394918) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 12080513076) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 116555749425230) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 8560226073697495678984) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43433863667727) (lf 918823943845543952) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864357) (lf 7527046288075924013086) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912656949392) (lf 747682759824424974) (lf 114912656949392) (lf 114912656949392)) (node (lf 13724936101522781798484) (lf 8781397854696597929998) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10256632915856606773254) (lf 112159850332176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499755) (lf 105558351282216) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 936839992360697894) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 882802294054748182) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1466531) (lf 1134986279256981520) (lf 1466531) (lf 1466531)) (node (lf 12953559217) (lf 7896026217641687826484) (lf 12953559217) (lf 12953559217)) (node (lf 7315726437) (lf 1099008061853302892) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 9076734924254977064998) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286727) (lf 3506479) (lf 1062977067220303976) (lf 286727)) (node (lf 88858040197222780681601030) (lf 12214255656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377215173) (lf 9371864823832450269238) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 792711608869699592) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731907719) (lf 3391851) (lf 9731907719) (lf 9731907719)) (node (lf 11142328850567594852366) (lf 138551351017536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323589) (lf 1130481580922486792) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929871) (lf 9076464693983683182604) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1225023080250851336) (lf 15033172035) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857885867424645268) (lf 918821190637289502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 1130517865612050452) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 7231862348601457147924) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7896026205551422750854) (lf 79172353720336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 1144030862041055272) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 138004548419692) (lf 6510338135) (lf 6510338135)) (node (lf 17114833121) (lf 9002758795676143108132) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 8781695115361749106744) (lf 1409359877)) (node (lf 57727112241161) (lf 112161729380396) (lf 57727112241161) (lf 57727112241161)) (node (lf 15436677254) (lf 963875879145553984) (lf 15436677254) (lf 15436677254)) (node (lf 2023655) (lf 7674584199774221926408) (lf 2023655) (lf 2023655))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 14362001486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551566) (lf 1130517864806744072) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203773452463) (lf 8560226075896518934540) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114910844559497) (lf 810742501865848876) (lf 114910844559497) (lf 114910844559497)) (node (lf 135802102669463) (lf 1008893185466564638) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650899) (lf 1062934734277804054) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 8560117993903508357140) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269899) (lf 7822203192758487072784) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1130534360702631992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3482023) (lf 8707800041680603316260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 9076870070726705397868) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 123156980039726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490495625) (lf 1008918473160114252) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176133265261412394) (lf 1062946278210371592) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7717969971) (lf 139653010145376) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395921) (lf 138000521592844) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 8781325797102559870990) (lf 7986913395) (lf 7986913395))) (node (node (lf 1243039680132456452) (lf 954875276826345507) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 35737953542185) (lf 900818886352863272) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 1062939682415673380) (lf 761883) (lf 761883)) (node (lf 135256306679992) (lf 7231862349700968775702) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1581201) (lf 900799095546380304) (lf 1581201) (lf 1581201)) (node (lf 12819226783) (lf 9371846805035894243374) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130534362313244752) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 7674674288259443916838) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3473761) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 109963377180726) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1135030259721961550) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 9076734907762302648328) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96216999387271) (lf 1335336) (lf 96216999387271) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 8264916051025648255006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1130511268139532302) (lf 14430150867) (lf 14430150867)) (node (lf 16980549875) (lf 7231952417295469838350) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671546515) (lf 123154966773776) (lf 10671546515) (lf 10671546515)) (node (lf 417835) (lf 918844280247222312) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1062940781927301158) (lf 1663131) (lf 1663131)) (node (lf 16980484285) (lf 1071953478404653078) (lf 16980484285) (lf 16980484285))) (node (node (lf 88253503491431971867082756) (lf 94568603549726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581241) (lf 7822320306140008218676) (lf 1581241) (lf 1581241)) (node (lf 7852630117) (lf 1108015258960576620) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 9076861025044543668262) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1108015262517346412) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 639016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 9076437670186895654920) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004101) (lf 3260781) (lf 13490004101) (lf 13490004101)) (node (lf 105015240155303) (lf 123158724870216) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 1130485978969063432) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856897071) (lf 7674584201973245181964) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 97316511015049) (lf 16912769148) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424767508503) (lf 9298077834343338311710) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 1130533258775068692) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386390070) (lf 792724803814735892) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1237129) (lf 6641602564839673528336) (lf 1237129) (lf 1237129)) (node (lf 4362575917) (lf 6715398563727063498796) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 138005085290612) (lf 6376054863) (lf 6376054863)) (node (lf 2072801) (lf 1044931881579905060) (lf 2072801) (lf 2072801)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 8707800059272789360708) (lf 2483134469)) (node (lf 57728185999369) (lf 123156845821996) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436416069) (lf 954868681635692608) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960349040712) (lf 9002749773083725561864) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524526737) (lf 17046683726) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412365) (lf 1130533257969762312) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017663150) (lf 8707908114877520871436) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1543675923) (lf 1008901984982138926) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 810742494416699432) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038103) (lf 1130494776941264932) (lf 14967038103) (lf 14967038103)) (node (lf 140204310192311) (lf 8560172037099036901396) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551816850382935736334) (lf 7527082309176361648144) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 9298167914032467279916) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 1044942876092203076) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 8707908128071660404772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856059428) (lf 100067638165556) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 9371900864724097204300) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 7231952413996934955016) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 783713199668396062) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 936833944040112140) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880243) (lf 7231862345302922264590) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 86871082516496) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 900819985864507432) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1130537657895387172) (lf 1810643) (lf 1810643)) (node (lf 1007723) (lf 7231871356900223533078) (lf 1007723) (lf 1007723))) (node (node (lf 123158188507280) (lf 918813496337596432) (lf 123158188507280) (lf 123158188507280)) (node (lf 1441187619047702584) (lf 1008901980485697582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1130533264412213352) (lf 1925351) (lf 1925351)) (node (lf 3162391) (lf 8560172046994641551398) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140421) (lf 1008922872280514644) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127590605) (lf 9076842994153359736840) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 711647915559436422) (lf 11677491246) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573461) (lf 8264925058224903012382) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1062934733740933134) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 8560226076996030562318) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282224791) (lf 711647908646338576) (lf 12282224791) (lf 12282224791)) (node (lf 1548459) (lf 1144024264971190312) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1098969578946330662) (lf 6510321741) (lf 6510321741)) (node (lf 69826975227999) (lf 7674728322658879438870) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 99517413499013) (lf 105563719991326) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 9298077846437966217268) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1108016360619688046) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 1062950678941237304) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 8707746009480191049784) (lf 1138823)) (node (lf 1035923583015338118) (lf 917544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276696404100) (lf 900825483825446976) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986798631) (lf 6124994647185017716744) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221903) (lf 13690847308) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 1130494775062216712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 9076545758776975998988) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 810737553727979550) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 1008893184392675358) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 747682760361295894) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783987) (lf 8560036929110215540756) (lf 17114783987) (lf 17114783987))) (node (node (lf 1515669) (lf 9297933711458680799248) (lf 1515669) (lf 1515669)) (node (lf 8389107757) (lf 810742496161595436) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 1130511270958104632) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 1107982276363206692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 9003074065242245660740) (lf 4630814725)) (node (lf 7181033515) (lf 98967723868206) (lf 7181033515) (lf 7181033515)) (node (lf 4899512329) (lf 9371909865326282195008) (lf 4899512329) (lf 4899512329)) (node (lf 13282160193960348811304) (lf 8560036922513145774088) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318457409680) (lf 138552693194836) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843434569) (lf 1130537656016338952) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 6789068429939049660430) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 1008905283517022260) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 954857684640038952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 1130504672546062372) (lf 6510272585) (lf 6510272585)) (node (lf 16577896633) (lf 8707800032884510294036) (lf 16577896633) (lf 16577896633))) (node (node (lf 86441664369572064459407374) (lf 7084369458605781860368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 9371765740242601426990) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 1071964473856475204) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 828759099599945766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3342681) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292645) (lf 12080234548) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249731208) (lf 9298167931624653324364) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792478797) (lf 7674728314962298044424) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863553039) (lf 10939924496) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 1008893184392364062) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1062934733606715404) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415253) (lf 7231871352502177021966) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087049461892) (lf 98965710602256) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 100063074762792) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 828753601303609382) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 8781397859094644441110) (lf 2056427) (lf 2056427))) (node (node (lf 417827) (lf 1134986279256702992) (lf 417827) (lf 417827)) (node (lf 175926223028280) (lf 963865985285799982) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 1130537662458789992) (lf 1925283) (lf 1925283)) (node (lf 3326231) (lf 8560226090190170095654) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40134925950981) (lf 3309923) (lf 40134925950981) (lf 40134925950981)) (node (lf 8707709976289488437388) (lf 139650191573046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59929625468997) (lf 1144037459111051360) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598604) (lf 6789041407241773760524) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 783713206178758790) (lf 12885450816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 819741998834958366) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933445) (lf 738675560972320788) (lf 5704933445) (lf 5704933445)) (node (lf 16443547861) (lf 6124994653782087483412) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429905047) (lf 7526983229984559317008) (lf 14429905047) (lf 14429905047)) (node (lf 1564843) (lf 1135019264605519912) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 138001058758712) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544365527102) (lf 8707908120375079010326) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026915284114751620) (lf 116558836432926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904130) (lf 9298113875234985246772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 6124949611188743929864) (lf 16443580645) (lf 16443580645)) (node (lf 3309867) (lf 936856486444400708) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 1071971072335528016) (lf 286725)) (node (lf 30239321546759) (lf 139648580960286) (lf 30239321546759) (lf 30239321546759)) (node (lf 117111747322053) (lf 9371810780636921724982) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 9076428662987640897544) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152082650513412) (lf 3260777) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142112669538808283150) (lf 117660629778496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 698134917183275016) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 8559955859918876213260) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 44531361882121) (lf 14362632278) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 9298023791147809767454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 828747553519894548) (lf 5704818709) (lf 5704818709)) (node (lf 139104664330421) (lf 8707538824106122330132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532423) (lf 819734300642836496) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 1008922871206674472) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 127555161251944) (lf 16980353229) (lf 16980353229)) (node (lf 17114718399) (lf 7674593222366639472676) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 729663413244969092) (lf 3350935) (lf 8781587028970692018232) (lf 729663413244969092)) (node (lf 57727112241189) (lf 100067101294636) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503908999) (lf 918839884616663104) (lf 15503908999) (lf 15503908999)) (node (lf 16577847527) (lf 6125057697579801018376) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 138552156323916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806735) (lf 882790748243132424) (lf 61028331806735) (lf 61028331806735)) (node (lf 110620845065368920025317422) (lf 7231952416195958210572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114910844559501) (lf 10939662376) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015777091751) (lf 9371900839435329765406) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054807) (lf 1130511268676403222) (lf 6376054807) (lf 6376054807)) (node (lf 17114783927) (lf 1044931880506163220) (lf 17114783927) (lf 17114783927))) (node (node (lf 253979) (lf 7379481334988652527632) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 819749695416352812) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 1062950677531951160) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 8707745998485074772004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 8781713156148537688168) (lf 10000375941)) (node (lf 11745452171) (lf 11677581358) (lf 11745452171) (lf 11745452171)) (node (lf 7047028745) (lf 109958679609416) (lf 7047028745) (lf 7047028745)) (node (lf 1925227) (lf 882802293115224072) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 139652339056726) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 738675560435449868) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662138960) (lf 7231799294908138962958) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1243039678052057092) (lf 963870386754863158) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558581) (lf 95665028186152) (lf 35737953558581) (lf 35737953558581)) (node (lf 189122443116616) (lf 1130517866685792292) (lf 189122443116616) (lf 189122443116616)) (node (lf 2007225) (lf 9076861015148939018260) (lf 2007225) (lf 2007225))) (node (node (lf 1302673) (lf 9298023783451228373008) (lf 1302673) (lf 1302673)) (node (lf 12819292335) (lf 9371810776238875213870) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 1130531063778312272) (lf 843811) (lf 843811)) (node (lf 3244303) (lf 1098975077242667046) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 138550545711156) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 1008923970718318670) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 8707800026287440527368) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81604190059559036492267526) (lf 918813493921603600) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 774706002561171486) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734800) (lf 1130494775464869902) (lf 123159329734800) (lf 123159329734800)) (node (lf 13724936101522781667380) (lf 9076545759876487626766) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10256777031044682629126) (lf 9664315408) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499739) (lf 1008911876090232872) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 1130517866820010022) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 936845489583292438) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351717) (lf 1143993478645940240) (lf 1351717) (lf 1351717)) (node (lf 1581245) (lf 8264961099116549947444) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 1130537662727225452) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 8707908129171172032550) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3522863) (lf 1071984266475061352) (lf 548871)) (node (lf 88859811120685952419553314) (lf 12885426216) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111478853765) (lf 963870381587415094) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 6789041405042750504968) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490004103) (lf 3457387) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594819598) (lf 139650862661696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724033677) (lf 698139315229851656) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929839) (lf 7674521151578461880332) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 79724190736521) (lf 917539) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 7822338308443889827870) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1044920335634071572) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260727) (lf 7674584206371291693076) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1237141) (lf 1134986279256391696) (lf 1237141) (lf 1237141)) (node (lf 9224227824150015983770) (lf 138546787516456) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 130853696135278) (lf 6510338127) (lf 6510338127)) (node (lf 17114833089) (lf 828759099465728036) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 8781713129760258621496) (lf 2483101701)) (node (lf 31338833158153) (lf 11543363628) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200129670) (lf 1008911876090347584) (lf 126458200129670) (lf 126458200129670)) (node (lf 16577781927) (lf 8560027915313891016712) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740152582155) (lf 3342709) (lf 24740152582155) (lf 24740152582155)) (node (lf 8781505959783715618958) (lf 15033172046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 1044920334828765192) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139654017663206) (lf 8707800028486463782924) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14027202705) (lf 918828892922937388) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 1134993975838375966) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134423) (lf 1130533258909286422) (lf 14430134423) (lf 14430134423)) (node (lf 140204310421719) (lf 8707691946493453205524) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302559) (lf 783705507516235792) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1008900880974069804) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 1130537659237564472) (lf 15101321425) (lf 15101321425)) (node (lf 3514795) (lf 8781587017975575740452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 9076897092324469669996) (lf 13221666949)) (node (lf 1417261) (lf 11677859886) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 112157702864972) (lf 15638077641) (lf 15638077641)) (node (lf 16040960235) (lf 1071953477465128968) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401546) (lf 3359103) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282405043) (lf 16912449648) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 828747552983023628) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577896691) (lf 9002686725987477143566) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 112157702848547) (lf 12147925139) (lf 12147925139)) (node (lf 1405154423445291048) (lf 954862082686615592) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 778315) (lf 1130533259848810532) (lf 778315) (lf 778315)) (node (lf 2056315) (lf 7674584207470803320854) (lf 2056315) (lf 2056315))) (node (node (lf 1843345) (lf 900799097828081680) (lf 1843345) (lf 1843345)) (node (lf 17114325167) (lf 918829986730311726) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1130537660848177232) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 8560118003799113007142) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162635) (lf 1144037459110920270) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639757) (lf 8707908112678497615880) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 11544059948) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 774706004842872862) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 936833944174329870) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 7674674275065304383502) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159251) (lf 9664593936) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558540946620442) (lf 954873077803057192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1130533259983028262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664527037) (lf 1098975076168925206) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274378863047984037892) (lf 95668115193886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581233) (lf 900818889037381684) (lf 1581233) (lf 1581233)) (node (lf 7315693637) (lf 1130538762238869612) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 882806693846089784) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 1099009162774216814) (lf 1138821)) (node (lf 100617059360903) (lf 14227767336) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964864197) (lf 963870383332311094) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274535) (lf 792714907404632072) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490069641) (lf 3162479) (lf 13490069641) (lf 13490069641)) (node (lf 97318524477583) (lf 13422690376) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 738675560167014408) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 792724803277864972) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059465) (lf 16912449603) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 9371864810638310735902) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 1071941933398343700) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386258998) (lf 6789149498030877360148) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1515671) (lf 7527046280379342618640) (lf 1515671) (lf 1515671)) (node (lf 8389140541) (lf 7084360466799689891884) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 135251742646390) (lf 8523604055) (lf 8523604055)) (node (lf 2072769) (lf 1062946280089419812) (lf 2072769) (lf 2072769)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 9002947964452679057476) (lf 4630618117)) (node (lf 1400875) (lf 11543642156) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 9371900858127027437632) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040680) (lf 792724803009429512) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887797105876965343236) (lf 3277175) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106114751766673) (lf 117661971955796) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434573) (lf 1071941932593037320) (lf 62127843434573) (lf 62127843434573)) (node (lf 139654017630382) (lf 9076842996352382992396) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5570224147) (lf 819754099167117364) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 864785690750451752) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650839) (lf 96768030367780) (lf 16577650839) (lf 16577650839)) (node (lf 9372058511608756486326) (lf 8707745989688981749780) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960965571011592206) (lf 810727105280507920) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 7084369475098456277038) (lf 4228309039) (lf 4228309039)) (node (lf 1843409) (lf 1130531062973005892) (lf 1843409) (lf 1843409)) (node (lf 3211529) (lf 9003056033251550101540) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 11068532857727317475340) (lf 105565196386356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 8265105227498765598796) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 7674674271766769500168) (lf 16040943787) (lf 16040943787))) (node (node (lf 17043571204107) (lf 3473791) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308953267) (lf 864777994169024542) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 1130517865075179532) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 7674584203072756809742) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408773) (lf 9664004112) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 918834384642424872) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1130538757407031332) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 7674593214670058078230) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 9298077826646756917264) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 95665028448302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887)) (node (lf 3211543) (lf 8707745999584586399782) (lf 3211543) (lf 3211543)))) (node (node (node (lf 22541129293831) (lf 3195235) (lf 22541129293831) (lf 22541129293831)) (node (lf 8707655931444491223180) (lf 123157516910646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 1144030862041284692) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 9003074032256896827400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783705509597364358) (lf 12080930868) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 783713204097630238) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 1130533258372415502) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 9076734911060837531662) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 6346391609265000529936) (lf 14429708439) (lf 14429708439)) (node (lf 1548443) (lf 112155421147176) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1130537658029604902) (lf 8389402717) (lf 8389402717)) (node (lf 69826975227967) (lf 8560172038198548529174) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125906229502117) (lf 109961766567966) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1008905279020580916) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1130538762373087342) (lf 6778560549) (lf 6778560549)) (node (lf 3260711) (lf 1071957878195994680) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3326265) (lf 8781532985775163473976) (lf 1204359)) (node (lf 1035927981061849222) (lf 16912449576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276964839556) (lf 900825486107148352) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040927463) (lf 7231799291609604079624) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3375473) (lf 5033287691) (lf 5033287691)) (node (lf 96218744414351) (lf 116561923440716) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 96767426232328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 936845488912203788) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 97316510998665) (lf 94568939094056) (lf 97316510998665) (lf 97316510998665)) (node (lf 93694038668630720082395158) (lf 86868935426078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 1130494776001740822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 8707610881700160389140) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416360585) (lf 9371720687753653223440) (lf 12416360585) (lf 12416360585)) (node (lf 12953559221) (lf 7822230229749414133804) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 936849887965347896) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 7231952429390097743908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9076861041537218084932) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 100067235512366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 9298167925027583557696) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960214593576) (lf 8707610875103090622472) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 864788446912544912) (lf 139652204838996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535523123217) (lf 1107970729612066824) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913489) (lf 8707529813608332689422) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161436819) (lf 98966986162228) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 1008900880973791272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256201) (lf 882795697320525860) (lf 6510256201) (lf 6510256201)) (node (lf 2023657) (lf 9002947938064399990804) (lf 2023657) (lf 2023657))) (node (node (lf 10671546511) (lf 7527136352371890192400) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 7379562416274619760686) (lf 8523341871) (lf 8523341871)) (node (lf 827427) (lf 1130534361507938372) (lf 827427) (lf 827427)) (node (lf 3178765) (lf 882802295128490022) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1135019264605814860) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 8560172030501967134728) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603750411) (lf 9664225296) (lf 25840603750411) (lf 25840603750411)) (node (lf 29140480991253) (lf 86868935114782) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724066449) (lf 1130533258238197772) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415221) (lf 7674593210272011567118) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 1135007169977434152) (lf 1515701) (lf 1515701)) (node (lf 1827019) (lf 1130504672680280102) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 9002758787979561713686) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 1143993478645661712) (lf 1351843) (lf 1351843)) (node (lf 175926223011896) (lf 1008901981559586862) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990819) (lf 1130538761970434152) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 8707800042780114944038) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3539301) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 137997836312584) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 9076437672385918910476) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1187857) (lf 13691543628) (lf 1187857) (lf 1187857)) (node (lf 134702859460757) (lf 8264961087021922041886) (lf 134702859460757) (lf 134702859460757)) (node (lf 7852433491) (lf 1130493676355878932) (lf 7852433491) (lf 7852433491)) (node (lf 16443547829) (lf 792716007721582612) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985488019) (lf 711647911196475408) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 1144026463994478632) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 107763951951940) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 9076861016248450646038) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026919682161262724) (lf 117658348077086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 1135006070466281524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 792710509358055432) (lf 15638241477) (lf 15638241477)) (node (lf 3375405) (lf 1044942877501489220) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p32879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ba2d9c2e3001a000430985eb225512463d6830f020e03fc02d805700aa124487085b3223e3b7a2d9c30f21c203fc88f8edd19ce3394271c449085a10ac2e685d50a6a14bc245856f090a11ac00b841a891716cc24584e2892344b413f87ad020e01dc03c80ff00b6015c0c7819709223f4c7e08edf1e363f340df829d1fc2359c6b2830f00aa03d488580170046063429185350a6e14bc7f2856f1dc63b947ef879d1fc73f74773c44b22313b963028495083d3b8e27d851121720b9c7f1449184fe01dc03c80ff00b6015c02a912f09223b74224807700f203fc02d805700aa446c2168ee10c5218b47728ee70f3a3b8c7edc48d09c9124613f830f00aa06fc14e80f52216446c85980170046063429a85370a5e1244224842d0b9a106c246848b0ade35cc6b58d790f3a35ba248cfd91ac63f547ed856f0f3a16cc7eb849109cd44be7df8d591db6356c22481bf01ea442c216842b002e173429a852f083610742c1856ea25b0c3c868c05521a142e6005800121711f3e46087ce912f22fc44b48ad8f4e22b2895c63b03e244944415129889210b243ac60d00a2106a3cec619001e00342f286bb0c9218ec440879d10ea225c2e5870f0d49449e02d805900aa041c7ab911b1eb201dc03c8507221e42042918f5d224718a421847ad8f5a0c3c083805900b60154891912721c23d5a893c18f020e01e407f805b00ae01548708edf1e3606fc0798023031a148c8875123861e1eb4891805900b6015c02a90e11d8603fc07c81c905823d4a891c18f2245443e283800b0002443a85cc14b2172150a892c8c10fd1448e02a90e100ee01e407f805b00ae015400780012236447c75d8ee10a0e17a484084031dca20dc31487a10862215c890c5230a85447e0df80f8a23b01dc03c805900b6420486e87ef0a0a11fc7a48f5f1eb6077c026860704ca0c04100511b889e4466311842c8fdf184c2f4800d0002437431d80b3111607bc3d4c7a90fdd02ae0d680aaa22b099416151139dca141c8405109852a0a441c75081801e00042f4861322291eb6187910921021eb407f81cb09cd4206083807700f2016402d8057210244440c7911300aa003c000842d0c2218c43118f1b1fba141c88bc5e9222b18ec85a8402a2270fdc083807900b601d402a800b0002117431184310a46434478d8507221f150c42b88c10f9e051a840c05b00aa4202886c5b703a9216644e88588f5b16dc3d6510b815203d2884c30f020e016402d805700aa442c887910d2212444676482971ead44260df9108a21b44347b3510f80ee01e4508846d00ee01e402c805b00ae0154887911121a23b0c14e844f1eba43747ac511180ee01e402d805700aa06fc0bb90d1089e10c47708611216d443e02c805b00ae015488690d11ea544360df817721c63b6a885c3f7061e041c03b807901fe02b402d805700aa1eb450890df09ba119c07a9109a1a23b7a3d6c7ad220f03fc0ea50ef804606323efd0ef0fbd441634482aca1cf432c3f150c9a1921f7a840d0d11f81213e0f0821e8f5b0724873810700ee1eb23d9d081109d1eb60e8805700b227ac50d81a7036a164c3ef87e30f661eb4434884f142a12ac2a585aca207193c35751018c2a42da873c07721ce0ebc50750ff852e3b1a87ed0db118543ee3ac82210c5618bc3c450f99ea643de318842ca1eb18bc10f50f383c20882878c1cb13e9213642690ef91a221a2876c15102ae009a875c5830a3143a63168430a1cf07241dc89eaa1cb431c2d650e38c6210c2870c1e10c62088286fc58109ba127286ec613216d436e468884ca1b320ec3e8c89d0fa1224e45a8892a1af160424e50d5a176150285cd0b90f9d434e4608836a1a30784867c631043d433644988b51071432e3d6884e9003231c40050c98f6621a42d650c7a0ea21aa862ca0703922a3a861c83d10ce1fb2860c587094542fe1d0909ea17b150c85dc8372173230442b505f8b96417c41a50b7801e00042f484010c7642d641b88c1110542ce0d481ad01e942c6327867ea15f227c36250ad84820aa2855c5d70bb61aba854c5cd0b9e1aba467c6c7113f233c468889e82b7056c20a852091471eb445150a7a0ce230a3bcc7530b361a5c3bc50a58686428e1c182b0a143078c0f2838ea13f090413c505d8ea61a5c82e509d88ce15ba84dc757075219ec3b850998f5a1f2408547cb918a0f5a3d7c7af0f9520464638810a12f01c42165095859e4192849c0db0b3a41c2832c241074a0e3a462d07510551eae3a8839d0cc21b1444f88a10f661eac42688c50ece152483250918c121072847c7e7211b22fc3f846b7a0b20f7235ac6b50baa1ada845c0db20d503e607c801d01f5422641483d6a10f236c418c3d70f631ec4418480f8f62203a842c7530b361df2841c79d10ea172a83fd07f0ef9420645288d6a0ff235c405c8a5101541f6146889f100f2344403507b8272009a83cc4ed0a3541de3628767114241d646388c4a0e7018c07a506b8ea641aa838c1a707660f6c0dd906f905241b646887dea0d716740d3869707821df40dd906991b21f9643887e4a0cf234446750658a9612ba831c3a504e94186440905f917e21d282ec3b50b361df482dc3db20b3233c4688828a0af13041efc58f0b590f761ef836307b941560d38593076606e2829c4650935414632c83890add) (ReplayFast.packedGroup 6 0x45f60cd8f0ea2f7141c201517980b205a40028086a2ef011c8a15175863a45aa8b9c827111618da8b8c02f00563a528b7c889010e45b643387ba868318b4033842e867f0cfc1bd8340821f00fc08791449edb075c7b6516b83b245828b4c1d9062608ac10991170c79459e3fa87c7916a1f1a8b2c1d9045208448b1d129010d458630b80610425457e0ec81350622084c0b4915d8fee456e44e87d8861b01b42164309861a0dcc18450cf80e6433a5f5c1770b4e14e25cbd15b17d60e745cb515b872e0e4c1ca8ba28e2b18542f386cd0c6a220445f88b10e293a8e0ef804903f11a1e7508e9f0d7e3a8a341c6870b9e1a0a8acc4dd0b021292419c7510afa02cc7a4866704b22324401c8a5100520164198804a2af183410051558a1e15ba3d5c4c50f55454e05080c8a2a30f1c19c45df8bbe009a8a7c5cd0b9e1ac28a6c60509321a1a813d023204e1aec812514b898a135c2678c4ca0ff0a343a9907ea293209c44541ef83ae00d412981eea28f0284079514581420332803d005200e1aec8014ec58c5e088246ac3c51d8922f607b8243014209ea40ac57f0b02107a191c32311aa22f440a51438142032a8a0c1ad019544fe27786d891532304454513d814203d289dc1e30486009a89cc313042544de14e8115058144d63f588ab913a22aa899c2cf071d44be0f0862b0bc144a684687b4a24f077c2f047e9810a1fa488ec8c10f6d445e84688808b67007c2d9511584820a9a888cdaf05c6346a83bc75120ed443e022841ca20317843ad86d30add43fe027841ca1f328542608a1aa1bb075c86181f2a1a30ec41eb50b7872e1d8a840c3f1080141862ad856d09393f8e0eb81ee8ec71d443b14fe18ea20e6c3b14f6f8eb63dba7edc3f10bd210dc2004f6f8da215ba7b6c2e30bd600e40f84f618bd210ec31d4f5f869e1fc445f881681a705dc2d381c4819f033c00b80d29ebb160c203849c9eb7069c1de80e503753d5e1d890608de71c0c37985e09e930e7433387669dff0e5c2bb858d1dfb16b4767c3db1d8f21bc438882e9d8b090415982ac9d871d5c2c286f90ee13b062be865f20ed1fbe0ef80430c160bf40ff47a1809e10623cfc0130f421e7a271c07109c51f4e2d6877d0f4f419c43444e38a6e43a2248c3cf0f11122e2ff84168527180432241c38bd607ba0e0c1e10652087a07dc3ef05810036149810700b2016c02b8055001a3d9c7ab91111d9901e63d387d2801b0a4c03b807900b2016c02b80551d823d4c761911b1eb200347ae8629053a1ad421686b30892193c7aa8f5b08fe44043c08f60801b016c760829300b2015402b8ec322363d6468f8f531a3a03fc00680fb01ee07040e180170152124427183e90fde3d54224848b085a10ac2b785cd2251003602d8ec10526016402a80571d86446c7ac8f5300ee01e407f829b0922138c1f487ef1eaa11247ed842d1eb618b40068f610d9a1d1c7af47ef80b2016c7a9807700f203fc86e87ef08fe3d2488a8f5a89c7016c02c805522363d647a983410c5a10b42248f55223a449c77e449180b63b04149805900aa446c7ac8613092201dc03c8ec516aa06742248efd09c63d52762c05b05263b0402c805522363d647a9849100ee01e403a8b550346112488e8f549d833b141498ec100aa015c02c8ec71d9b18c4765c1e104393b1e14b82991d993b16760863103c20a4c02c805700aa3b147b682a504393b0631881e100aa087486883591d81138e28384e29d833bfc14b82930c62078403b807900b2015c03a8055223610b476584490c26068c76384e30fde14147608ecf009a182c18081fe9dff18c4149805900b6015487c911b086211247b485231dfe3d927b5c30102b93bfe149805900ee01e430981e1216e138c3f7910f08fe14147a58eff1ed63dbc02683010c0607fa7e2c50d0a2215ba772c5ab03a93b8e0f0862504393b7e38c85bb0c7516ce01180f489c7003c0009116852743fc083807700f2016c02b8fc509c63b7c0cb818f1e3603fc14985b29d770b5c1c74d658b0612822d9c1bf1f9a015488f843101ea0a6c14e85cd0bb218b4311801700463f847ee818d0b660cec7c382cf03fd0a4e0cb8fcd031e3c6c07f8523221e3f4c29785350a4606fc6b38d6500aa447c07a910b05260a7400b80250ade3f847718ee51fbe19647f185b3001a3e1c365860d0bc2108420e44e3a1fe015c02d9081031e3aec89784e2a2631c043a651138c4610ba271c05700b63394673807700f203fc02a911b09c610c47708edd0c52444a897d0ff00ae016c840818f1d763394673807901fe0154291910f09c63b72840cfc507de4202896c2cf0675420607f81bf22193f160c790ff020e01dc03c80ff00b6015c02a8fc11e2a44bc283911b1f8642048878fc50a46448a830c39707b520668928818801b184c007800d0c921aec2f285cb20c218f287fc05521a242e6318881b82fa10c23d6c39520b91e263ac87888f3b227440d4491820e1eb4248830f00b2016c02b80550f3a3d9c7ab911121c11e7618780ff00b2016c02b805521fe3d5468e8ec31a3e1124215848b085a1734314862d1eba3d847ed8f5b0f3a03ec07b81c3002e02a485c512989da10723cec05b00b2015488d8f5900ee01e413f879ca1ff016402b80550c62438489490ff1ec944ae0ef8051004d42e620e8fe589da)) (q (ReplayFast.packedGroup 6 0x1ba244dc22906263d7c04547c3917e1f0a410c8b511351f668af917c802300440b2416b91a220841b740779f5601dc02a807300e2019c0368f871e9e38b476b81d90fb21d0c3a48fb31f620c7430e85290d9a1c6445b88bb113a209c3fb87b90fba08540b4816b000a036404151b187d20b0a3ecc0731f0e019c71680711e9e01547d091b10fb147ae31184288fb30c4411481d90c46084c3f887f7117e22743da87d9010e45e401885231f4a112c21451e9826a479e283803b0295477e2848542a3bb176c35940779f5601dc8e78e2c91730fc445c51cf8c46114c21651c983c2433a8e2c08b0d9a46e638c91cf0ff51486396833e8a3b14742aa85209173141c01d854310ae216c4608867106e22e420185bb0e3143be8be88b3826a141c0b4854311631f74413885c903b173c359471b87060a9a2dfc27f05790a568a38ed682730dd4153407b917e1f5203bcfab0272188c03d85e300ee1d247d885f323a23e9203bc71b00f616fc2dc80ff1f4201dc74a800d0202477c76b8f8704524594043827f0f76219c3fc91b504263d3c187911d037e43bc07940779f4201ec07f8d471a86207403b82291f0e3e4c0f091c51dc6433c14a88b111663d3a458c30f1f6616ec2dc815f0a520cf438c82cf05aa22c445d88bf104e21543ee854302d213ec09a8f0f235f011c0ae481d8e36188c03d85bf0b7220747c3805b010e1eec43387f90116084c7d9911d0e7610bc7d8844b0be63e9240ec71b00f616ec2dc80ff235e3d3c40e91b9010d20760f0862301fe351c6a187bb10ce20747c98ee3043e0a54187832f04be0d441e982c2a35f1c6c02c80870f7a209c45d91af1f660c548dec5290e3146be3db88c1106e07848d790cea373015c8eb8ed6a36b16fc2dc90ff8622084a6a2c04b239101ee3a58d4501fe351c6a18fa104523e1c7c981e10c4a477c771821f1d2a0a5403d88b3865e46d4884407b9a8a3e847c982291f0e46847d7807b238a3ecc30c862503c2087c1878f4f0a5246e43668719116622c446088bf106e215487f51b584be0f926a2cf93237a35148da51bd80b6015c8ee8f869a8b1c6c04387bb10ce1fe48de8fb301163e1c8ef8d451d29022e0ec808a9a8b1c6c04391bd1f661ed445f87d50f76219c40e87bd104e22ec42e86231f2603fc6a38d4303c2087c77191db061e0f1c76b835107a635147a7832f04be0b0a6a2c52902d606c40d985430a8a15cc6a251bd8f7a209c42e87b7118220dc38d873b1f6243fe87f9187237944761898311223a3eca8f2c8370a0e230442b8546a3c71924336505f8c92417a8f0c13502d10f961f282c28e37188c38d51df82023e4c8eeced723b70a5c77151d98bb2009a8ebc1bf2279475641b88c10f6e021a8e9c5fb0096112c8e4c4990835125e24b84890add1c6e018871aa38f14b42b751bf833a021c0168f0e8e3b230441b918682733eac09c871d237e471c7d651bf8e3a17b47d887491f4208a48e48f86a347064c787471d8b7e16e439f8fb30e3a3e1c8da805b0626468a38ec6250bc619142258fa50e8a17cc7d843358e3a1782198c331066a0e3a09ccfab237e04e28e8c44b0c89471e8da85fb04523e1c7c981e10c4a087414b86451dae015c22591c71f49473e41388baa39b230443b85caa37f47248df48ad806214148c386e5107b22b441e51cb917e22c28e4c62303c208747c982971dae015c8e38ee71f49471e01880830f6e230441b91872371471631187431f4208a47c391c383c2087c3968430a383100404151bf9f0e08a48da51bd8bfe3e928ddc0a1022603da8c2c00502d104e67d591bb027143fe31190ff08963e941f88031230943fe217912109f643fa8ddc0890f6e230441b86230bf619142258fa500620fc4201850523731d147d8513983b2016c045c61d227102260448001011546de195821ea35b193c35941399f5604e47c391ad236b1d2c7d051b383263d3a8d6c05b0c4602243db87bb1182219c41b87f923660c441898f4f1f6614dc8d651b383b2084c8d8c61d0e7e3eca88ec5371e9d04e631181e102723e840e08f4f043e0164187832b01123ecc3da8529117e1f540b48135033a3c3a09cc1e11f5a04e486750ff8a0a14247d290ff1e1d1c5e124838e8273188c18787171e9e04e438dcfa5089610b209cc0310272022c200d11d106d04e61f8803108061004283808b09f611fc78787bb1d2a04e44338047103a0d3c16e815c8e2f0c3c02c80890f6e1ef43dd87b51182209c43388bf106e217445d881d0faa0d448d78fb30a52150c2a2816b0ae6164c1d98d448b871c6c2e187169a8b35143a28fb10d9a1c6438b86190fa546be311872d235b1cec2178fb108963e948d5c031230d46a60ec861d063a084a8d3c625038146960ec83112347084c3f888bf0f6a02228d0c2991dc5467e02781a2a32b46540338e2ca32b465411680731f0d46562239194a2e745cc3fd519d86220b9c7af916aa32b3eb402a807300e23e1c7a78617232a3c3c8cdc02d2333021c8cbc7bd104e222c31d5195a322464e0ce8fa0a323185c188916b222e462a12fc26704be0e3a8c7c26b019a11b424c8fa5006210028c6c015003a17947d685e904d63e9424c80cca317179431d51898bb61ae28c3c3f10be646162828402a21f1134887518380e643da8c0c4ed0a7145fe36786090bc1) (ReplayFast.packedGroup 6 0x1d6c89f41ef8be207ba069c1a901a53d6e2ce8f5a9edb08c47b641c180de0702149c625052505060d581408db31d6c36c424d83c6093210dc1e1043508060ef820083ff077c0ff41fb83be07ea0fec1df03f919663ae865885b7079416d41f983be07e20e2c1a903891dc63ab87709f0f18b48fe4f4f80de469a76fc06b23b53b5e03990e09167161c84d4077891e106a004c009032a01da3f8c16d004d0a4621d87f084fb1be43cc42138c2e076414a821280ef3d3c13e800900ee017476b86311f26087603281e1052e087213ec8b3001201dc03282910c6247ea13bc27706ea09f26a3c72d0e99350e226842c80ef22cc03b488ba30e42ec2a348378d7618d2412c55106de209443147fb80c207648f0915d22c11f6621d8ede87cb18b421643318a4610aa03bc0091e9e3e1c03080770c2e3e84148822b08661f64198800885233d3c00480771f420a447c381d90c2e08ac18891610ff6209c42e888b1ec218ec7d285e3089a443c27d85430663148c29483411f650a4600480670c6210b47c981e10012433c1878f4f012e11347d290ef00ee17a40f086310012019c10e82991f5e184c14890cf1a8e350c19883e50c6a20dc44143e580ee1aec7d6826907c943be7d9852921dd20de460883722fa447601d8edea1ff019c87bc629085943d603390f6a12b193c33e4d458c0a35127d8c3c72129209643888249e1f08ac87f4e2d88ce128245dd1170c7122ce0d080089163169424848178c9e17823f8c03b1ec242d476f47dd845646723eac22b01160a5688b863a801301dc7168009046a3e848f982948f77117421642f9916205a214ac295001238b403b82351f4208b47c3807304423ecc1948f4f0a52111c7c981e10c621854867830f1a86351c10f91e111661f747d2882710ba22ec8ef85430e323ec427d86cb0c120be43b58708852b3c3c03b8e2d001208d48c9421f83c2087c10e8325221108860f091b6801338b403b84471c5a43d47c3805b0442447478791b31c5a088487a8f8700ee185c7c992111f4a002431d918b0bce3eb47d8914d22e2021c3dd88670ff245d439e8fb28013447478780771c5a205c87a8f870c2e48447d2804f03b2148c44188811112230445f8867106e1f543f887bb0422021c044827f001200148b880ff052a059a88ece2d102e088429192030f7a209c42e91df234543d611088170a46481c7164edf87e217a48bd4e958062021a110c8170a463e4c716807721ea015402d805900ae3e1c7a78ed703c218c429b82971f66088418781891dbe209c3de808901fe00348a38e94a1eb46fc0c78fa100ee205c7168f4f24123ecc87a842300e63e1c88e872d16a943d640b80771f4238b47a792091f66484c3168f9322f243d430986171f5e3e1c14c872d044145e603b8e2d1e9e205c2918881111222fc43387d50fe21eec87f919b22f1484e7d081e11f0e44743968920a37f3e847168077102e148c78792030f7a1eec41388670ff2068c29b8fb301163b7c8cdcf8722ab0c3c8e44817902e45540c99155102e38b41948f8700b638b48cd8fb31e1e01dc30a881724061ef4413888b0c76179c8d1c7471f6145363b4914ca337455440b91a3102e455471680770c5a01c439e81c11f623e1c2f3861700b6466a8aacf4f102e45547c38e2d00b246fc03b86170f7a1eec413886711161fe431d91750bce3ecc39e8fb0a2ab481440bc817031e4552908c03122de3d828aace2d22923e1c02d80770c2e3e8478792030f76219c3fc808b22aa3eca907cf6f0ade469609e84f8a29b09ac8a648179c5a3e8403b8f931e9e01648a48f870c2e469418890ff232203fc3f88fad117e1ed440b808706a245c41e9826b058548262949208a41b008c0ae520b827615ba8aac7bd104e222c87a45138a26455287ac0770c76179c39c8fb0866f01bc0f0833721e9482618a92091dbf185476f51958a16100e1f88402a31b076410950ff83b2185c87f4295a31a06bc06c8294a31f04040424ec580de078419b8ec4a31b03fc7c98e2d00ee00748c6918f23293b7e44588bb1dbd481e03b844703c2433c194830f240e3d3c904c8270f7a1f748bc52079176222c03b830f06563ecc30a8ede86530784194520583c20d648675203805a021a8f9c05b23e607847c3520183c20cac86751f380b601647c38f4f06530ca486751ef80da10c28dbc62f236d457e328856ea29301cc87150978c06193c3b4867c9f5745243de407780ee10cc7d58623212e457c7d587491f621d0c7d986cd23e618740308529063a1c6445d88270fba478478791ef033e38b28f7cfab0c4601dc219843d23dd471e29991c6a12f425c7a751ff80da44f28fec0710a6e10ba8f9cfab0c4601dc21991f31f0d21de32486a70b9622644608876a3f3160c28d515f9f56188c03b843322be47de033842ca2bf47dc7c38fa100ee10cc7d58e2d00b608a48fc801500e23d3c18891fd1f661874294843d238a457c7d28fb11e1e17fc28a841ca3fb47e401080151c5a3eac31180770866351c6a1843d1f4a17fc20e841b0b0647f429685330e3e15bc23285e0a3fb3eac03b843323d547ee219842ca38b08a402d861d238947e603b843322323eaa8fbcfab0c4601dc8fac43323e701cc21647d38b221f4a8f8c61f0c8947be8f68fa49123230444851ed8bfe19127afc5f30a16))) (q (q (ReplayFast.packedGroup 6 0x17dc8bc82e3107e1ea40f851798a0e100a009c013202909b613681f8a27f17fc03b50f58bee3f8c86184028333213c76581ff1f6207f2066c60d03fd004e0668efb03363d1c0cc8fed00ca004c219913f025a43d404c903f008600fc7dd8eb903ae026c8e488ad02fa0d647bf903100ba0b8c90b513fa08a004c21981991fda110421a904b207e18948f650f5808a115c04c50e18c1a07f2009c1991fda4534826806503363d1c0098eb9007e047c04c844d08a6114481f904b208a184c35f85e9237e2192009c1991fda4724187806503363d1c0668efb013600cc870812d08a222b404c8523008a010c0be903f1f763dfc1f881d700ba04d40098168a1c306647f6914d209a066c7a380cd1df64114253810321ea1134229903f2096219423c86bf227d066609481989f5f098c0fe41998332412c2dec067239d06667d780cd0332089c7dd804300ce026422691788333185c7d780cd1df6017c0cd8f4721c23eec021819920620a4481f860d03fa098c75c809b006606547bf81350b7906660668efb03363d1c7d790e11f76010c30b805f03b21fbc82785090bce0a4431d903f1106183445481fd03fe098c16e8eb90dd2026c01985c90f3e04d40cc8f7ea1c300e42f590e11eda070c818824f2361438630b9125110618ea7d7d0e1208a04b42198faf209610ec81f8067008a02627d7d0e1208a04b421980cd1df6017c0ec819b1e8e3ebc81f80670c4602643228043007e17f47dd8eb9209e0bac04d921b242f00ec1f88135116a47a27d7d0e1208a04b40338faea1c310cc220904b0fd7019c88c40cda42e033408a80631bde37ac3f58fbb00864864825822b1fda087414b85cd21c207f40ff82cf04c209741c783c901f1486622980cd022a018c04c80431f76068481887eb8462088c8258edf1fd9043e3e887ea819b0454031819b1e8e043c8258faf207e00ec06680431f7617dc0d0903105c607c43f587d123d2486a066c11500c6026421980cc9f5f011422c8098821f043c0cd8f47052240fc0318115008a3b062268098819b045403180cd2096114c04c40cd819a043e3088617043a3fb2066c0cd021e3ebc822410f822a018c90e40cd807e04540318099019a113481f40cd819a3eec031803f022a02642199221243e411490c8ec1021e3fb4308821c819b018c01f8115013210cc910921f208a028413180cd03fa1734204821d207e3b047f65221814200fc08a92211f76098c06452218462485a90fc11500c600fc90ec4510131043e01e85eb0c72220c869912521023f8c236824f021d486e0ca8f7ea433018c35f904d202a0a748dd51378fce07c2760c617243244dc760521991062204869908d10ca3d1c0cf81912062464c7bf4faf9d723ebc89bc6bf209a40541f79136a2f340fc90c8efb00be185c0d0903122f20a441888f4703223dfa90cc22b242f068481852158c2e08b410844a580b608b4901449f893e155c25251a78076469a879c2a50c5643ca45bc2a5116d3ebe7d788d0a42704d40b252098d9a461c38c88631075481e35f8f98a3fb0b3c18151f385ae3e4a8f2d0b50c7d477e4418634a3b71c0437f841e8a2b145420f51c58baa19f2051c657014609328dfd0b50c694676236919ca36f11dc7ed51b59fb644fe89f84daa367141c2a151a78a0e0ffa8d1d0ab0e6d467627d841ea33717943608634a32701847875191a3ca21928bec57f0a3145ee2c0849aa2f317a4109415382a605028b8c5e70c75234601b88d0a2d317cc20151678a523e728b2c04522c317fc20d515d8076461a7d6c5071f5923064608f8ea2af160c28c85650939453603288bea27f214c41c463f8c7e16e431e511d80ca02622dec1d906223c3c11582130fe616f43cf50fb8a2a4242878c067085543be0339112a19f066c28d50a58b52071284dc4670155004e8ad8012a0a30f1c8524fb388f242027d7d0b51d813eb676085e90076220c86984029e9341b40dc4ec18bd218e2468c4791fb5231e0749167042123067ca822b1f0122fe14c88b78c563b2a45ac7d1002522b6318842e81bf037c3cf48a5887a22b244ec61722d1226e02d9164911f1d4476047d58c2e1f52446c05b113521fe115919090670e74419487d83c243ea43dc75d20a121e618991c490e301848da41c383ae070a437c7511e91219e0e890f082b7160c0ad41b5834e06d20ddc1a7037507ce0eb81f283db075c0f641f183ae07c21fec3f107f90ffe1f883fe880b0fc420241bd834e06f20dcc1a7037106de0d381b6842b076410a420d83b20832108c1d90421083e0ec820e8eff1d4c3bf477b8ea61dea3b2c7510ec91d9e3a887668efb1d4c3be486588764472411c87110452126438886e904f21c4424481f904e207a3dec8270f791e8e43387a28f4b219c3d2485b90ce216a3edc8670fb51936452864c908f229442347c9914a1f22430c8c710c11ff646387fc86df231c1b74845918e2112420c8d11081204e468881290c7227445b4853916a214a231c8c108c51f0646087c08f3722fc3cd464d911e1932430c88d0c9917e643f85f88b9721f42e5485f90f6172a421c8790b95154643285509083217c2a8482390c615423fec8610aa1118e42084628f47210c231436f90460dba11fc7fd047d004e3d180128f371e6c00947a58f4a004a7d2c62908513e860ef91569f27) (ReplayFast.packedGroup 6 0x48e603680131cf203dc218827f0c6248e291bc04922da222491b523f850a4852280c0131cf200bc0188fbb207e183480a82630a0148f6224922ea47348547f65237a09a000c82586130172098c0fe85e30c75000e001901488ab17fc22a922ea463013c87d522f809601da773cee7207d48b60889152a457148c21851958f6a02028b1c601227f0bec0ff50f585ca43d26f6c013010239e26f4c07122310b7e2fb9080813f186c0158101013d000e05c800305be37a46f691098bfe490287ac5f503e137b68228eb9002639e481f849f087248aa16fc0131cf20b7c6f6903f0bfe188c45e4ded802639e40018eb9005637b405c91d51bd2004c73c80031d7200ac8c3904f1dbf17f49204de99bd23eec76f8433002639e40018eb9005637b405c8107010a1edc86990f5089640fa87ac5f71f6537a631186010c8a37a476fc44f208937a66f4903f248a004c73c80031d7200ac6f680b9020e11e404287b721a642042f98745209d37a6300862323a122f622a864488eb0564183429388ca1962133c2cf0679049e08d82bc8007004c73c8003005200bc8848fba8007000c6f680b9209a004c73c82931fda186c09387b5010e10cc311830d0c8a3bec30082851f7611d41084127a09a186c6f490310006049c6f680b9211a489c1088f7f04fe0a1415e8efb04c6099c03488bc852737a481880031bda02e40098e790c4a3b7c04387b90f3a113c8e482930c8a0c3c7dd85fd069e0b948274edf8c4a10cc14986451f76178c2fe91c9209e0c3c17281f1103320641a74ded802639e402d80571fda3b7c77d42dfa48610f416f4de9833a3d1c001812707d20b0c91b82631f76093c0098e79005a02e409a8749209e17d428482eb1fc6043e087814a96ab10cc87a4475802639e401787f922da021c2198011887a40fc025913e8007411405c904d002639e400884751fda189476f8efb00ae0414253826d01121edc3da90d30f8601cc771827f01d2000c3a2904f230e1fd681f87c78bfe474223ac0b9209a004c73c805b0c3611d477d8105094e0a1410887f50ff21f1c8b680e90006020223ad04d0c36004c73c805b206202e408980a104da11d4036844b207e00c4043889b0f6a09fc84680f3244e06fc7bf447588ea06fc034913c88eb080c8188f7f067e0ae61888b5484db004c2218e7880230fa482284751bde37ac008826704da3fb4312922c84db004c73c904508ea00441318fbb005e093c05c805b010e004c73c802f0f6e44947f185f50e92413a008c01104da140491782b91fd914060098e79005200bc0fe8fba84db11d400880b9209a004c73c8def1bd617343008fbb005e48b41368fec88eb004c73c843924860b7e2ff903e8023004c73c8011247a3eec01782b924623fb215cc0b9209a004c73c826d80b6186c10f8efb02260ae413f91630421087e30d805b020a027e1428085013b44a41084011872202e40098e79002a00a40258049008e40fc7dd8f470bee188c0088fed00b648fc04340118bee075c1f880131cf237a46f68edf1dc6213c7a78efb04fe0c3c7bf8057020a04d404387b70f6a434c892879f00f60044840840303e2027c04e81690b3206c423a850105be209205cd04d002639e46f78deb01720054014826d2096491c8ca8eb900960124023903f1f763d1c112822f0bee3fb480a90310c4a3b7c10f8efb07c6099c02b9239208a0414041923f8f6e434c8bc5239824e0b0a91ad03f002610f473c5195a02a09b48258029002a004c73c91951fda08947dd8051009a40fc91a8f46a46f065c7bf5235802639e43119235020e04048228efb089e0c3291ac0131cf2016c04187b721a6446c8228479234d46560098e791dbe3b8c77d827f00ae026c08080830f6a1f0c91c426d805200540098e7904663eec028804d009240fc7a38eb90bd2004c73c843f04663eec80a8235206208b47f68def1bd648d43188efb043e015c080826105ee020c0fd87b70c16434c8ca904e817341340098e791bde37ac1368eb9017248dc7dd9247209608b411a8fed206248fc80a5247a46e3eec922c601248710cc920c6230c8948de0098e79086608cc112904b1fda01cc88c40b9802639e40158def1bd648dc77d80570202020c3db87b50f821f0c05c904b045a08d41198fed206240547dd923f80e618c410f923d84c20bdc0fc40b9802639e4080809b00ae02e47dd82251fda01cc771827f247303a4253911b208902e631180131cf200ac30081fd049e02e42369239207e11e4822923b889e191291cc44b083548de0098e79246a412c80a8edf1fda08a43a59030a46b01b40098e79045a3fb480a82971d9948ce0ff81fd05ee09741c7426d802639e46f78deb04da3eec1198225045e412c7f69015206218949198267245948ce0098e7904da3eec1128fed202a08cc825822f206248c691783e302460b0a917c6251bde37ac916c073043d09b60098e79245e40c41368fed045a48b2917c0131cf208d4916d01520964426131921684db37bc6f5901504da098c0fe8ea30b9a173c177821f2212007410d824d064e0e3a136c2f704d948ae23c8b6ca45300ec17181f0a44f0184188918ca44b182c0ff5223859e0f1c19e52218aa614e290fc5cd085948761d2909ea437056483c521982e2050290bc60103f9004602e87c300f6004407351ed807a)) (q (ReplayFast.packedGroup 6 0x41480a9045091e033c13185008caf195c06fc0b91fda004c73c8efb00ae1ed4846889b2096185c3fa918d23ea037c818489b8f7221640408eb90022013c001861f0bfe1154822826d0896107427d912108511fd68b6888901723fb40098e790c2e111c31d40818022013c05c8fed1df6004c73c87f5209608b430b808121f6413c2f38447223d020605c8fed002639e43fa904b0c2e3bec11684330c7a1ed48468057231a037c040903083db175c8ee40df81723fb40088311031e3dfa040c19d002302e47f680131cf23bec02b8f47005a47ec8188229002203fc04087b701be434c7bf81ed0b72185c82580711dce0d4e016843d22f107b677d80131cf2015c05c8fed1e8e00b48fd90310452004407f80810f6e434c80a8353207e04bc822843923da45e48d38fbb0bc611e40f68eb9009207f21a9c35320961fd62ff80030c3e47421a9c0b91fda47ec81880131cf23bec02b8f47005a08a400880ff010240543dc879d0f6e44947b68fbb0fea40fc028860d025e411444d835305ba07b4100489b802240540918efb1e8e47ec81880b91fda004c73c82290022015c01680ff01021ed4846918d0f6e44947b68fbb0fea40fc1a3860d00a21f3c3e08eb9013602dc8ce814c8feb004480a87f5025e41123fad1fb2062004c73c8f47005a02e47f682291df6015c00880ff01021edc869901511a2048c75c40df8f6a01ec84687b703b2489c18881350b8a083406f9212802300441f7901483db004c73c8f47005a02e47f691fb206208a477d8057020a02043db87c1049e098c75c809b0169004600885b91e8e004c73c91fb206202e47f68229005a3bec02b90151bda021c44d87b704fe1f0489282bf049e07b43fa8fbaa46720a41ed41ed85c607b26f6c0110bc6000c219923923e2412a008cf47002639e48fd903101723fb4114802d1df6015c008904b1bda111c0434ded81723fb4008904b202a3d1c0098e7923f640c40168efb00ae1edc3da87c1224a42347b692151f7609fc15f824f0feb098c75c809b020202d2008c7f5208a40547a380131cf247ec81880b91fda08a40168efb00221ed484682c104fe48ca008c0131cf2015c6f68087020210cc0088eb8a46702e47f680131cf208a477d8057041a0c447bf844f1bd11fd60098e79088647ec81880b91fda004c73c82291e8e00b477d8057020a02043db92332096000c30f90d322f21fd2919c0131cf23d1c01680b91fda47ec81882291df6015c08280810f6a423490a901504fe0b028fdcf470e96412c05c8fed002639e422384a5005a1edc86987d9207e47d43a5904b01723fb40098e79088e12948b688890c2e08b431d51f58bc617ac2f38fbb249a413a8ccc60d248d465e0269162a09b18340288198817302e480a4def8a6a10c232bc013011239e2198c60d00a2107a192c82b07b102e619280b8864f195c126432580060a64315881d00060a643158ecb002a086c0098e791bde37ac198904b046a08cc8188fbb064e0c949194331802639e40018def1bd61d2c818822f1f7607f40ff826104ba0b3c1c783cb0d6902e600180b9209601cc8d040b9800618ac77d80b923ea004c73c80570c7a3ae419885019f760f8e01780868663004c73c8263009207f43068e95207d02e600182990c5637bc6f580b91f763b2c10d80150d6a1acc1e585cf0cae07f40ff8261226502e6001862b00e647ec0018299002639e431585eb005e1edc89281f105ba02e481890f5209e01cc3dc8859000610c435986b50a46176c2e7854309f61e2c38440b98f6e44940098e79005e070c1278003053218ac6f78deb04360c9c19286b30576195c1f1838e8007000c92185011d7202e40098e79111245b400680131cf202e42808eb924864912001d04d0172490c001904b06623eec2f5918f8c2618ea88fd1970c79049e14b81268c7b00ac02b918e866348dc8b6888924864134001904b0c2602e431e91991efe004c73c904d01720cc47f6805b2486140475c809f1df648dc3da908d202a000c825921504fe1afc822811b223d0cc691b91991efe000c825904d00de493c35f83312089493e91b916d1112490c82680032096184c05c863c81f7046407d5237a486140475c80b9002639e491b800d801a022291bd243002639e42808eb9005602e40435199a486004c73c85011d7200ac05c8059010e490c82680032096184c05c916d1112466482286bf0c7946663da908d23323eec0098e7900b248dc198524d80a24922198d24d207e1124198524d8f6e434c92180131cf2140475c802b0006412c2f49179230e3d1c827924b809a0c0491243318f722164306805106621072924c2fd03fd0cc627d92430662150a923c05108394916015916ea333000c82585eb002639e402c92430a023ae4015904d0c2602e48cc52438006412c91cc013088e39e291bc003209641340098e7900e601b47f6923f1df51406001904b002639e42238500821f043c0f84501a02a004c73c850100ae3bec02d8fed00aa0a5c8dd45018006412c91b8fbb0bd6140482686130172004c8cc8e78a3af04448eb52378a0202e40098e7924723bec02b8087246e405291cc04903be1404001904b0172004c73c80a100da009c0998111227a06bc92180870f6a423403d92390a4606040b38f7ea487004c73c805900b63dfc7f6818121c5) (q (ReplayFast.packedGroup 6 0x3ec9469293035606b40135293808a010c0208d7f1a6e341411891eca51b10ec94a9298a367116c6c391b3035606b4013923b83be078469b8d59044e23b28d9c45b1b0e332c2b18569252635641108d970652348429c91b3086622b28d9c529251a46cc0d08c9ea36748ec0d581ad046634dc895804d1afe34141a990bb23654a3691d928d25214a66219843b088235fc6c192978c0a2292949d293088e10ec64f9295808a35fa949d2930c2e48ec665863b251b00a4441888921a645b4946800d193d4a4e113822d1a6e010c64f52918c2a18ea946c045008235fc4328d04a47717a42f58d7f00a234da8ecc1f504e5473e028804f1a6e3db468245df835606b42ef48a5891a106a22dc1ab035a116c4528026929b08bc04348bd8452021a452c8a5239e327a452c1df1a6e07846ac822511d91bb60d581ad23b1116e07d845b0bf6188c91d445b917a35fc22d8c9f087a00a400d80fb0bf6332c6c1906108f2188c4a6864f0bc219f4365875f0dda364c2f988a4929b35fc1f885fb0ab60e142b48d8f0e8a1cfc6c985170db2365c2f98505230e1b342f08619129a20d4323908288b703ec45e8d7f00823414665855b0ad2141c28c845b1b06418423c8a9e88b717ec22d9240917b03ec665838906ee014402282731a6e327c45e928ca51f0c4c5a5528d8896011464f804f00a234dc2ad8569251a123424586830df2146a946c0291b06041c22180890f6e44943a2874b1b2643d46bd48bd8ac615a411782251af635641108f4f0a72112c88940fb87120ddc13c88bd1b16332c9468d7f008a327c07d8433088e4a3a07dc045193e014469b82530052158c2b480fb046608bc1128d871af635641108f4f1b2e14e46908529146503ee07d81eea51b332c6c588bd0ada156c2b483f708fe128c94682531a6e013468285190a0e2a7a947d1191b0d4a362ad856d07ee128c6658d8b08fe0ddc1c4827914594a2e21980889a7f34fc0288045192d34fe65380431a7d24be02c91e0917b0ddc1c482790ada06ac2ad81ad1b16332c9458d3704a624bc25084a3004e07846ac85d90ba6247c11388bd1b0d24be69b8253035606b4497847b08fe360c6bf802703c2174c6ac841b08ae327c112891ea51706ac0d681df004d4a261d983d8925f06ac0d6892f004d4a1e07f90b2a09b18c4039904ca50b0bf40fd52838c0a180c28b52818b4e1cb40c485388e0b1d7432a856e830f06040c380268deb1bd438285e0a0ff08e406e907ea4ff11743118430a0ff0efc351907e84b715942af853884af096c1b2825690471d44411527da0ce493a7c5ce311f6a08b47c542af8c661d32155c2af06fa0aaa411c8230ecd49b639a926ca4f7198c92e5279896e497293bd0590ef549d64038286a4e708e4419527183d20bb2937c69924d549b60be833ca4d70f042cf877ca15f132c857480f8c0e07f2146c28d101e12ba8c4c5d7231149a62be8766a4cf1b4c27c510581aa4412406c80d0519499630381fa901b1f944065263900e0a32930c23904b121be2be886ea4bf1184241525d876a1a5c92dc59b215d168e2d18788a4b3196c3b85257842e454292ac3b50ef543461a690d0a3a3166c8e8525387361b8c3b240bb818202ea928c241056a0f3c156524f8b3a0f048e8524d869a0f5a923c013067d491634c877c817702ec0135243859e0c1a465c55f0941208e41188caa473057c19f523787ae48d64628766a44f1a5c85752138aca1282240c4610901480e0ac851aa3f7182420d51f58c56086a8eec4f1028147561128fc2a3a31a5c3be51a384e6467630381fea2d3228c3635163840a0c8288fc461095d43ee0358026a1e71a6485750ef818a09e2857d0af0ef941ee87384aea09f189c8d1504b87821dec822d069037540fe31684288f671ecc25450318d461df280ac77d0f6612ba7f6c4ed0a2d3eee389877a901f203c4284f7f8c5a47da7a3c70b0ef5209e41388ca9e1f182c0fd4efb88d615ba773c15f0e160cf275cc60103f539e6038842a9bdb141c01d90bd080522de300804303f9226e22990ee901343d417288188fff17f42ff903c8feb00f487a90c3230d195e034907a8a1713ac412450180d643ca07dc7ed22da003600680868023185c02d9215231a0b1c1db85008007000c00880fb053a405207dc01101f64052280c36f10120a32200c06d21ed037e01891d5230d02e6016920308021f62040c50b22d1004e03588b68023004c73c80b91fda0044040822501be01347dd40818022067404044558c2e3d82040c657206211540098e791df6015c040903f0062140404287b5211a1edc86980b91fda1fd47bf831110e20834840827f202a0b04091812f1d7211e482247f5831e004232bc3d3206211540098e791df6015c040903f0062140404287b90f3a004405c8fed031e3dfc18883508a033bec0098e79020a41142db80131cf23bec0829045002203fc22a8081207e00c405c8fed00ae021c3da908d033a063c8188f7f1e1e412c22784e888ab48d4040c011009e037c04042838bd600bc30b80570f6e1ed4892908d038607c490a918d058e0e64140828304db05ac3ff825881bf004405c8fed002639e41128229045a3eec8189163209502060408eb91df6004c73c80df20961154822810504da195a06fc0df01023ae40098e791df6015c223865701fe) (ReplayFast.packedGroup 6 0xfa62288cb28573043c6dc85e90c66077c03b8433035606b401887e9004e4a7402a80b91a26021c3db90d3080646ac27d8f6b1bc904963059248821f024c6e4844900ef049403b88e481cf17d4175810e80ef04943e082b91b72049400a80931b92039c21c8cb3005e00ac6a68cdd0c1a01da073c12507d20ae46dc80931b92039c07f81011b623372073ca93057236e4073929d0f8f188c3e340e7952604946b682b91b7201540498dc9102e36c466e809b1b16039c8ca4d8b835225d4072898a952701cc09248e580da33d240bc0931b9204bc6c542b99b16049415c83e980ce32ca15cc125057201cc6b642b9824a0fa415c87c180e234b21f4c0931b9204bc1f442b982be1f04101837f070a369c19c822905711f0621c843d196510e603381258872374c4728db90876049466e87c1216633d4549881719652a4e6f088e51b72156c2b480410a32344c2838a929bc31f0485981ab035a43dc6f0802691cb06ac0d688e5004e37ac87b8de199ea07846b6838906fe3784158828511e537ae3e090b291cb049466e87c10872374c0228cb3216633d422388178202258a3e0c8e5024b024c6e481250872374c0498dc91b6236e440b8029007e01240238cb31a9a344c11987d9012637246d88db9107e1ea43e08da71b160fa61f4910c902f10e46e980931b9243dc6f086131b6236e42f481ab035a1bb406487e9004e0c341278d6d03be33d46a6805f050a00f411388169b63012c247914099df0e241bb81ad0196033c024827496af42cc67a48e581f6231e049812f1b911f062fb81ad1fc648a41278d13008e032221cc0932236372215ec2b1057904a6090803f0131024e21c809319ba012c094844d0507019c376842c825332cc22184390126337402587e91ada32cc46387c119ea015c08281291a9a00bc64181a5010a087c1418de11ba618a43e347e9835606b40f08073004d10e60948d4d1b7217dc01e84b30ab615b424d87c119ea024c66e81ad11ca03fc5ab8cb30872015c46380850fd21edc12790d301a2011c1a98d1296af0e241bb81ad007e047c13a80d0918f04a44638d4c91cb12cc2ad856d093636e43e08cf5025235340498cdd04164504127803f1966041421c80570fd2231e1128233045e35b46e98b571b4d1fa62fb803d0fd23f8a3e0c1291a9a024c66e84b30ada156c0d681a91b16044c105824f00da1f040798db9093609fc14e8297007a17dc8a08de11ada00fc30d8cb3044a016c40bc8171fc51f0e14e80f88f83024c66e804b1b16044c0948d4d035606b40d4806d01e6009c376829d052e37846b687c71ba6089c35f8926841715b42ad81ad019e0324025849a8253024c66e8049035a362c13181230191024e0498cf51b1601b40498cf5035a06a408c80f481fb0a5c07e40b7844a0212049c4b30ada156c05684a1035606b408180b71966082c6b687c1094e378431480670f8610b407d8db908a611e46e98093004e04a4472409380864a8404947c380ce01146d8844d0ba6106a3e0cd8b016e32cc081812912cd082e05b8cb3020612cc2b6855b015a12840f080651b6203ec6dc914d08f23784253812913a502de056820b016e16e6039800c816f082c0158103013612cc2b6855b015a12844638da70f86378425385b90f8233bc6f582351ba63d3c6dc8479016d3d3e22588749bd712cc2b6855b015a12840d581ad16ee11e46dc8073225533be6a6822f14291f0e3e1820a96af3d3c31285630ad201cc67748c7a526082a3e1c299253116e63e28057094e03a413f9298841735b41058229253a1d2c6d3420b888618f4894809b0206015c6b688c71bc216e4696802b096615b42ad80ad09420dfc1c2863d0f6e1ed48b690d301ce2224314820b231a45ac30e8dd300061d0c19c87c716ae11e46dc420b896615b42ad80ad09420c44105831d1b4e000c3a18dd311a236e43e18d4d0bd618ea3e1c55b0ad2014430683310b8b49240ff82fb0a3516e66b6802b00ae1f0c221863d0f6e1ed486985b9211a463418785c48b7316e430b861d1ba637ac7c3844b1f6636e22e2c057035606a4038818d0a6e000c04585c4918f0a1430d84a7118d1f0e6b682290b8b065c6d3420d8866020a073c1d90f864234108820d01ce17140b0879aa54710e48e09080a543089c6a6529f8b3e06ea94ecd6d045a374a94dc5e5045a18e207ec1ad035201ac07e529980e63b3294ac2551007200c41652938ac615a4946c0730c620ca4677c43119ab088429c4cc399863354080810319553356643810519a9330e6458cc3020e33ba91dc1a903a9473e6ac822d1b0d42268369088a367008430f8d92a21b06a488648b5916a052a8cbc5fb0c8922960068ccb00da33a40808067193d115e302804508ae2292847c35902fa1cb419e4db1835606b402280268127024c4ab40819b7a345c6d58081250a37c268bcd511b56465c68b4d938bf60e142b4864f0bc21d243a186d8998f137c8594817a11e0842367c02f0056331a21bc437087e11146d84437995610dc653445b8c9e44ba006c0fb1996116c6c391b31af648ec64f802b046a111c00687b722da434c8928889239e35fc2f4918708aa3d849488d931ab218443098d970c061b3c0f088171b1d473e0d581ad2256473c69b80270bd6078431d86171ab148ee22d8d872476116c6c391b31af6))))) (q (q (q (ReplayFast.packedGroup 6 0x6941bf806d07120a9c00a808100ee064c19682c91ab10cb622492968593363c367800d00aa229414187f922da021415ecd87087e35fa141c61b04220a1467441a586fe0034036838900e60a9c02a808100ee049c0c980fd1b1e35fc6ac8ce91b0e332c21f809e81fb112407e41938c9e18a4359412786fe0034036838900e60a9c038808100ee35646748d87199634846c1802b088a087c31e8d8f0f6a193c314908d22ea365c3c086b0821f43943b340fd891a21d2040c077010203f408791cf024e046c2dc41279b0e08cc69b410f821e327a07ec10f01fa046c64f874b001a01cc6ac82291af5046e024811a81fb043c64f8d37045e1d2c6bd40839ab234dc1128c9e810301dc04181930102043c164408181fa02043448193011201340d2874b024d06962fd826503f606942ea86fb0cfd06962fd826503f6022400a81e700920e241bf91970df61a0c83084df198e0af207ec193021e1d0c407873b0112013409340818326043c04082c90c3e193c2fd8377070a077c0448265009a07ec33f8d930dea0c1a040c19301fa17ec6b887c11bea0894114808904ca079c6d58d17005207ec6de928505ba10f46f880810d9a205a0c9c625032601cc8e141938ac618942b48073239210c40be853881fb1d2c07e8625057210cc0878193192601bc19b91a1109e32fc65b830f0c320694291844b0fd2329c01492090e8a32ea0d2c6250861064e07e91c902be0dfc1c2873f067903f6087819301fa068c6498c9b0ac60dfc1c285690e8614e41a18cbf063a14a453a40fd821e064c6498c9b0ac60dfc1c2856906a6203c3a18539068632fc30e831d0a52305c07e8283236632dc3c48c190d2e303a07ec10f0e8632fc014804f194e03f41964193821e06940c9880f06a70134044432d8e92482465d41a5821e06940f382c98e96203a0f3c051011106960878c8f194e03f40d28749101e022400a873b1946326c0d5837f070a06a419d8cbf031a0c4c30e85231171069607e810f191e141c01d83f1193607642fd8cbb0be6461c41a883b1156049c3a18cbf0c3a1b347af86e521060bac3af864709fa325a093c10f06ee0e14407830704ca3ae207ec4330161020e03b810f035606a4041812703ce181c0448265009a4a1400a802900a207ec16e80fd034a34fc6578c8f197617a421d91790a0e20ec3e88859115647a47af8c930d9a32fc1969121031906960d282c9032e34a2164c22d032e34720d2c1a51a1e376c6da85f30591069611684471a0235d40d28d6081fb03f403b41a5834a46aa164c353034b43648f44127821e11cc07ed2930107043c04180fd05921f6207ecca307d232ba041c10f0872079c303808904ca01340248015005201440fd80fd024e020c69f8c8f034a32ba041c83d00ae209466c8db51a1e10f408080830f7a20fc8d3846d086e1a0a412c057088e08d46838ccf1b36219408091c0886f0ddc1c28769060d03f621c8015117e00a407e8436887310e46578c9b0456328a21bc437118e20946cf82351b89231e6d582351bad209641e84a7104920f6678823519d520962b6855b093a015c4128cd91b6a11e454e4825998608d46678d9b08f217a49514437998600a46558d3f1916321c65b8479094e32bc35f84372369203e4078c971936088c65147c19ae208946a844738f8211cc6574817907a3d7a27ec2650cfd10e621c84fc901f203c11782291a65203e6ae82251a751f666d182331a750b2611a82c88f831f046b482251a911f0611682331a6513f66d1822d1ab911ce64d8227192d10e611a82291ad10fa61188235192d0b26657822f1a910ae631291968237181c13781fc821f06540cd811b021d0a0e0d581ad128e009a08dc11b08a60a0a128c11d011a00320d8c0670131046e04a80b0821f06840878043023606c46d18d49044635a20d8c1b1046208ac69941b19a76089c6ae411b8086011408d81b11a4a341c00a803f001a01146cd80290fb220d403d8ecd2392438c14b830f0a4633ac0d9c05d23c106c600a804300ea08c467e8d3f034b17a421d8ded0a46438a08dc377070a0c0c6878da31a920b8c6da8d0f0ab615a428c850714bd043e0d081ab035a046c6d18d8701f63524111810f1ad1046e0d0811b034a35641158d7a834b06ac0d6810e823706840d581ad01f6046c1188227021e357208dc1ab035a34ec1158d33021f0784032802681f7010c04440b18bf64902049c1ab035a1774013408984ca203a03bc0931b9201dc1f4810f1b720ae46a6803d00ee10cc0498dc9089e374c1198439010e10e40448d13057235340498dc900ee113c6e98233021e36e42fb803d03ae0fc42198c83035606940d487b721a64494201908103e2070c27d857909fa0b741cc815d235e005466e80fb04a202cc23980b10f3e0b2408d8cf5118e25540d8818f1a5906c60d881b31049046e08d90b28873022468980931b92015402d80571ada33d43f490b3008e046c07d4089857235340498dc900ee113c6e98233021e36e42fb803d086645e405c883f00aa015c3de8cf5250e022215cc10f1b7201dc21980931b920ae400a80290092010c02680fb1966344c2278dd310ca10e441f87bd094a020c6b680571d9a0a5c67a44398572010c65980150092337407f810116ad0ae60498dc900ee0ae42278dd2857301dc0498dc90572) (ReplayFast.packedGroup 6 0x19845d6455f98b620cc5d943359b4e157c1d2860f0ada19e4339865b072e1d6419a86410e4612442b18fb11ada0f6c41590750ec61b6c3a6456d8cf219cc2b6460f8c1e0e5c43d82411a0a1d6419a86410e4612442b18fb11ada0f6c41590750e9a1b6c38087650af62ae219ac3cf0eb2319c2488739074a0f3c3ac8d9f066a0e140ef830498cf158c6cf487b848234141d2856d879e1d640d48d2921420cd22afcda70abe15b42e686050bf621ea62bc76711633404466487b8b16139c69d456d9b4e157c33e85d50ca207542c58241079e1d640d485a91a523ec439c873f09ce34ec6de8513061209946c3455f9b4e09041d283970abe07dc13d86ff060a0c241678d9b1ada0f6c414882b20da41d46dc858b0ada16640dc816314ed162e39288b08adb31e466e8c568abf369c1d2855f0ad20e142ad85630ada21ec2488739060a077c19a455f8eb20f3c12083a5072e3ec483290a105a235c46b683db105220ac83690751b72157c19a84910b161694633455f84820e942ea86590aca155c2af84690922139c39f87250e7234ec6c5841f019632dc28d4d71879e34a43918725066a19642348d8b004e03c46d54c67837606e46b880db02c6319a6dec4e71a76362c20f4db9965a33745884db585a2009a307c1f70c861bfc3074db1a2d220b26d5c5a902e607126d3c6ab0d5a0f3c3ac8781074a369c3a286431b3e15a41c286d9224e0c126d3d23b1b3e368e37f874c9b3f0e9483290a105a617826cdc047079e16a48a1818f0389364e2c1840719ca145a406cf5b077a20326c7c57d1545362e00a84308f5f1ebc4174d87855235841564d7f86be298a126c46508ce09326bac04b08b935c660880db15fd35b61d983af15fd35a602492169ac301ac4274d5d85a60e3a6a8c0d90375353665d830a9a930e3c85082450bc134fe025841e9a77117403384309a67101c24d4d2d81b616740dd42ef85de0e3a694c5a907a21e225c3cb87167e15ec33087669a4b1ab42f04d21816612e492f4d1d848a0a4a68bc3af0f95344e2cc81ba9a1f0ecc0dd4d07898a1b12682c6ab052520ce1cb886f106623341b48d018f620f6a67ec3c9071d33d6122865899e301247d74ceb82c633a62cc81b899cb159424d4cdd8cbe49a266cc407199f056428e4ccb859e05d419e460f8812183a663c4070a3932fe2f0872b04320cea65dc38304f532de178827a8dbb1b748e64cb384ee09ec12082c08e571c8439585e0994f0efc87947d38ea61f4a196c4470659328e30b929a917b016c45e4c9b8876464264bc3bf24890af630982bc9927179c9484c8f879649b2645c59b20fd321e2cf904a88ab08ac22a44a5888e1292641c05b247d1d5601d91788c9b1d5432648618eaa218211fc1db047d118e1f984628f470fcc3d148a58b3e229241ec3bb107904a6033812885bf00f416f4c198c164a123ffc5fb0ffd305e2bd9252981f10f48d54b578c5237ba549c60103fd251e3e58fe08593182416448e580a24382470c45922c922b603988ac918f01447d048bb878241b483388ba8f4f493c3d390569177167c45281b90e16057c29c48b98aea132c2d648b58b22130491348a587821dea41ec5971f7520de1ca83d4904b167c836906703720c543bd442f8c5a14b4217480f8e02146a3ecc3c9059e05d41aa87c18e4e0cf23a4c34b07b91d0e2d483d10f120d640ba9247086d1b9604d803311691b3e2c987530b5a1f4c434868920da235406a81ba8c8f1e9c3bd463d8aa615742dcc701240514560ba83c9067113f615482ad014243ea19ac723066910de1e890a487d3121c24a856e86ff04448bb435380b64852196c5e9237e46aa094c45102510b260278514857b179441b429588b21faa05cc1ab035a02e2141c6290d5d07ee03b805504ca181c1bb838506a60c1c0fd42518b561e62108c40708b9069645d8210813f0a54108405580aa327c128828300ee0af421982c9001a45040d28499013d0b2604782bd83620a0e00a803f001906960d6826f0191027e69b8d7f007a020403b81ad01960324236824f04de34dc2fb908121863f8a02ac2bd00ee0154221843d1b060cb46bf4055859201b4674837f057a1fa41c482a71ab2016c02a8623010201dc0d28ccb013e0fa20d2c2c906fe0af43f4838900da0a9c6ac805b00aa188c03b8081034a021c3da908d05060fa68d68d8e85930af43f48d5900b601540408077035606b40068027034a474c0ef8d7f1a6e17dc21e80870f6e434c89282df1fc611b416442bd802a00340258d7f087a005400680471a0a012469b804b1afe0154040874b23da35ea093c1112279034633e80c70cfd015603b812700aa10cc6a282bc80ab01546c340b983be01240134055824e015400a804b008e02046bf8d0501a233a402b80b881a304440d4913c80ab049c27e80d107d21fa404085b9010a015c02a43e980ee06b407f80c907d2430c21b405580aa02122dcc0770f6e434c21b4055835606b402a805b004e339408888e081a31fa427e8127010206b40689141049e03fc2dc81c30fda45b4042805b00ae044467245b980ee06b4068826f1a6d13f609381a500ed10de23684930932360c7ed8d7e87d3020403b824f04de070c69b41a5835a0692164c24f01a106960148031005e35fc69b849904de03420c9c5e92101049e093800d00e6)) (q (ReplayFast.packedGroup 6 0x4472919c3c1253d46ce8d9804306050b7e21982de98b7199c62d5229894e1df2913c3af07a9485e30085fd0611485634480d50555480e276840721d547d6301867ea3ab421c3be51d383c6078415451c391461b0a822d26b0782167c82251c1855a0aa4035913ca36b08cc72251b3860645dc0fe41858c0e19fa0a6c18502991dfe389877e8e2f1d7438b4185839206128d7c697098a496a8d5c4ed0b06101c28b51a781b613146e49194830b28043c98acd1592422c557417f830a05fc013406f9fca01bc1535195877234b218cc3bb0b3e229418c81b89abb1d6c6ae50e3808e01241844fe5855a0a9c315884e9d3f160c7f24327814e0c9a706d0e31c1a04040828e9ea32313d42b75179872a0f6a7fbc3c91fed37c62cf83c120da419c6f851778606182c1834cfd859e33f2406c2391019229e1828607114d0936126838e821b01d4086516ba0ce22928b4c203067545961da83daa2c711dc16f514b8b06126a8a0c5a703120712406c69b101938e61188fc29c4f38e471382311c7944d62b385590a31383e0838e0e82170374085510da21a3e548ea8e4aa21b443411682331f0140562cd9014a24f224c442406380c60194153512182f2495a88dc38305e609d2886ce29044e38da43dc4f30e3e1bc443d5105866e34a287dc7411a5137d61e0859f1bea49aa73dc2cf067138367068e7b020e3baa879cca11afa08d46c450e39c1a37fc0818e48a1c335f46ad8229194143660e480f881e7018c04c801701e5433627c856ea18716641e0883d02c637d2830c3bd20c131be34d8c6e829b053454450a5807e09ca84cc065109d41fe219863a829b0f4c0a650618d32344c834926a9e9f0f3c7a7504b8b2e325a818c3cd20c93fde3968189067932fe1678d511f621d6c65f4fe1850e0db418f4fbba26a1ba27a3c3970ec9376e39a87889b17057c0dc414d9e8e05346ed81fb872a28d20a6cd8b029a1bec1af83a70eae3d1c7dd82cf1f620c142ad925903f53eee1da8a7714362b243a4882920ce47445574d8b829a1bec1af83a71e8e03fc1608fbb059e354418281df1b153eee53b8a1b149a0d2c1028ac91f7a1a648fa8ff69f67167c5004faf949a1a645644cbf859e3ec41e3875d197d3e863808159061132ee1d28cbb06053dae3c58acc9ebf1ab42484f4f8d5a1aac6cf4f47959a1e2c0a64ee780d2018c0d14ecd8b3241c2765c6750ee118be1e786ad055218bc6944ec58e0e331a43ec3d10b5247d443e8d289d731da41844de186fa09ea0a6c14d15951ebe10180d5050d0cd6344870b1a51086e2cd9030829b0d7c10d8397029a0b3c19a83b51bc11e0e1d98d2c866b053419a8a010fb22b3219ac3970f0505361cb8ddb01fe1d7c16e8335159a03fc54a84e9072e29dc56484d50f5e286a0a4c7cf029a00140a44de19bc20f6a6fad069037137861e3882920da419c6f08a010b3e37c64528ee70371378641490671bc137be2aa856509451ebe03f80ff075e0d2c3d78e5701aa37b60ca843703a937ae0f28db49b17362c0ea4831876a20c26f2d26b220a4a7a6f0c3c702ea2abc19e859b1e8d232e23f90188aa7154c465421b84360e5c6edcac91baf4174557421b84362b326c5c1a9079205d419e872b1ae31d74122838e9aa30e940fb86ff0609344e2cf8d508f5f0d2c03f83d50f5e0432418c8c3119a209641288308fe30e5c68242af8e160aba2afc1730fe1086e2af8d7104352e1e330823904a9157e10d80ff1b160b3c6478d128437441c10d83d10b522e1c07f82c10abd086e69480ff0582086a6e9c1f70dfe0c226b8c2cf191e35c4689caf5072e0f6c526882920da344a6b8c2cf0a2a05d4101843701aa29346b88a349b170e941678d8a9b9342643f14dbd82da47726dcc15f230136c61ea8daba0de06e26bfc813100e08141a58d7e9a2728046898ac09b4f0b140b54da3877a06ea6cdd0750ecd30560d582d120c92eb60788bac90df07d40aa8308904f21bc4138c149a2703641de8d129b170f2c3ac81a90a2a05d41c78437048601ac07b4d7fa2c60db41434d7187623d5c11c9275105134ce866866c9a43160c6994d05a0da48ca65bc8e50a39319e83781ba982b15f43338d2095eb0ec41d98af49143193c13a4787874a0e0c1788272866b0cd46bf8acd0f0e0b04450487d9d8a21f403584369143228410dc7270e46086c2af481d8b9a20723c3cacd14c635fc19a8786970f140443e806f03891e1e3c38781170e0b048fa855f94ee29342af8a1a970f0b3c19e833b167f18ac0378eca8abf08141a58fbc866b157c5668a631afe0cd44504783a1262aba19ac1d50e4e1c8c39c8783066a2cfc1618b86975f0e0c1ba8304975b03bc0134b87879e2e1c6c385d307060dd41238307060a01345d4c14f004d2e1e0788b8703892cfe19a8b3e970f0ab41c18375031e0c1a59fc2c30e4e1c8c39c83cf1b0e0e0c1ba88a6914334a40ea487b85a61b622afcacd14c635fc3c0855f102f190c6d1460f902e45722afcacd14c635fc3c0855f0d561ab434483351592183c43d88a10e99229e1828307009a07f2450c3970c66336459f86610d86228445390750f622e1c3b387490af6305259fcbaf17522cfc2628db10e9121ee378890b0bc120ce1d783da8c1f1f640ea455f8d120cd41cb868309ce157c8a5888f175a198416190048adb) (q (ReplayFast.packedGroup 6 0x185c31d533985f63a8a0d2c617034906d61d98393058e0f540da8828a66f1a643e9533589ae03642024f4f8766164c77e480d81ca2032438c39d0cc2043a3f6c7591e9d10162c9857724d905162fb840480f304d401c81450f9a01e484687ed10e207c2999c533207d4cc62848b4ea65f119425040b7805e02da996c26311c935a61318d68a6570bac79541f3807a07ca93bc3b50b2e49dc97852dd8b224b7492a5329844638ea2abc5650aae145a263d329139e131c4ea532989a61334622532183361472323c5910c8d43762c18516880b437420249cb89a2135c4e553078e5a4722445c50511154be60978123093d251e1c98661128d4a0e2bf9078a2bf4a0c33e875d22bd4bd6167835508e948d61cb8661246a45e2922c6fb260d0abe2a492f525f215cc4b49321265225849958973076a1be44598959072a25bc9968345248a196c1ed8829105a419c4519255055e1b22922d32d25f215cc4b4932912c249144ae834d12ad4cb697c92f50ae625a437c88b312b24ca44b0896f072a4cac4b983b507ae20a483391d112cd421e1da908723a14cae3c592f8a6531e5c97c5327a19612a2992c69709514c8e2608966a643259c260896e852719bc149531f8cea1c0c3b8531d81ca41ea762c1591d8948fe08f923e9b7b05446de4d8f8aee363a10dc3bf043513de16c84f696af01c45ab51d38712015432d837704f1004611680108d9f0f0436744fda3a613f2411c3971045043e2bb810e976f0eec5db4b5396d62d4c8618ad6977b0ed41d883af17794c6e2ff844b083932de0ac8701196e3e8298cc5910b262b826cdc3971b353e861af8fa0a433053c90c53179c9208947e053158aea284a989c5910b26163459553118c12107a6d1c0d91b454c3e00e801501914c3631885e0975312645d4530b846608947ee530984961962983c3a70ee14b7696e88d88c8f191c2d653058b22495243ccff11c923f04805887920114c0e1bd837106094c0602d889ca5ff16441da8efca5e7077c97942efa21a0bbc6c48ca1045a356a97ec3b50fa54bee8719142a5f315dc4b852f78aee2a620a9c4f102a54bd62ba896499fb06a467e4d4d818e353424f52f383c609d2611c5750ae6308a978c39722c94bbe3038684a5db196c02a521989ea48623fac43d0fe94bae2fe860106094ba62ff841ca5cf0ed44584a9f8aea15cc54f4d4d80a2353288dc3a522354b961d386f50ee14b8e2c3849a8187030c013415385a2054a90cc2d124313f3e1d983da9f4715dc2ba8aa69f130c2418383a503f935261d28d489a7f15dc2b98abc9197232c8124ba98c0a34fa020c041175139661ca8397147138ae03380430131319e05989f885ef0ecc63342ef85ee0bba713ce591f0638ac11382331c4d3e0e72c82350456389a715ce2b045a3e0a72ccf891cb2088c1178e269cb33f3c1128e589f133e8c7c482291c5d4b860df81a29a9b0e94025804f1a993f0e9708fbd1f8608d471b52e1a5c2392c1158e44a5c308b41148ff2a5bf0b440a781409cf701a40358e7a985315dc2ba8c289b6b42846da838ea5bb21242d652db918a0f72458c39711623d1a96cc593076649b62d687df03753796833906d04820ad41e38de4a387007c00a815c836b0ef40d381b4863f1bbc9364281a386235a0dad06d102605ac0da8281063d05e60bc8217067d4b4e1a692d2a25317ec8584be7872e41c25b3c353225212925adc39320e12d465f38b5b16a20d1c5b352a3802e4a8a96bc1a1221903d600b801501e93c5e78b8f2d044e3c2a96ac60b0bc14b4e0f48f8e8dab1b5416d52d1834e2802967c6030e114b36843883ca5971c0423a52c987264172963c2271cc91dfe1dd877e9a270efc6895169a1ce31ba880c5a723010a3e1e3828e98f7185c30d86c298c7305c6314c5d87260f6a62dc3970ecd2ed627a8141070e15ba3f1c62d22010b8683a8cdc858b20041b782e104a90a1e3f087e306de202c1629169050d2ece7b787088adb15b462e8bb50cc631ea2b6cbb30cbe15b25d9cc5b176542261a39088a58b41bc91352c387520e3a960c0a9256b160c25192b509414afe139864f257b181c33e52bb8046007c07b52b98e4a460295bc7270f114ad620384e88e6b1cd48c046d78dae13d416d51d5876a475227bc4f70db14ace16c838ea56341b48338de48eff165c3bf52af8df222ca7d7c39b19b931be23084b9095d2f867d78c6f17c14ab634b8bd4a5570b5419e52a987d2145a953c03f03454a960ba84369bb70f2c6ed4c7d8c461782637cc6f18f94a8e00a80f6a2830f248a052a1a0de33aa94fcceb15814a761d888369baf375c566529b871e0c9e15083268e871c9c3a15297842e0a9a949c2d5071d2a4e0248a92a523066c22e528784663fca147d06d20ce37c41c18de485170a3c1b4828aa50b05f494c85208dfb1bf43778d24a4eb010c0d14de5878237927fad2651fe933ae1dc8cea82db05b416d4c0387764742066c05101992f9e93a8be7069a300a93ac34906962fa2936c6fd0bc149a613c8275009248928b5c0250036032a453c6fb0b0e229a375c049008e0c0a373d16b105116ee37585bb0dcd3bbe7548e5702023bba92dc3b523a149661ca82549a4b1aac6925253872a0962453c3a7114e1dc2924c307009a0c12923c59f078206e2922c3a70e0e16143b8523f807e) (ReplayFast.packedGroup 6 0x45c2f280410c690cae6518d5a85230ff43338bb08383434c44182bc830b15842b3928c825b4c346814117a6d244e43ae87590506045c0c28dbb1bc6184c0968cb5006207046dd804105f6379c92582911a290bee8c390b51ec107060c2812d196a00c4020875d0eb6077c9a5822d1ade18c48e481c125aa0c3c1958d2f1bce000c2949208825b11440968e2a822f077c17d811726c64c3208bcd5b045a045c238c451025638aa17dcd8105f617a4020918f1b210bee020888321a6363408d8ccd006e064c23692bc800f03f400393811b95001e17d8db326d2371c2f48041000e37345d582bc800f001c6d093691b8e0bec6d985e900821d743ac862918a61ac46c282630532335c6b3935d26ad001e9b48dc70c1e373c17d824f1b663204020874f1672359c8e48073061e0cac6e880071b9a22fc6c240078c2a1b342f483f10c921aec15e8715110622043bb87751122434c8e691cb0c6e19ac0ed800703ba1c64238847d0ec2142c2014b398c1e373c17d8db316724da46e385e900822df45d5c88321a64d5c9be4b7da67608b40cf8cac96732ce49b48dc700821d64686915d21a6220c15e938496734da46e3861703b217a41f880410eba15ac3ad838d0ac215640ef87e3227e17846e88d0d0c521b348ae905f1b99183e9b48dc71b661d743ad875703be182c925930d0bc2343430891351ace3684115829085f736cc9b48dc70bd203f402083790eae0e1c0ef82fb19ae2eac6e5847f26ae434c441860f1b9e182c925937f18323c3c9868b7d167246cc6b38661194632b2307cdb30bd24d5c86988830db6183c6d082bd1b9a4e1c629c23504563614656914d1acd2eae3ae875725dd183e6d9847f0c1e1b6c6d985590eae159c28b850518a5183e6d985e926ae434c441847f0db615642b387411ba2145c30a85050c6a19845d542fb9b6601040248ea303fa0b743058dcf27060bec686860f0d9a1d046e85383a6d2371c02481fd0c16046c6e580fd27064e1e6e78db30ab21d5c2b385170a0a2de459e866717154e168548dcca707368411a8cad26f236129c0c6851b0934ce6999356a6fb4df466b537f8c1607f460c80431b4208d4656537d84c636129bdc29d0d694de608f80cea6ef11e466644db88f6040c26d46858eba1d5c30382650d094dd66f3811b19c14d5e01b9356a57b1d743ab92bca6e711dc23c8cc59a2a046c66253718c16492c89ac2fd226a1c22492d14d1b011b7649286dd17112d365b98b6f0dc62d329b7c70f23994db63ab875907da16dc3cc536b9ad61c2c1c083871b4a0cec114831316b9045e08b8cb4a27f013489f534b9b5208d465a51399baa06146c4479d87de1e620fcc229227104a6094869b0d46312a094cc490d32311a08bc185194103f62b58559093a046c24d40fb912a21d2020c4330ad61564020879d01fa38ac9b5811701f604b408f84a110ea4d2a08bc4330f3a03f402180671c560e2c2b581df26da04a408b80ab004e07e490c90f083f30e2c1bc81f903fe181c13c536d886601043ce80fd26d611046c2536b9c564da46db88751b1204b444a534da6d2362244ac56b0ab2079c99684a08f3b111c9b480411b6e15840ef85590eba15ac1c6860d0fc6377c9868d6b0866466443a80cd0f3a22546ee479d85ba0bf43ce489585ba159c36d91f905f61e764468da48c6f192435d866c8b93372c0f38d84824306146c040fd80824da42198cb1195203348cc80fd0bce1c0465e40fda6d232c49af879d0b92010465493430c5232e40ef860d261a3274219919909f6184406682dd11ca4da4658838b06f203f4917812104f22254448934d1156220c31b822b0dd2329417e8cbc8f3b077c0208ca90c1a4c3464e81d9268618a465c85610ab21d742b5838d0fc6330430880cd05ba10cc02893691962110465680fd024232d444a88930c921e7442186cd197a0494652822b06260d3a372ccb503ce3282090d3430c5232e443a846d11ca093c306936919620e2c1bc80fd245e09e465a934d23c5010621d9369086610f46588067243e4da421e8cb10866019c0218e2b03be4c340ff8d6b008210d46e3404183b20b741f8838b0ad6045c0908cf319b602ac02f8027008204cc68885070dc94da60ef860118f91c766ca863f0e3a220a9b3c75d0eb21aec3578d90a6cb00c48db53638c0e3632986c75d0eb64c32334c8910dba19a29b0c6bf1b214d7e2208caca68f4d0c9a385e71b294d1e6c28445268e18e2908c61700b648446c0535da16a4cea9adc75d07160e043ac862908020a9c35c4c7d8eba1d6c63e535988da45160248263022645129aac75d0ad60e342b085590fc6370a91ec02b005a33125e6cd6f0006016c223889c8fab4d0c306875d0ad60e342b0855903be1f8c31487d51bee1aec00147d5a68618a45e68de31ae6179402d84470fa92f3630683f70d761afc9aa8dcb227248f43fc8cdf22da00ac22388bc97972f3434b8bcaa6af11fc84053559ace358c07e8d6ea6a7016c3ea41858eba1d5c0c253518eba4d3e3ac8282a69b1d743ab86bb196a061613281849d2b10fc74a534b887611046d953498eba1d6431486b8a68f1afc9a2c6291b214d0e3ae875b03be18342f045ed8bda141423b83fca6831824941533f8996197c087533da67a279433389d4a67b198c33089d68be714142f986e8a677)))) (q (q (ReplayFast.packedGroup 6 0x3754018847919be06146f186290bc2182c6f3819f1ade185c116805b1b1a451467b8105010a45b44449170833f04840c28de300e622fc6c64185824236ec9b48dd501be001c0ef86bf0c2606146b7930d0c160cb46f341858242001c0a08dbb08f2337c9b48dd501be00c425980fd008208b410f8cf7228a3632090c141000e12cc07e811b0d0a4ddc090414181be01d49b48007096611749b480df000e12cc07e804116da05043428dd5045a460c6b74141a6d2037c0ef8d891b1a08b4303930d1ab504b635e91e281bf4da400384b301fa037c0968141196a1a146504141828206143ae934f1bc5061600384b301fa1d743ad81df0c0e1a149a285e08283001c25980fd028236ec3428d808283184c00386bf008217a431a888321a62344432814126ea492c66241418082184c00386bf0bd218d444190d322ba14141fe819b26e504b606f8007096603f46ea86851b11037e00380410eba1d6c0ef80df025a05046db8dd90c5217843058ddd0bda20ec3e88195033606846958d111b4a0b9c8f44141828236fc0ef875b0eba18a42f0860b1b8201042ac85670a2e24946b181a11b3a08ac43f8d27032236741bc83871a1645dc17393308283050403381df261a182c8e486310862351c2b08567065233520a0c041028235cc0ca81a11a6221fc6d64141800e11dc36085e5096603f43ae875b03be18a42f0860b0282045e08b8d768283001c25980fd0c2e05041158b7a8283077c3ad875d0c5217843058007008205048df8fda8283010401d91bf00820ff42828d1b033e16ea096c0df000e12cc07e80410eba1d6c0ef8cb1197232a431484770bc2182c65e812d2336220c86985ec825b32c430b8615193a330403988bf044243cc08fc45d16d9037e003804101be32c465486131942047c64488d121a6061208fc00719520104678860b038232f208ac1950281037e09686130bca019c00386bd0c9212cc07e80410522173430580df052e370415e8883110222144438891112e214c42c8115023e33b410e91451ac6334c0ec847b23c6093c17d84310a46150c2a286690986239a17dc5bf0d4d047e25386a704fe0a1494c8d62822b1af408f811519a633b425384da852f010400384b301fa0a4430580df025a184c0c28041000e070423b85e50d7a12cc07e889121a6478c468824f26f233820e0c1c10bd9037e35e85590ace36046ca847701bd0a460968043000e1af434484b301fa0e043ac81df261a07f414882631b0242b423b8c6117a61a8c6274291808607f412785e5000e01041488cd308f60af489386368523010c0fe824f0c261794003804108ee18dc44881859106466a096c043000e1af432480411b6e17bc23b8d89025a07f4678824f1a66336a096c60b1bba001c6db84770d7a12cc07e81178ab2159c06fc5170a0a3142003c007025a037c9b484711961037e09693691b6e037c08b8da5045235ac9b481df261a182c6ee80730c6201046078505107621649158542822f4db400340df830a04b49b48db7000e045c02080df0e2a37746db85590eae1d642b385170a0a2dbc5c583eb17121e6432f84dd16f1037e01885ef26d201046d282911ad6016c45e80df0f6e3774869860b24964d5c3aa8cf11d0d0a469b4804103be4a6498682970c1633cc6ee805701bd06169b48d89025b04b40c293511b7d06160968007030a1d743ac8471050632e20c2c00726da06120c9c22d00b606920c2c12d000e045c2f280410eba1d6c2ac856703be06149a88dad052217843058517046a01046d6803103be1d6c3ae85e5052217843058df3111616ac28287570eb2064c17d8b8b0c2e19846b98799167a0acc94c42918c6218b46b993531bed064e020875d0eb6077c0c9860b2496178468c86111f59064e6f991e5181d06160968007022e01043ae875b03be061430885e10c1618cc03a90f300624d9c38e41858c6601d48798117008206148698883231506163ae875b03be36443148c0f0bc2182c6ca412d800e045c2f2863300821aec3098471030a064c6c08ca11afa43cc018847d0c72434c444916d065a219445e812d1b29064e003818508e2184c08b86bb052211f4869850b022e179402081df0b7608d431c8881111242348b681931b82182c986935503f2358a0c9c5e500824d5c0208031032611b411a8865117a3a5402b812d19c2451467c412d83be182c925812c8b7736746d7886524963422285c007022e061435d861308e20a4423e90d30c92142c6078d9c8a1717943ab8235171e1b6c2b385590a2e24a436e447d8c261aec2f2804123bd0a4608b85e50082477c65481170bca01042ac856721a622a49ab8c8904c633c4751860b05ba32f428285bb0a2e0a420c2c4710c26045c35d85e5008211f4441888121a642342858715030a183c6548cbd26ae4574644866b1921183e38a90d3022e1794020860f1906358c6bb935722ba3324681866b84c64ce2307c1170d12434c38c87150bca0104335876103b208b430783528ec3358c673935700da46ec66447198bca01041c5838104fe0ac41a98d6326ae00c46649359032519ae2f28d770cd609fc1a947158eb61d5c9b8466b9b8233e49ab806d23763382307c27f0c261aec324874121a6179430786cd12524732307cdc319f64d5c03691bb19c5142e0208ca1030a356c116921088fb) (ReplayFast.packedGroup 6 0x32520f7c00719321d742b585590eae322401a81ef038632d412787550cfd017e142805f03491dde3a587bb0e96460c0038d4b1ad6089450886b18e961dda04ed35b0eb21d1c3a081a126f6027204fc0070bd6179c6aa409d800e1d743ac86290d6209fc3bb809d0f82330464c8c8d193a18542f5805f044e027a3e0c7c10bd600bc11987d111021f2c84683531acd1f4699d863b0c2a35e23e5c881111242348b68353010a339a3e0c0071a6a35546ab822d06a6445c649409d800e352c6e38d6b1bbe33cc30e805f19620894082809c8eef1ddc6e384430f7706846584777834202de223935e813b027405b45f3800e356c69c8225194104a60948bcb179107ce36685f50be622bc3d48bfb0cc207ca1efc4c307bd1dd67ab906f1a251d8626b8efc8dd70f1c12082cf1f6230540d691d30dd6009c73d92968eab1a0c302849c84af07a412b40c3817a030a38ec60708b51c6605c800c8e2b28d43318ac88dcb2abc566906b15911b7610d90691eb51ae61c98f4e8d0b0d54911468187264932335c3b522f119a612082b5055918e62c88c968c6f135c310c3bf266d183e1e282b3215917262c882ee8b8b0fbc1f68f951c9608bc7f945439182150c1118e388b7f0efc35180dd202916ee0038d410a0a3552285c38b0a1516be98b80088a873ef41138ff28a230eec3e9411982320444006450d876645e2285c00704e913866e481ba852f0acc14b44db872e3372263c34707264b1467544758aee11d2170c2e1105511f626384cb13950cae1ac832a88eb0e5c7a7447187620f6a22cc4b50b5906660038198888b0f2466543fd8e02333a1f8c2db25350dbe25b925e865b1bec1d3830686570b3c1e587c085fb0e6c3e58c1685f70d341ee42ef899a16b215ec2b3217d0a5e1e29114825704ac2744291854a03da110c5a50add051601e814483bb07343cc41db83b607741b7421f877a4cd20e0c0db2465067e01f8d748327193c32982ac830b17342ea8680810b015c08284450109050602c8140829317ac31c4141805e2532090c70725e9047e1ce86610aee1d9a07ec51923f6146a07dd00304623fc206fc48d0c06105c288850d0ed2457c2d784e08083014400387e92099001e00380df01fa010427d80fa808303f406f804126d2371a020c0fd01be001c9a180410c523732020c0df01fa361406f80fd023e492c6868007019a0b7402081e71b960af40a48882823f03f406f8007268601043148dcd023e0af42e4411f81be03f40039343019a0b746e785e7110622a437486cd0c5a374207ec5b7000e23941c583790eae1d6407e8331091e12343ce827881fb001c066870126da001c07e81178892466207ec007019a0de41c3847481f70cc444a8d8481bf001c9a1862d01f603f406f8633000e44c406640fb81fa03ec003860d0ab2159c3f7811681fb001c306910f01f5037e07d80df000e047c22c80fc823f001c0669199023e05641bc83870e020c1a08fc007233221d407d860d0ace1fbc09040fb81be001c07d936901fb4d340f38dd481f706142598007023e077c003860d261a356c00393430c524d84066819303be1834986863301fa05042b085590eba15ac1c687e3030a0bf406f84b30c22010402d80fb010a45b444493468327001c06f86e4830b06146508007268618c40c2934d030a001c9a1860d00821d742b5838d0ac215640ef87e30c524d846be8d5b00b622746cc418581be001c306875d0ad60e342b0855903be079c65a8da926d24c343f18dd5179a08d43ea411f912a047c198414181be041c6c6811b199903ee31980070c1a010401680fb0236000c68a889d227e36a207dc0070c1a0104015923d227e03ea06fc14101be328400388e50cb60e2c1bc814104f2001c472844d1c56031443a4141800e12cc44a8331019a0de41c3811f259503ee66d8cc919c64c0466840df82824d342598007019a0b749a188950662047c07d86bd030a18a406f41858c3e18843128df71b5a22346b940fb800e12cc44a8331023e03ec0a093430c1a077c320875d0ad60e342b08559261a1f8c9b58dde828312cc0039343019a18343ae856b071a15842ac81df0c661b0498687e302822254198811f22610506314863307160e043ac80fd05522e445c28b470d463642090d13f23f1047e003860d00a215642b385c4822f44fc28d40fd80ea0e2c1c6838105de43ca06fc6c10d7a3762003c0fd26d2037c03a8007096611748c140fd81fa360400381210082037c9b480fd1b121b049b290d311060caa07ec12126d2037c03a8007096603f402081df022e36dc6b580310bde11dc0ec805b210220d441f87bd023e02141148da50e2a37740c98dd9030a186c0a041938eba1d6c3ac8629215217820c2ccf31ad60e2c1c08dd905620a142538bce828336dc2f783f1096601b40a08dd90c92420c3668ddf0c5a1eea0a0c29d2691047e9b480df000e12cc07e8105020e33cc8a28cda822f048406f8007096603f4020875d0eb21b042f281171ac608b46518193110209fc846811f08f6334c67891450b9a33b464186b91b7d047e9b480df00ea001c25980fd0082047a08bc00702421b0406f84b301fa010423b936521a6220c6518141046a357c38a81168283048400386c108ee12cc07e8b7a82434da406f8007096603f4020875d0eb6077c0a081211b76)) (q (ReplayFast.packedGroup 6 0x368a189c39718ad0a4612082908573090433482b505230a9c84f871d04e509b62038c08847b41b47ad4213a63a3d6a107c31506223f22104cf7106263d4a0f9c4b7111d07be04a808f004d070e2f4805b045a3a547d5933a832301ac14841498142011c32b414180da10aa089c64f0c52178206fc3971f9d02de1c3875706f2001c1818708810b10b42ea846a80bf019c6a14011808e48b2007d1830022003c003838b071a0de41c3805f010a044c05b8149032205042238c99197a10ec65486092462037c9178303192232d4644827b05c6094c59a4191888e32920a4c44719390506003838706f21b6c182805f0702111c64c82e502823e1c19c8c9506222d2a08ec6611b19044e008800f1422017e003811300be34f2089c007046208ac69a409f8f620d1c9134085810a06542b085670e7214e48784085801e0044319806707ca1d3202fc231044e357a008c00f00be027c3a280110336044a008c05f013e1d142ac8567002217fc02290cf0839004602f8085013e1cfc00787450292047405885670ab2145c003838706f20c142b587570eb200440c8411d870e0e0419d800706f20c142dd81c30a0a36bc6bb811d1bf1070e1c38381067636746b1811d1b8500465fd8bfd0cbe2fc4008849a8323159c2ac8517000e0e1c1bc83051b5236ec6f38d4f1ade14141118b4e8293001c1c38379060a0e2c2b583810ab21d5c2b38625247e426415c864504f60cf42ff81910a2e128c08981491b76297c2828de6829305240e18b9b0cbe2e820e1c6670cc22fca0a4cbf51746198c5ff409f80be003c00383790ab21d5c1c38567013e329464c873f0e8a33041828cbd05ca050431282b90c8a32d42ff8517195214140f98bfc828333040038c99194a0e041c38c9d06760476111928e813f017c042800f0e8a027c259811d0886001c1c38379060a15ac2ac85670f8e02c428b849b028208bc11291831abd05063ab8b7116e62d345b6865f1bcd047622184b3000e15ac2ac85670f8e02c428b8d410b76126c6a784771885027e00387570eb2027c0088008813f1f1c04f87570eb208bc0088da0813f1d14003838706f20c143ab8759023a00446e787f51b65021602f8085001e027c3a285590ace05042ff85171b2a02746508d810a0a10f45f6411d8ace156428b87571b5e04745a6414198fa1764322411d9b3a10f4652409f800e0de41c38edf0609022e2b385610a720e1c1c0833d011635f204ec0071afa34e41728d94810b017c00781950336021401f811d223a1cfc04e8745022502762b385610a72001c1c38379060635f41c083870672022e6918d99062a14a45f24085800e0e1c007837906061d741c5856b0ab21d5c2b38273013a01e4042808b11c2146404f85fd02262e645cf83f91b8214246854113800e044a04fc7570eba027404f4113822634f46aa82e719fd027e3ab875b000e0e1c1bc83030ace156428c8709013e16ec0898b9917462e841fc865f1b75044e88882e505d6342204fc93118f902762fd867e811715642b3856b07160de4003827300f228b4042c4a30bfe011420e87450a3501e60038d39199a094c6c6405f9b12001c6a5800f1b4a1d743ad83810eb20e1c03c8cb1045e00bc02f8d6b00b602146ef833b0626022c4908b610fe6449487a8ddd013a17843148dd926d61a5c5ac409d8eae2d7c0038d4b005e178c3018fe31baa19845ae40859ad6001c6a5802f1b4a08bc7c38d2b06221ce44048ddc80bf001c6a58cb1005e369411787570eb207840428d2b00be05043db90d3224a004487a8dc71bba4c340038d4b0c12180c6db91631ba9017e658805f0886371a042c1e119623e1c9868085087a0272042cda5010a02766db86090e9902160038d4b045e47b40c78d1080f3001c6a5800f1b4a066c0ca8d111a560b8c8c18d6b044601e202fc7570eb200462db879c801f4db43bb800f0e8e027a007c05f23061d2c04e86b10eee0694007805b000e004499d888922da1d041f18d5680231ddc8c1874b013a1ac402f81a5001e0044441933a8023044c042877723061d2c04e86b100be003c30b81d9224a00448e64113a3061ac43bb805f034a248a042d1830d621ddc02f81a502261d643878b748023460c3a5809d0d621ddc02f81a5001e1d645ba8617000e1d3c31d8881111242348b683530d3e08f46e68d53190a00bc0f881c3010a0e64008400f834a001c3ab87591a6a359c6b98d5b03ae17ac01786bf03de184c1f58149001e220c442912510a61d040e18d79049e08248e686491ade1a0c625879908da1a742d584d884131b343a38d76834b001c11682331a69044e02f87770d621d2c8c1809d000e044c6a98d730bd6016c109411380be1ddc35880070412016c0d281130e82355a104c77700be1ac48c18d6703de01640cb8d1e83df001c69a802f0c261afc8b78148834b184c003805b231a42344408c9302261d1c6aa41138bd6084a02fc1a10eee1ac43a59183013a001c3a78ca1195a327465c8c9918fe0fac30b86bf0bd6089c0a4888311024494846889700be32340f780ad02260694000806103e2070c64a824f1f0e3304104820f04fe0afa104c399001e0764104831b058e09b49b786a484db192c324826c834b001c64c82270c2e0524441912503de044c0368881211a17ac0d2827f0e82451c6609175037e) (q (ReplayFast.packedGroup 6 0x3421a9c4ed07661f542a485710372057c1a987030826145a1a9c7d506a6288442988db0f621fd637c88b30fe90d4e3ea835314163d6c50a43538b4a23b41a9878123010d4e2d2849104920d4a429ca15249e2872428c2d70db120ee8458b76906b130c26b8b84906716ac3cb81d48feb28242868a0e8fab15dc50f428d876215242a584af051a21441b28d00847b08f4434472f875219ec87746b78eae4b0a32bc3cf071d192e39792888bbb0e5447740218cae00821c5c3b3211233aa012c6b724dd006e1c580ff0eae006c1d48025214248ec1f78656804b0f841d6802500360ea40f181df0faa0f341e487f50bba192c13d865b1222246447988198b22329a325c7d5079a006c07f916b0582192a3fac38b129200944a9814d127a252c1c9834707aa20a483387f48f970e4c3b040258f1e006c1d4835d0fa9006e07f801b004a03243e547f592a2086c49a410b8986042a3f1c4071a751f2e3e588fb0f161f2c1c5875701fe48ec3f190a10722244448c87efa0ba24023f1c7e3079a0f4448c88ef1202322c47947e38faa1f2e1f787ca8fab0e2c8834349869224e41a589368fa34b5c2a1438b8f1a072c1c547cb83c6077c1d1827300410e2e4748911123224041c5906a8f8315dc18947bb86b24a123dbc6991be91e7632d88fb1222240448c833924ba19ec25b88fe85030a049354787874a0c0a3bbc34b07b114861ac85208a2b07840f283590a291d561d992348e9f34a414e84368e5f20a483690670b75183e1138c9c8bbb135c4884339867223e42ee891503be3e84307890b072e0ebc47b834707ae20bc42489150aee244482b89008e3b0d1c33fc3971a2e1d922eec915120a15ec19c88f9075e07940ef85dd0db61b8c47b835f060a0e9447792351221177648a89050af60ce447c8915072e1d9446687b110650ce648a81e106b2148448381e50a2a23a42cc83970672057c1d98d0503710ce60f081e506720cfc1e5870b24ee24621aec1a906b916ee919921524d515860dd80d502610de62bb88b086bb1d641e890a0841f008447d420985d63c8208ec11d041e08247b1420f863a083c7de411d9ff6083c7b8402187c20fb41ae80210eae17742e9867f06f21c742b0811d12550de62ee85d30eae19fc3a283790eae02742dd8d8c86f30274496435d80420de40f281df0e5e0d7439ec74506091cbe010871d11d9047608e89268e3b07840ef8d891a72089c6ad46a58efa1af42d6456183c2077c2b043e78d4a38a2010c1e303ca0f9c1c781cd00411ac67cd8fc7044a394219dc73f06751a961148f808d3b3e3c72282251f79008600d8021004a0324006465783c607941d092f325da0e3a325c67b07524bca312c5d90ba607840ef85431f1e3ef43228225012e391230fc57f09da41e439e85388c1f073c46e81d10c1e23ec30f86248c770d1c1ee461f8766187c62e4625839623a230fc82920da34b4480460f839e1e54471894103a2072c49c891d1276036c2ce8be686930d241a689448a4305f429045fd8df241e22fdc5a52571171617188191ed916ee4a08661127d124e41485491e910e2e48080db11d10bde17b83dc86ff12dc88f41d38e0e486a093c62323dd03462c382490ee217ec2f040b980f2273c26089cc80f3134c26884bb13b501ae99e89971336197c4ce40118022474c1e28241073e0e1403c80b90605004600883c5182a09048328fb1071602b40e9806b20c6446c0fb804909fa1a243f680d1018a22cc09381c906fe2b444b98a0714fa469c55a437f86fe124c2bb82af0a172acc8458a048927144436789f286ff0dfc2bb8ace86ff2b443e983bb14f1049e0938ab1098625ba093c4d7264503460e6824100223ec41c583c500d6418c02485c480d70f141cf8079071609bc18482411aba180c00882ad01a201ac0e4812681a3028413783090c061da4120864f01a23b9c6da42ad855a116c15341d3871601e40e9837f04de3ae21bfc3c503a60e2c0088fb120ca0904831911b009222cc0e685c483a70904249838b00220f1460a839f2142074c2dd837f0175074e1c5824120c601241e280111f620e7c0e985c5017e142a2e2d14301963f922ddc14d12d9124e1c583c504820e7c0088493017e031c285c37f1b69124e03c838b04de0c2430183c50cfa064c088849303a20532249c1d112d90e2e0088fb1078a09041cf8d5d21424874139860702264724307438789ae130c58f42f18986133454e406b91aa01ac3074079848200441cf83c500f21e1c8e9838e80f300441e28241073e01e483182f1071e02e605c837f80da01cc15340798022196c02a8fb1078a090403c85cd0cf20dfc153884f039a032a17ac5c505ea08c48da42f59c5208d47c74079878a004432d805520ca0bd41208047182a13f43278d9f0c4e187c3a64011873e0e1c3ab838b0eba001c00783050606004428582730c0601e45d487450cfa124c9484079873e0e1c0038701060900461cf8387000e0c0c182875d07161d6c1e2807900220ab415386ff225d01e61c3839f000e0c14181875d0eae1d148fa80791412066c87945618a86247a065c01d002a032a2acc2cf24ad13660ac928287f30b3c1aa830687d71d442bd87fc8527165425f84b08493092414943e5a0de3d6a1f1c1c107031f7c1ef418189ea060429c43538e661cbc2f0431b8b26) (ReplayFast.packedGroup 6 0xec41ea882b0ea248d43308239128e0b162a682c4851b1a6c14649518aea1bf20f1c39d03c525162618944929b0e6c99f494b898616fa492c9250ec9252626b86ce928b135c63442878782069c3a98d1301b208e4643870b050d0dfe2ce869b01ca3d6c873837e927b164425a84611eb60394351907a923f006427c491b86be374a48bc3b520b6325a489c27d116524361da839520b6086a352c6a51ead240e1af874c91fb130443bc69725f91dee2608870880b0ef426080e508091b7e36d891e86330f043a981a720da419c18c816a86b70d9c2cf83c107260f6c41490670efa1dec30c906d24660de43e086a508ea1b7c370835a894f1a94978435b894e21da008c2b306b6004247ac813100e0ebc1028fe091e3102c93f48df8c5a237a43ec30f10fa0472475c609082d0fe637d83a707f1237e21884e300da10da426c7290e3e022a2cdc6770ee10fd627685a90a710dae0bb85fa86cf23ac1b3890c838b165c8ea41878b4e061c0e2436786ce15dc48b8797122623f42cd83670aee0daa1f9c70119b10d9e48189130982163c42690570d121a5c34d886910d6246c47a90db20ea0f3c49e80d506ce0dae3c5891686cf0fd41f98751023e2104478836b06ce19a446a88df0ec223f2426c4c11099155e20384df0aae12724a1c43700da02a410780f691cf1984473484da0ae21341f9858f095125063ab84ed0df24aa4761493f87a2034a49ec3f31277163c255459b9236240c260859a927349ac25392328ff70c743fd493788ca022a49ac5a1230114660f08027082a1462383c707116524ce0259090926314a445247b3801e15ba2cdc59b07e61eca496c4290856173400a841a9257106c44e49298832105c00a921e924f0b3c7fb48eb839623aa476c2cf06aa323a475c8ed11d5249636d8767123f196c6c9401b856a006a476c79511d91ece92d86970f6524761cb92889203197c18948ed922e23b41cb81cf1202237c48e9070915f41b4457491d81b6240a480c59d120523ee294927691db074447e48e391c6037406c8b1e91c72f5c06d8af680bf18b402f428d81ba0ec4261858f051a3bf41ef836524c621a2470c20f0389237647089f08b7f1edc2a585be8b9315f42e448c18b061be42ab8517229613bc44fc66f01151b1e363889f24d5214e03691128f6f0efc26186a30fa51cf61d88efc8e5715d42e446fd872a4bfa37ac0cd0e024662379c8b30f311bae12082b08d630dec85146a5905e21244149067076a16442bb86a50f8118961e782b52159180e26084748bb3197c49242eb85d617622f0c6cd237917667dd81f08ba7180c328808a8573179c374401b80360ae22afc01b1181052600d814883df006c0f741138036044a28ac01b0dd5030e00d80c287cf006c63e435d80364b9218fc01b063d05fe00d817e8693006c2af433b8036349219cc01b0df9083e00d8bac8413006c42941e580361caa0c3c01b030d078600d90ec83bf006c37a40bb803602ea091c01b22fd027600d86f28117006c2f040278036009a041c0612351008602881248037008400d808301160e9c19c40838106048c47689290c49022e00d837100420f4c09181e111da077c494854303ca0cec1a44083841e237200dc0210246078447681df1252150c041808b0e8a0d7400d88e3069a02747c78ff9033608221aec021124e020c1e9879906ba0752107c01b06720082041c0210246078447681df1252150c2ec85d303ca1914312873f0e8a025c1a6834b060a020c870893f126e428428a83c7123e0cfc48e89331286057c3db409d91da048c0f081df12021ac417283e68117048c0f088ed03be24a42a181e50e790086494820f0246078447681df0a86079447d83a10e7e1d1418283e10042438404e81950115083e091820e925323b40ef81e1024606843a5910c81cf142401c80e6923315d448ac39325fd24462d08430920b1c9469447ef87660c4a3cecf8b0f3a3f9c1128e6e8f3b08cc1138e3e82470fbc091891087cb0f947ab41e38cc2078a2eec4c10d36039414692d8824724543c5812283c713042bb9076824723ec48c890502461fbc0f181df072217743ce827a924f1e5419c49258afa0c4a491cec707bd24862c8890685ef036c2ce82f6923f1d641e590a0922b0ce447d4905920a0fbc47d4905920a0ce2485c57707bd241e26b8870920b006c46e490183c2077c34e48ffa60e460247cc5870ee1019603280430c16066247bc333065e0e3a479c13500ba1e6a477c60d227d039e09a80e685af1c8416b833c91d304d418a816891cf0e7496d876689270ecc8bc8493246923865028c1713f923060d580bb23a522f63f8905481f703ec00442b9878e090415382170eae0ea415c80bb03564a4a15cc3a90eae0f1c12091d31d760ae2457c82925e11cd62d2873481a34c542b98a1707a603421dbc3b71afd02de3ad80b6915306a481845ed886a17b239ac17d0e6917f62c285fc8303169c0c0489d8afe3fb2090c3a70241225e2c3931e912b19cc68e488b88a243fa442c0071931220e0038d4a9103001c69c42c587320b1243fc39d170d214e1ab8cbe8feb0d147c1435386be4b2a068c3b30faa152447687f5105241b483381b903760d4c0af80d5143233ac506878b0df20d645108a1d209649ac4528a0b0d121c2c1e39051067a1d3410c837305ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c41791ab109211644b246598312259a18fc1b70312259c1578969063e25cc47e896e863f0abc3c5897112de305c8639056836f25740c4c65903120c7c54189f501b6163c5f8886920da07040db8a8f17eb057c2fd4bf187be242c2ba8a8d255e2a0218fcbf1025206245fa86590b1e1acc546831f12160e6c43590750eca1b6c8d58a81267e2a2a5f8c6591505062632c81891506163c2618a8513ea15cc06d83e307be2ec454788690772169486d8bf114d5062632c8bf51506163c2618129150a15cc1ef886910d6419c86d9075182e2a340c4878b14d62a3c6018a8a97eb196452b4bf19786376a5afc57514dd196644786589283135c558488f89ae130c55846598b5619640ea46b3875205dc5af46598b4e06a45fa839302521acc32c85710aea15cc18f83a9111e417455d89411549223e3c585a703522afc4a08aa8863f15c42d381a91a7e3e8c27691ab16e6108418f465982522fd4359858f07be21a4439906721b61ec431d888f0f162fec0c4c72d079245040c4928101aa096c5cd84f30842423c2cd84b114ea022c1c186890cb1223e1ef858f111e2fc448a8ad297e30f7c43987b10c7621ac83a886920ce305c5f884ed25022fee53e83b523a229e2447c86921b62fb2359c5a703521acc2b885770aea15cc5598a9d17f62aaa359c6b315661e2c48a8ab48d670e4c3598ab50b220ed43b08ab08d67169c0d483930e4a34a45588689111e2a745fe8aab09da46ac2c18b73067210843594bfd8dc61c743a18a7097eb16ac5fa81d497db24fc06a8bec97eb169c0d48bf50ae215dc2ba857314ce296c52f8bfb875225025faca5d07be21a48338bf50f1629a41da91d114c92fd61ef88730f6221a486d858f0b56299c7ab8a3d079a034c06a879917db1c946948bc38d1212c2094c12912c204a405c8129055e25744b3858f0b5a21cc3d8863b173e257a5dfc57715192dc62b98a84825316ac09481d493c314e40bd90f68de744043948b708303470c0d141298b5627842d584e900f204a45f6878b02ee1bcc0c085bf953e16fc29f8c35157e18845e145bf983a2a6c2df8bbe82532fb43c580790b5613a40bb818102521bce459867b0b0e1bcc12d92e30942031c8484181835209041e680d30d6e460c290830d0bae1ca40c082da82532a7c5fa8129153501e6261807909ae311a5f6c5ab17da1e625fac53f14be2fc648a8abe97db1c9449f84011a512f9e266865c93c70e5c56949e186d605dc3cc83a916bd27461cb8970939f278c4f086211359269e4d389d10c42273a5f2c1ab23211bce39287390de5166e1d486f70b352f5e3928baa8ee30ea4320874514ea1dc25b6cb6d017e009a4edc9db098212d44ea49db93b6132c4e94bcd87261cf232bc7590482195a5e5c7090e992f262e6841e976f132c4df4bb18b2649b25d6ceb31cda040477b4bab9a52100421b4ba39cca39a435d8e669743401c4718eea8307062c0c18026973f460c2904825876a21a44128872924f0d5c4934b9b8aaa4882339c6790ce6022a5b6cb6d004d2e6637d88b297171ce43a08306970f0ed41df8bb696fb134c2618c4896f31904321808a91c30f344704b7789e614e25afd10116be3b0a5bac0850add2dce382889496e313b418f884d16df104c86e4b6da276426a5b0c699189d2d7e33b867110992d3e8c18401215913d62d380ef09ea083a094c12925f91b6627986d889eb13d477d4b4d82fa1a12455c17b11552d2e60b84d721c92cf61cb92fe961f130c2668c2094c315cc2ba8b0e8cff0d1c371867e942313b42c185b8915705c401348058392120a3c6c381090625ac3c78ac3158e07244ff908b1559138606d84e089072b0c543896b100a120c5088aad11561a5c563448387021e34241484b81b616740e0869722d120160e5848395822b0c241838112d62a1c4028a33072a2b1c82e8aac900b135c1d488050b0e19ec7619245158e212c97f8573156d212e1c98a60900b2ce456388fd1559120e3c5838084b30e5426b85750166198c59e88b90a9e120c42587b1100a096259ec39510d621cc40087b104b309641b4917884b302cc33182588da71b4c8d24b398aea2a8253ac6770ce2022a50cc393122d2516439809f8726027a410d0ab05b50e061c08ac485df0c6c83688690b2615d41774381870207444104843882a1472410c38112d6072c5438397155a424c4ff419f833e450a1c0c82107a60e02410cac103aa2a1c4b58821072e15dc5638aad09864bfa410ca8710420ebc3a18a74904325ac4a283970aee3bf42c78aac8fbf27348f146a7a14e305a1c0c381150e2b044b586a7155a163c561877b14651a9e2bb81c90f262b0c4ff8949158d19961ef87df23290e0654381c9158225ac5258577155a27fc1c0831a8cbb164c864831a8c33167c1d985d90afa0e5c18988b107b6199432e882920da419c0e0925524d6186436686a71042210a455ca1920d22b1c8428aac8dd31ba442fc8ab10bd2cd63ad8eba943327fc6968aac94230ed41d98b2a9413218c42f49cd9126210a48fc3a5058209e2479c91f08390d9e1b388f28f370d9c3cd484386ce210a2e5c3670b95272e1b391cc90bf0d9c42f499d86ce420a3d2c3670f491e7e1b3879e932f037434d865f099e223c362836506c641f24a9c62d1a750b1683a875118b60b1485b43d5872e) (ReplayFast.packedGroup 6 0x4c2221fd14f0225070e72c831f172d018e21f81c280bf1d0429c404980be0124031879300bd018e03182af00be072423f897312aa14ce36e896689ef15d4094447f935e25e41f0c9ab0f4e26c20a2c47f0289091612288a080a7063c0ca805311550b96172932a870f037456d42218eb20882196c67b1166492c13b42f389e60fa20c3c57714a1008e279873110a1006601180192576061a15ec009052e395c1128fcc852f08bc99442919cd6142470c426f84de1414283819b1e7d09be81b819b0a123cca0c9c009032608c41118fdc8327408c1138fcc82131d9c03ac39b14c9018e02f80630093004403a804901ea47fc15982410742468c15e4049878a0acc00882410f260e8446a8049215642a4156829104ea031c0ff4049852e235431583c5056609043cb87930742064c06590ab21520ab4677827500920662031c06301f201d60e4805e80c7018c02f87970f2619e435a85bf00ea22540e483610f76023c04a8ed716da486408487450e7e13dc5bc41098ac6150c8ce92250e9a1c2c1378451021109be26184d7070e31c44718c8682131ad45d040758b7e19e4031805f0f2e1e4c2d58fa305e2072419685690b5a21b43e4845309ce1eec76b809506c2072403a87930d6a1e5c1d085431b060f840cd819505e602b41378109200e238a179c007084211342c485330e9a4894305887b05e5162600386590e7214b428e85890ade19f4122865104f119f6235884d0486181a32cc0070e9a2e6c12d92250c163dbc179c2f31a9116fe02f87930d6a19e403187970b7e22540e483610f76158c76b8fc30e8a1cfc5bc842309ee2db4063844f1c1914062808af68b7f017c3c987971f460bc40e487bb0ad219622d7c87b16f115a62c88593140d0cb6196867c8ac720d436b447d8b9a471207dc5690b7d018e02f80fb07420acc1e28063169e11f2031c24100c6026402190a488fb2e7c14b8361078a0acc00882410f263f940bd81a323861ca42b188fe81f7017c86c85ab09d2017c3c9879703920d8433c847d0f763b5c07d80790dae1fac70685af018e2a4c30092190c8a109c5b640fb80f2017c3c9879703920d8433c87bb0e9e03ec36bd3190faa1b5c2d6865d10d22d1c5a4927d16891d3e76b8fc326321f5432c447d88fa1fac70680cb223111f623e867d0f763b5c7e180fb9c5603ea33ecfa30dae19745054193878a09041d082bd0c0e064c33e46598b5a21a483690670e9e2fc432c8c971806291a394c3c50742235414b8729215642a438b912e8e530f141208fe511aa007c41046d795c22b543108ade8cf30fbc02f460784f2181c13945bf8ace1b5c1c74501963e252c59844f589ae13345e9432d89ae13345bd431f87362a3214ec4470876397211ec0e5176104a6265862080bf250411e85ab02521e6437d875700be3b942d383cd182a0d7c0bb886f11c108f602f812910f6162c392833b047a0d7c40b423d8252017c2c5887b06761bfc0fb83cf04820e942d584e9063e19e46a68cb304ea02fc14e818703a9074e11e9056821b16140e9405f821a017c4e289a5055e04a42d5850113921e643108b99176d017e09485ab243207540bb83a510f6140402f835f0f322e6437d85bf0ee2139c394873f14ea0cb406992fb09e916fe08681290b5614043cc8b99161e075402f85be939f155467249a7875e0ec44d1410d8b5607544d383cd025209041d281772432169c47081f5021a031c91d8d5d04f619cc33d89cf0e661e624e7c3cd01a6090409483a502ee48642d388e103ea09cc14e85ab1a521e624d3c10d134e04a42d58b990f31269e2d581290a0314040ea410d821a25062d5812900be075248fc9d9096a277a27ad2a3084644ec48f432d8e720d7c1bd930317160cc4948410d8b5604a418f835f03aa05dc90c85a7021a238443786fb0f3104362d584e70b5604a418f810d055e276c27a85ab02520c7c4ed835f03aa21ec0bb9219055e1e6437d886f065a034c97d842322761dc43948a75123d1dc65cd892689eb273c29f89a6865b16ac3cc86fb139e0d7c43d837b26060cb4198819b0a7e269c22e87710e7e2e6a18fc35f10f6075491d87590f161c9449f85891a520c7c19d86ab09ea05546e9410d8b560754086812900bf13b40ac83fd06be05dc5f5805f034520661da83af16010cd619a828a8f6f135c40c4501927e0c7e95192bb0e4a34a40bb8bd7084618a407b913b235a028448f410d8b56075409485010f6e0c7c2618b991a7e0f7c43687c9021914063db831f0b1e130c0948b991a7e0f7c434887321b61ec44a088fd17da14023dbc5ab03aa0c7c54f83df10da1f2426181290f6e04361e6921906be05dc069820f01aa055408681a28f6f0f7c43987b110d2436c5fd87b7149e23f452947b78f6e0a345684bfb8b1e1e2c392893f128234a406a828d0d1231bc5224bf193e60c6c51f4941959e3d5c527431f8b560c7c0ea49278ee21d323a7ca070636294a18fc129063e249c43987b10d6729c43a48a148cb3280c18d8a4e8a03294c7ab8ad28957161c1ae431f82520c7c69f8b99153d0c7e2d581d5128204a42d68591156a249c392893f1a521404538835f02ee04743a782c083131e2c5594129831225842d5812903a906de2c78461096a12aa094c1b70cb2163c094831f09da062415786b3250225c44af871d0c76)) (q (ReplayFast.packedGroup 6 0x196c29d8a971b262aea363c96f1cb211c44178849159e242c55845718c6e1edc2b8865b248915e61ca89168ab713044ef4519a0ae27721e5c6490fbd0da62d2858b0e4a0ce42bc432d9b4e37c2192c5830a310bb68d685cd21610b161168ed0804b07340128a8885170f2c393835904af05bc9554147880e051c7ae4025804a298a0dec3590345009601281fb1595051e232849f23ea1162012c1c7004a2b241c98dd6804b009415a8af5028d06d634d80e5051606f41019238828f009415a839307b620a48368a4d064a2802012c02507260da41d98aed15ba2cb419682fb0cc24a52012c1b507260f6c4159075182e156c012834d143500961c983db105641d460b8811100200940a38aed15ba0cb45928b1d0cc2251c17686db0286331c363812f161612f40044147946a0e4c3a883db1056069c0ed9075182e2044400882920da239c24986610a92286c16282ed04ae06ec11d803306ce04d43e681468ab70e4c1ed882920da1c9c5968c7518d616740dc815f0bf60d641ebd149067d06d638a8b51056a35b41c983d710520bf48368751149a28042ad8a7715722fd40da4715946a2d445008d6d07260f5c414906d05fa1c54249815f174217ec55c47159ada31d4635871515b617ea38acb2d18f2131c60d4703893e359420989368abf157c71a8fb7045a3e32012c3ef0049189639f8d2885330a64882458787560e3a2afc55f044e08cc720455f9fd2089473944fd89fa157c11582351c7d157e7f382291cdd0a762af829d16c1157e21a84410886397a27ed02b1cb608b47e8437d809e106a196c58715d909ee3ab82b500363ec4076855e83f73dac0fd83a90e2a2e64062867b11662e2c3a386f704f609dc19681ff0122071c0d1815f09fa18946fa8a0084f73dac38a81fb0f2e2e641be81fb0752031433d8b8b038e4be45008a4d019a167c36e827b18d6304438182370e350df60fd88b30e721d1c5cc81fb0752031433d8b8b0ee6071c97c80cd04f60e0c1be833d02be28045f08df48e372e1c312877d11ae202c1448a4c8e2b073401242d585aa05448ee43238782058c38983230efd1c0e5ea8205170507ee0e681fb15111b9626f8d928d8f231c93292f88c4b1a6495641fb83f62b222c3c1e915b907ee3c581fb1bad15e68d589e08a3f1c0c5b74385912e161c3ab86ab0d5a1e0419d809d09de3e4c3c288f90a3e0e141f4455ba53e29da255c675095513ae1ca880286871c6c1a1446f86f60ab61c182d305590c967ad8aae816b0e5c1a382c5064900965518a89016a009456483b50bb22b2a1b2c3b52599009654480b5004a2b240e387731402286c2ad82b506ca29dc1f5c7490b7620a21b2c01b01aa1b92012c1c707d62b241d481c725a228042cf83b50ea6286c5268699122e49bc01283650726234c46b834b14c6202c4518a770df64bd414487bb157208ac56085790d861b1c275846f0ff9156e38a9279155d13f65968bdf0dba31aa1f5ca4d159207ec7d9891686bb0fac3f041f78752090413a909f079e1d6460a81f709fa1ab435587ed0ab60d722abc5570eed12061e592b684cf02340134137879644b41338b3f0f11038e0a78155004d02d65448f6b038e03fc05a40bb8e4e0f3c15a824105ae0cf419d837305aa02ea05ad2d114022b245658909176a2abc1d98d8f0cbe1d3c1278461096e167441188c3119241b442381b903760dbc240813701c2038c05a4119856a09041e783a9003604440768119213e181c59a8a75067608643124bb781aa494434484a8976b28045648acb146a0ecc6c79234974328045608a3514ee4a8428641f583ea009a1f5c4eb07d5200e930880325390ede1db877790520ec43bb4b9782860bb25a7cb4f08512e2e15a909e96f716dc8114b61a06610f47324b4f828218a48c182aa9693188c22e4adb8b3a362a48ec7b112390bae2fa82ea90bf130465342b98bce217c15c44b5896a2b6a11ec4b504791ade1238b1e82ff0b3c1e481a90d6e090c1d28d7102fd0dd61c18375060d0db647e8a5c85db0e4c0f4925906da0bb20c2c185220505fe1ab86fb1aa249240f2817f04cd14562309324871b20f44f9420984120e3428a4b4789861bf258bc3b507662c5a59ec4c115392cc62c78945087d199e5778667165d16ee833906d239216ea58fc3c722651e6e07580ed004d02d601b879b016914561ab8514961f0e5c5024b0d8f4e28ba05dc0bb0c0d2c0634d81e295ef2f940134af1899613344d74adb89962ac2505cb1309822c32504c6a316c1276e3668a090bc125e605989ec9283163c2c88b2291ff436c47ac4610951238e32f866315e123564f7924f148d228655a8f5b140d22562c7843e8c3f06ac5da4557869623d222cc5830aad10fe2ba845887db168430f42f587da0bd205cd189087d01e603c80b890a30bc44ed484382ae210a3bdc58f0ef50c7e1c9831e90330ecc40c483580921e32034c06923ad06d61a381b485eb0fbc17a4821876636c22e2c2310b8914561d285148fd70e5c55347bf9516130454147718ee2309c25a8c308ee313042658c208e9f197c62d47298aea291236bc7a7178119e61d886788cfb197c3e040b58f7e02d211ec3bd047919e633387c08cb30ec48bc46518c422ad2315ca4f24b6294a2dfc621186516262bb8b3c8ac715d4323447f90f61bfc045446988d2) (ReplayFast.packedGroup 6 0x1dc2133c09104cd1dc63c9877112a91f7e34c8a028ee327ec4a58a068cfb15cc55f86dd155518860508026850315dc502417f8ae627f20adc17f158605fc0a9812902b627fc1de8281150e2b1433e8aa085032ce455084cb0f161884563415b82fe054c0948281117a056a2b5c5771589126e51992351589056e0ad8593074e1bec3c588f9187a196c2b5428185022ca42bb8b031eae20bc424905716350a065818b990f162bac9898579165505fe0a9812902fe2a2c1408a0309363e8c3b88397159d1f6655d853f152d1dc67a786a5896a2a9224dca030f162a94568893d15610a06094815302fe2a2c501828106f23d5c567437990fa20a2140c87b074e1bec3c588f90cea19bc045884d06be28443a682810c8214fc62386dd18950a0663286dd18ed05fe0a98129050205fc24d83788ca33d3c31083951475126e2ee849b0eee11d623a8ab2893704343c58a9f0eee19421bcc37907621f621bcc49b021a1e2c53083788937132c50543798c42281a0bfc17f0bba0ec41af85bf06f22acc3528ab486f32acc508847506f21f043f884b30db6196c82a815f093516fe43d83a70df623e433a866f109a1f7c045417f9422200c1d883a70df62e643c588f91282196c2df8b23164e2bcc260817e8d3327b408f8a048b7f0ec448b88b5072a2b9a140c153025227d414087710b7e30a440545bf821a1e2c61181d30b7d0a06094815313ea24dc46a83a70df623e432d86750cde2134086835f16e21d340e9863318661a64140494795061b7454749378f1623565088d3f1015234e26b865c917b1774556487da0da3d6c5584405951a1014541485f8ae62aea411cb711017074c541480393f628142c784c10aee0e5c39e47d993f219f4502415b987610146164153947a0236094808d02a6056a380c2cf06a51b1e0e6883482b704dc4f781cd0aee256c52983e3148d054e3c9808c826f1e5c528408d8d8e0234520882314a5023609486c713de29044058a3f0d8e04a440189ef14821f6409b885f011a21f45ee408d87660e5c2c9835f267e1fc482a81bb19d6057c06a8bd917a2054c0ac870102b602340d1485f8d8e04a440189ef14821f641d987f120aa057c2fd8a4890170ecc195815f11791f6640581370e4a293c29f887b07660e5c2c9933f0fe241540af8a43148a137c062885e8c7b14ec41a4137906a0ecc1cb85930aee14ec3ec863d026e21f45dd8761134521f61d987f119d51f663ec89ac90bf096c5cd84a1084219ca401c6c70252200a411c4a7149d200e40189ee901714ec52548039482293c1d98577246a288a3ecc76117b5126e1af87250e9a096c5cd84a10936438c98d46c782521f643638a508eff0ecc76746c797321ca44f786c70f162e64394877e8d8f2f143c586c68fb332dc5288a410f161f643bfca4f0efe294a3efc6230e9902360468b6c8fb315cc52447cd9d8e143236bd06711aa294a363c6d7178d0a4e52784c1148d04a6149812903922902149c2930252072452b46a394ce28944838a648b93135c3634293838e0a4a2b8c8df224634a2149c1c902520a4c4b0878b0b9215c4241853d02b22a2c5418a8d14fe1c044cb8cc7150117262b884830a762a122b8c04903921e2c5468a8b15062c0451444af89860374257435792e225644b38b0112dd04de1ab8727026d0a4e0e382928ad730b442f8c3887e71c4c5ae429382520724149421b843615aa149c961151e0a4c2b88a8a85272a3c4b08a8d0c7201241e48a8714d620f446c8849052617245404293879229ac41e88d721962a0c35180dd0a760a4c54283f314fd18e65148c8b150515ae31c8ab0849b15ac1264129838e04a23dbc4cb25b91e162c886990cc642ba3bfc8fd148d1dde25a8b3c8ee72acc4868a388e9f2ab429d8aaa8487090c84d47158a762922363c4c317f114662c784c10e7913d655d828d155511162c8858f156905fe1ca85731df904a62228519106a13d409489a1173205fc3c582af1352269c4d189b115e21b1a094c4f50a3211144ae8b990f160abc4b78965025225ca27ac519106a111438a8a3d173205fc3c584f50e522ef451f86c714a51c5638a8a65076220d45cc817f0f162b4455282f114f215d43634519888a14643a7895b12b2196441490670c721e2c4b9474f8a32111438a878b1446294c1ca905d148d1c561468a5d0f160a342b88ab48a3314644b746c78e26191a28cca4f088a1e2c568894b1561111622285190d8e20d44ae8a3d09ae0ec477f8a668d8f111428c86c7132a26e44d0811f118a1962363c4450a3228f41d8828d14ce15dc91a8b9c8a3314641e486c70e2a256c1cb88350b1a15dc38dd3230e791c561cb8577106a163426b87610e7a1c52363c9710e36294228cc6c70a3229442bb87d90e9e264c4d392348e9f1b1c3ec83d3057e146452884d70e9e0e042c68eff120e0ebc5ca474f86be23b40bb872510fa28fa28cc3d3057e1b1c72c83b107b620bc42485190aee48d482b874f070216343b089988e9f0d7c47681770e4a21f45d34519876239641ed882f10921c6c15785188e370a3455946c78d8e29442538a528d8f39641d883db1052419c31c8ad30aee48d451d44458d8e293a1e4c3a506be06a41e482cf088a35446b881e48e2b0ebc51f46c792de1b1c41a83b1159e15dc77f88b10f8212cc26982f10db6))) (q (q (ReplayFast.packedGroup 6 0x2a0c1dd84c30fa61a5c54543f98ae604841fc8959144e28bc491863a87f311142b983f9105e21242d6855b0af2223c4b3457987be1eb44b7455185f628821b2ca5706ca289227fca8f107a29aa1fcc3650c7619ac53e436594d2092437e433d907a416431d42d7868e0d92124c5c912b908661ac82d7067e0cf4009821906e6092404586f71d950fc60f683f08437086c3158a46873f1ddc352439da3a227ea0b0c53b13f9048665b82dd02c2056c29d8121025227f2143cc4121863012090c121050e32dc69f428782420b740b0808d077a056c1fc82870a7632dc5428abd246a2aea143c79307f2048416e8161011a0ef40ad858d050e14f429d839f073a13fc7a787710cf20c4c45884b3157e2a6c36f8aa889ff0b740b08947011912ae36e8a82873f0b740b0808d15a61dcc546428787f2048416e835f02c2056c046839f09560b3c1e183530a76073455e8abf12d20e7414344ab85ba05840ad853b09550fe616e816102b614ec65b8a3082430b740b0815b0b1a02343cb83f90ae61e2c2a884ff02422dc455f857910bd15465188a3b0242430c51343f987f21e5c16e816102b61634046853b0aa204843c58abf157615e4542455185ba05840ad853b0f1613fe16e816102b612ae65b88d488c7314464b8c5487f71e2c54743f985ba05840ad853b0a7a1e5c0468a31146e28a4515878b0ca2132c7628a2c82c332dc0b043a7940a280c4838954863313442608a9086132144663807883bb41d40b9ca7b023e29e20b0c17302c227b40ee878b02c228c451b8a3b0ae62c320b0c17302c205fc0ee89fd14060c244fa83950a760d7c3c589ff0b7e281c4fc84cb25fd0c263cb81dc8477430c600416183ba0c242e8816103d72aec55f87ad155505861d3835f072a164c13f857301d22b4453c8825218616b456187d909561a92074c57307660e542c981a722f21d847a7882910561ec426084cb20da419c82a81bb156a1d4c93581db0d161a4435e86bf14e2419c452875300ba069c18c81610e1e08ec07487c508c61e7c4e5855107f607ac27f85f8874f0d7c1d3875706ea0fe22e8c3090ba22afc5428abb039a25a437dd08b1555174618481dd0ae61bec5458ad1039a0f044b785d115611bee2b986fb039a2a3c419c7a715051bee0b988328cdf1e9c4b344ab90f61bec1d384ab11f219bc426894196f21d32184c78b03bb05cc0ee89ed128207741848959146e07345148603145d25060ee8a3889370d7c43d87250b161ab4355833b08fe485c3a641dd861234fc0b981dd140a27f44aa835f0a7614fc0e689ff13ee27d447d8817103248d450141dd893634fc0ee8acf127b2b4c3d38ab283bb126c18485ab03ba1d564b7877b12cd126e1af8d3f0f2625043aa8a8d157a0ecc29d853f0936205c54c475586be250469f8755127925063ec8abb102e14ec561493d86be24f429d853f1282205c616877b1871250660e877b183d24f661a877b185519963c981d486130c2469f835f0cca28c429d853f146628ac40b8a3b116f0f8c51746658612164c07f88b7127a0d7c2c98d3f11da205c447866510e21f6245bc3090b2603fc45b893d870214ec490cabb120e2af245bc3091a7e23ec3328593120e2b44288c3e315610c2607f8d3f02e622dc1848ae90a762bbc57584d70f2623ec579851115c522de07f835f02e6281445b8a031242281a49bc81907b523ee3968b4c916f27f429d853f070227dc40bc87b0e4a162c40b833a916b163c4fd46659566199453d47238aee28e235bc97918ce2b922e8c4c301b62ec224ec16310410dd6167912103be038a184c5ab02e607520efc1ad0d6d05ce0e381c9079a077c1af87430dfe05cc07780f101c60c241ba849d116e1d34391878121320b0c154449d86be077c0e4849d02e71bfc3a1835f079a10dc0b9818f06ea0b0c7f2449d81de03c407192e083bf077c0e48250855b17443a6412b82561272123c0950345077e3ab83a7055a0b3c0ba8355224233f48a882470432038c0ef42ad83921bec45a82ad196e120c453c53b12d10ab615682f1055a32dc0e486fb116a120c29d858d153e16b4434887320ce1ec4539883d171a1d2454742ad83921bec1af83a7079a12ac45388f905860b4415680ef01e2083c071830900864b8245ac35f0b4e05dc90c88e102aa49d41844229845208d47ee46578eb20f3c60a83a5056a031445a91d30cad22d61d28241056a031405e880b04f2181c45a80268a23144434b8ae691ab2afc8618a7281a3034450740bd848e03ac23380bd015522f626f8f5c916b03b4156487d958a33ac53d44ab8b9a173c2554717a0a61aba2aac55524251bfe37f86f10e7221f20efc3cd03521c5c0ef830690fb0cec694480b856a09041d291d8854f2ebc153457180e215c23c2c2472135156e56884d70ab517462e885cd0e6d1dc61d8865911f636aa363c5dd1565056e0ad86c70252054c08689ff158628cc4068aac821b054c08685750ee22f9c11e815b039a259a3b8c15b021a054c09481cd00921dc43c7895513da49cc502477193da281c50183bf0f0904360ad81cd02190d5e56886dd156104363b8815306ae202c7d1810d153d202e40589d503a6274a405c2f10cb90d5e0a9877110162844024835690171e5c0ad480392e2234c56743579a7e0d5c447865c8ee3056c0a98129039a) (ReplayFast.packedGroup 6 0x3c43e685930ae616b41d985ab04fe1434414882b20da419c400881120aa06ec0af80fb20ae0c640748ab5012e0d643be90f903461af41a68b9681f72b449148ab081ef04845328a5f144a15cc1ca8f4f09822972078c01902fe029a077c3b51645029e00c89ed140627ec82b87ad140e006443590750f161a62051ca5d14ca4744534409d82ba06ac905407986b205e41e38257004d01ae5478a831516493c4fa40198392028c03c83d10eb2071c07d81a9024201ac49f81770e6a13b400c92a307ea01b44a186d501ee088405385850b0d01ae04e81c710a2071c402812102a20eac04e81c7019e028c03c83d10eb206a42d584e70d060afc802806b01de4aec10d80f10f020fc4805817502db14a47b340f18c4a401a077cded1c19028e07d807906d602740e388510b56139c05180f101f603bc0f0812102a20eac03c83d1100a05b40ee809503de0d241618dbd05aa0b641c1862f1b0e064419d840d0a39077607880ef03c20f443ac81a925c249fc87d840f081a0a8401392b30675064639c83391a5105b62c6809d1f4601e42d6886b10e61ec43a1853d0242296453f863b03ba2e920a8c78b00f1028e03c893f0ae210da04ec1c901f601e41b580a3013a071c03c80fb024216ac46f816c814701e407d88df0b0616a469483391086028c28e851b082613bc19d40a382a2063c470409d80f2237c2d5812101f6071c03c8d2907a21d640d4809d03da15c421b8bab25764a8c193840722a6028c1b982db112e093410090c1033a119c0c8833e849b1da422d8cc7033a0cfa051c0a3071e43743b68dee81471dac3b480a2813b03ec04e8078840337bc87541858b06146c28e84f1082a23820b6cd2907560f443ac81a905da07b4051816d086e4aec3a182da82db05d40b640a3871e093405192b4813b34a42d4809d0257063c0ab815111c102ce2c1856f08ce0c9204ec6ad0d560e1404e83730a3a3e4c209833a80f3072407d8079038e120c2d3817723020b5c059812b030a0bc47d1870b0e5a4b7432383bb14d506160e382d710a20802059c1c905ae02cc0c2812b838e01e4241817701f6169c2fe815702a2238409542d781f6071c03c88050b0606a42d3817723021bcc3ae8465238d09660ab8415254e455a059c1c712e501e603c81c710a216ac27380cf035e072416b82e5016609645528951146d09660908259144a246451642598f5a096454e42e5a18a28ec568825915510b5e0e481c705ad086e5588aa5146e209c567418594762ad4554882715a502ce5408a2915162a0c33180b30d2e3abc0c28eb0840325cc4b7895912ce258493d896483c728ec568890715a501e60e481c700f204ae16b812903c60e4c1b283db1052419c10d820114a501e62d580fb038e01e40e4813702ea0b541ac812b05ae223c17288e10aba0ba454583b51dfe2b3c37c90dd0a7a101c54b42e98b1a0ba41848723145223f45174309920e2acc3d68a8c8257160c00b801502ae105419281a30aca00fc04a812a85d303ec09086f9108623842ae90dd080e130c1748a25259228ba174c7ad0a7a2a42172c1c905ae163451d8ad1120e2b4c37c884311c2157486e84070a7a2a6a16bc97312de25644b387ad12c1086631691ee826f29f45138a7914d61eb453840798392071c07d83f900f204dc0f1839305ae0864100cad1051a2ad203cc1c90b561e6407d81c707f2048437c884305ca01e42ae84f111c101e607d86f91086071c1fc81c90b0604842d5851f23f2145c100819d080e13a403c800909ea40a4174853d15360b5c53f42e5908607240df8197031e0d243c2851d198e0c24463848f00120b9427a902883c710fc4b0413794a6291c5118a4f07321a5c16b81e3026e290227ac347098714f453f43f9824225745348a2514ba29941dd91af0cb6198453387971d86295c1c8905c87bf1be404b86e5080e137c5a48675118106de4d584c1135d03ee07d83f9036e03ec0e3896909ea29220dbc1b707be071c402858d01f606dc0e3896914622aec48384458f162af217dc78b151903ee0db82fb127e04840e483d10f161c9448283ab17d60c9c3a180fa87bf072449f81210f160eac1e887430b161c9419380fb17d50bee0e381c905f50f5e1d7876085f714ec24141b7836e071c5188abf12d20bec0e48a85076a45e4414882f21b621241eb8969079a034c55580d509860f7c2a5893a85f706dc17d83f983922a1217dc1b7156e2afc518812114be0ed419e917914e620a41ac906705f64c121ebca4919162aaa17dc1750e160f5a0dbc2fb036e071c1fc81c9087f2a3c31c8a4087f307244b042fb836e0d9409483930ae6071c222821905f63bf41ed84c30a7620a45568a47145e1484403914104721eba1b2c3b1076a294a17dc219088a0e4c2b98bbd111e3bf210cc97312b2259c486895a836f15cc0e38121079a072429d848302ee034c1b283f905f62584396857315060f7c4359075182e2a3443490db01aa2e6c10c81b715010bee0e381c9024215cc1b282fb12b228ec51784c312290bee09081c70ae6072429d848306ca0fe4222855105f6259c44786fc85f715cc5a383cd01a605dc17d8829105620bc83390751092495460b843f0e1625c44b28b9b04310bee17d89568aa325cc55a83df10e61ec42a843f9824215cc0e48365035e0fe453590c512c2)) (q (ReplayFast.packedGroup 6 0x71c4fc4161898223f439e8a52823f006415a8241038e047c0bc872f0501047e00c81c707260b7408f8a0502c2281c4fd858f20ae4cfc435887313f241d43d880bd11ba3d1c31d86db13e6210c0bb4161838e090a08fc241056a1cbc4fc8243140e04644fd8b3113e504360b0810d04ae2a9408f8019056a043412b8aa502c20624567857714ca164c1048a79096a16b450e88730696247212bc10d02c20624567857714ca006412b815307ca2ac212bc0c5072e0e9415a82410cae2e2c8e9827315a2196c0038c5b163e20c453c418994ca00645cc8aa50312047e0a9811f1561062600c82b503ee09ec56885bb10d20782086c16103120434265825702a60dfc23a42578b2622e4435907509b621a486d857509964b6406a8019127a494412c8ab2821b06240b0810d14ce180c52e410d8312058412b8153021a17741d98475153a2acc25983190aee1f04458865b0db6364c3a742578766164c00c82510cae3e8c3f5839f1df906ee55984a7156906260b08593031222e40dd815309ee21a483681c70f1622820ddc1610766164c0c488b910d2095c0dd42598d1223d20ddd0670375095e00c857509964b6406a801b03ee164c45c88730f6215d412b87a70d65095e510874914f9062600c818914b6095c0a985dd1539095e00c82b503ee09ec5548a6f07d6284a0c4c3a9018a19ec5c581530bba2e6452e4161838e280c4f8825702b601ac086858d076206241408a05072e4cfc458873d13f21b6c268816119b227da0c4c25700d600645cc89f909ee062212bc01904ae28141cb825913f222d499f42598cae129c50342578032090415a872f03ee05e4503824391fa27ea0fbc759056a0f3c0608c1503ee1e6c32d867708de015483240b38eb2169427685fb02e205ec0598324836b21ac43990750f6218ec0da422186aa0dd210dc58f095d084e1d8828883c7167410940c18182202a086c523021905d6127817482b70b740ad408d817e090a035c2dd011900e601c82ea803305d4110872304362564517806b02ea00644f683e30f2628ea0bac25704b201ac3cb859302ea1e4c0f1417584ae09642c981750aee241c288417580d61e5c12b817504b301ac3cb821b0eaa25c20bacacf21162aca0a1c17504b201ac15f82a104361e4c2c98573028628dc5a58a38857f1e2c03581cd04b205d40a18a3b0ae622da0a1c573133e050c4cd42a1824228920bac17504b3006412c89fd0542164c490806b0f1e0964150801913fa2afc37d8aba8543096410d896884b301ac3c9822104ae09642c9857303c60f8c150890715610a8612c857304ae08842c981e307c62aca12cc06b0f26086c12b89730ae619bc4b742578436088412c801904ad09663c9806a84af15a41d3424da18a0e344ff423d8d462572110c79700d5086e0e6806a82c305844ff4201a39244320f4c92516f906d653d8c1714e501ae00c85ab00d607520b9ca8f02a3422c54141438f4e266209bd06d20ce24e2053c0a714d1047e2ba823c81a3057c41040a783d22882035c0d10b26029c00c8a2900d62a2c3df887105f503a62ba883280d72a3c54585930f7e2a0c03587a70d2e235c2a5932681a30544053c0a701a203a45278a3706f21962074c0d1014e047c07440b3835a02ca08fc11f14461774517411f8b26143441788491172047c522880d1539047e286882920da41540af882b20ea047c1ca8593003204dc0a185fb0f162b120a1d06d0dae245c45041378a1a20ac83a811f105241b482a880720ce14f4675813702860ecc2c983590f161c9c52881b51565050e0b983df14d904de294930502862b4a068c0d1026e029c51b8aa50f9a078644a8ab082ef1c9c03c40d1826e029c1d980e9146e03440bb81eb158505de1ca853d152e1e2c26f8acf0aee2494462917881a304dc51b80a7024229943e680bd0b2603a456881771586078454b8ab10a1a12ec41585ad102215dc0688ace82ef243c13f853d152e0f7c1ad8ace826f029c09b8593024208045168a2502ee22e2100c5930a1a20bc42488b9105641d408f8aa7153a1eb40f6c78b155107ae2768368826f029c0748121026e07ac3918a2502ee415c51741eb8a1a20ac83a811f15661434414906d20aa057c4159075023e20bc42490570f5a2b4c0ee85fb0ad5077605e85230a7a21f454c83590e4e01e426f8258826f04dc0908a25145e4b243c58a3a828714f4294930503b904de07480a703d61e2c09083b30a1a20a483381bb028604da0f0d203084607820a1c50d105620441ca83df01a20c647a74137958e493c55640d187be0e542fe8b9f028604dc163834724e203420f5c50d105241b482a906701d214f429493050f1607761ef8a9a83771e2c05140a78032280c00c81bb076a281c053878b050106ee00c812113e20e4c1ed88291056419c83a87df073a06263c58a0682f315d44fc417787261dfa0bac01913d905761de80e509762ec20a8c01913e903de83690671262491a074c0e900322dc451489f515162a0c3bd87a707f62a32078c347093903a607880f701d228dc5188573145e415c3d3886b147641d43c58c17147103a607880e902a22aec286882b20ea047c222415181ee1f342b9850d105641d460b818920ae1e2c56740e983d603c407b80f10f9a164c2b985ad072603a4149835720ae03ee48b8ab481d3) (q (ReplayFast.packedGroup 6 0x649578ace821315cc632407582160c6c3f288d9031249ac06c8c8720c2252c3f080910cba134c0da84b30d3e1a843a98593034e05d400c88350e1a14943fe845f00ea19ec6908c4680eb12cc83a810917fe2fbc03a8924821341d41de846d034e200c1cd87650212076c08c41b5a0c2252c00c81a9906a14ec632418980de0624568414380de31dc31e81428313042c04888d3043e15cc0bbc15700de00640b0d2af15a5055e0378abe8217042c4d782af00de0f82085c53300de279c157806f03a6277a048c0910216051c0ab8bd321162f3a0abc11f14961cac07b8868828f01bc529410b823e01bc18d82ef01b21f843f2907511b2042c3af8577043e0e0432e8c6117e6253c643926b073605d438687110d3e1d943b381198dc22734096410b86361f9446c80d905de164c03780e920c2321c62f8c590e161c4c29d853d0032302c2318c4506b21be42c291f3124d03a6177806f155102462c9809101d2054c4d7894d135103a64b280910b2603a427b811881d301bc4ec89bb129a279a048c95b021602443cb80e8826f01bc4b940918b2601bc04889d9136a28644ea4091823e25ac2c98575026e13dc4db80f7105202444c6413780de26ec48f8bcc821701bc4f489e509ee275a074c06f139227144df84f7134901be3ac810b01d204841e78c15026e09041d28147035216a46ae835f0dfe21bc10788e1031e246c19d806f05320ac209bc3a506aa077c11082cf23fa44840fa40e9803600640b0815701d220d412481371dfe0ebc3a18a54811b02341a4416181d21e2c533415781d21e4c52b410b803603a4094813681d3051c085801b003220d4074874302ae25bc5588a79128a242a0abc1610e86006c00c883501d215dc3c583930b1a16a42d5894d02ee135c3b0810f0b5a0ebc32d81b514de05740c888430692055a0bbc96712be251482b41618036006441a80e90aee0e4c2c6816112de293c447873c82c3006c00c883501d215dc1c9858d02c2135c3b0873d075e1d0c51f41618e36256a074c01b0f160e4c2c685a915662b3c4b8828d14a21d0c53d83af0ec234fc7d1853d032203a497b410b828e1e4c00d8019106a058429d878b063e2efc2c685a90b562a2c3df896115062a144a6810f0b5a2a0432d886b02ba41d43b286db10860d240858a4102af04ac0c2410b8b1a16b443688a30f9221a486d85830b5206a43c98759021614f40ab41618f260bea0aec08d01424b020abc40714fd051e00d81378f263b9208fc04900310466552896f149e0bbc501410d906a0062085c69b0216086c36280ad08be196c6f7856e81f7137c0a340f1a32a1e0c60340e98256331a053c0a7147503464618924817716a42404097818a025c26f840708b222f424f8b490dde174a048c39321a1006e0e6801b1516071c4fa8091017603445df8a8d063e03a42c9894d150202f4541905710d221ac8369075182e1d9454286db0166210c5438ceb02ee29aa068c0bb0036071c4fa801901a203a65208a8b15061efc0e9869b0a96078a068c593056a090408c872f15061efc5358a8108c222541dc857510d22ec486d8bb68177006c0e389f515162a3c05d8a8f01a212ac52040d180322a3c15a82410e5e03a454040918036071c4fa85931516006452b809101a22a042ba84cb117221a4435906d108a03c4546933f0cbe0d8c5d881b901aa057c07d815b19d60cac53540fb874a0ad4120925100aa2a0c3f6836f015a181a078c0d11502295c00c81f702a60dfc54140d194ae006432b8153080a1c1c41140918036295c00d8a8f038e27d4545809101772efc419409180362a3c0e389f50b262a2c00c8b99150213dc45c8a4110d20ad413d85ba8037043400d81c71406047c56780fb01222a941c98ab1112a21cc3d89289069a2872048c3930122293c55885771eb605743f08a9720ea137c0c440918b260e4c05e80bb157602cc56180f114f21c9c03c8a1d0122055c1a680d1037902ee00c85770a761b8c29f8ac30e3a2a5c2c58a79084605f41ac80ba81f7006c0e38a03021a047c5678ad102c215dc2c98393003203ec2d6839f156212cc2bb84bb026e2a5c4618189924a305c55d411f8036071c501810d00321e2c568811f02c30d5c527411f87260ad4120872f154a078407dc869104a379453c401b821a047c07d8577003605843638a5082c3043408f80fb00363e8c69f8161031202cc2b541898aee3e8c69f83b30b260e4c3ea8681069a20a4410906d02be07720b0c10d023e03ec00d857715a64b240dd401b821a047c07d83930032006c3c585730aea164c2d58189116609f433e8a48803700642ba82b504821cbc0f68019056a090439785750b262a7415a82410e5e0e4c835869701aa475400d834714dd03ee2c9839301f605841218257073e1cf212bca51129a2912121c16101f61ae426084b307660e4c149831915663d5c458882b0dc641d44928aaa82c303ec1c9816100320ad41d98593018a1ae425984c106322acc04b87f10ac105fe259892481f71e2c07d4161873e3d3a07dc593072605fc0b080fa8313291448b8aa881f703ec523417f80320ad4120872f0b260e7c96c85ad01aa21cc00d87b10c7629c447e8a7c823f047c0bf81c7050105fe3c5811f0aea062400c85ab1166071c13e817e823f043408f8393038e27bc28c89fa8313) (ReplayFast.packedGroup 6 0x29da04bc019039e298c00c83590216071c0e78025021a03dc5008a1b07660d3434082fd10562ae483a84db1546025c5a740f7803228d450d80f70cc20d347fa410d8032071c0e78a01155e0f94526410b8032073c564410980322a5207bc01914364b4c51a40e98032298a068c3b50bb1028e00c8c6d18c62fda043d1d111b61ec441b40759fe63fbc21d80191fe63fbc79088650a0e4352037c6a7114901ae2bd9234809300640a6401b8866021a00cc5ab00de0064090806b0022006c3af8798803703440518019024201d4035801100de16ac00d8049107a236446d88490f621cac3a48799003204845cc8a128093028c0688019024201241e48a7914f62e64537857511fa29c200dc0d101460064090801b00920f2403a82af12e225bc4af8b990e261edc4b240d181a215dc0518019024201ac00d8049079201d40088a6b151605844b040d181460064090806b003601241e4807500222a345358a8b12c22e641dd871309ae158c54040a3814603441cb85770032048400d8049079201d42c6806f12e629f41eb8ad081a30064090806b002203a2051c019024201ac00d8049079201d42c6801100de2b4c5478a7d02522e6408485ad10e61ec43a48a208093006400d812100d6004477240198036012407b801900d603440e480a30aee2574532894913e103de06880a3009229942538a568147012453387970092295c532806f14d2028c00c813714b615d41b640a381461d7c06885910092297c31e823c8147012453380d10b22012452f857312ba299426b85ad10d2419c035806f01ee047c52b83b5014503de02485910ae6257453284d70b5a21a486d8a5b0a2a2972068c04900de29a2024c01b00ea14f400c810d00d6042c087811902860e6c0a983d3078a0acc0e480d10aee01d42c6806b0032090402485ab111e16b4434886b20ce03dc0a39075140627ec3b287670ef21b6c32d870b1086057403c40d180d60acc1e285770482258c4aa86cf256212cc068414392e22b3c0a181c90a15050e18f8a8d20ba2aca08cc10f00ea14ec00c806b1a7e25a408c8a8503922aec4a489fc8233046455d410f80ea16340358019048201bc4b98ad30aee0e6c0948143021e16b41e983c505660e8432d8869039209e48628ab521b6470406d8bc2828701bc5478ad30aee1542085c0750b1a04347d1810b0286055c0a981c905e216b443480f713f22534501415780ea16344b2894d12dd050e03a810b154e25c4395886910e603dc3d88a0503922a341da8681143d042e037810b15a504363cb801b021a056c0ab801900ea0cf41da85910286257c53c92af16be1f2a0abc15b021a055a0b0c3bb0e26135c323415792c201bc00c80750a7613fc54288d9255e21243958a80821b006c086853d0a76056c00c835902ae0e4c0b08abb20ba2aaa0b0c3a90b0a1be4761859b0ce207948f9874d0c4629d20abc3a9150a055c53f415b8036056c0378a7d12e62a3c1d7806f003201d42c6853b157e4abc56881090f95056e037801900ea0ea429d853d157e2a6c1ac81578df23b0c33b867103ca47cc4a0415380de09420a3c06b00de419c958824c82870cf44af8a730ae6046453c412980de156a08fc3a300320904459867b056649a2048d0c3137901ae03580758032006c41a406b80d60724035801b028e02440a980750252006409b811f028601d40db89af055e055a048c0750e52214404889a5135e055e43b89aa82a701d438a414780ea051a0a1ca51149e15dc08c411f80ea2902048c0750e52024208cc591076a1f2a048c59100ea01ac0948a41076a1f2c527407582a6047c03a894b01fe01ac0948019106a050c1c98091105620bc83a88490e5614f429d81190aee16245558a9d02fe2a4208cc01900d604a4048882f109201d43958591077e20a4833877d0726245c4a58157141216441c989170231055e07f81a88287252c541411f823e01ac0948075003616441c9891712dd04de03785ab1225047e00d896080eb01ac0e4801b003220d42c6817500d604a403a839b0aee01bc074815b08e22f3441584b320ea07a400d8019106a14ec0ab410b80de006c3af811f07021634554894d15a101d60ba806b025201bc00c801b021605841d888350b1a01d409b87cb028505d6035812900de006c0848019106a163408583b102b62f343e584cd18c1056e00d813682a70724035410b80d60724074410980de15d4554406b803601aa074c06f151d01d60378573157d01ae037806b00ea140408580e9021201d403581b5050218dc4f7410b80de01ac50340e980d601d407489ef0c6e252c2b98b18821301d403580e913de05e431b40e980de281a048c39308e101d64aa806b8b2601d409083a500d6056c04880e906360bbc3f288d90a7614f408490c30216054c1a983fd059e09b20a9c53b1575042e09083a500de302c3808462821301bc56840e992de024603a806b01224184469821f0ae605dc074409182b604841d28091026e430c380895e8123229c0ad407580ea293c086810b021201d4048818908da061c0ba84d72186422c1e0875302a6164c0d385ad0c8e2ec43e587d310d2035c345906d248e14ac42087a3047e294451f8a4107360d841e1832c8313062404881b5a55e00620c4c0750e2904260a380758122042c0c4894b20c201d408485770233))))) (q (q (q (ReplayFast.packedGroup 6 0x45b425281eb831e3c22091c64f024507a6041831d237107960f681e1028600661078251003215ec0f283b3246a05fa0f2c3ef02f1006600c8251196e0572091c6270245077e1638322835706b40d581ee83bb2a7455885d91565076e2ec8a1e83a71e0c55a40fd8afe03f20c8c191037507362198634838310cc0ee41b98866076a0dbc433080506d621983fe835310cc840418b8866074a0c4c4330c7d042621e810880ff01fc084407d80fa04220c3c4bf0211058625e810882a71354084414d8886042209bc447021104c6220810881e3070407841218c2e0732043c3b5010d047e22381d281ff047c4e340ed8a621b4a069c79505b102d61d780b48187005447840bd8eea1862051c5ff06f900463c88010813f10d408440118022027a035c28903c100461b580110f26027c1e880d300d61d0c0f4406b813e0354090806b02b6050c48286890f1600441ee88291056436c83a80a3098a12c42a784ac813f1994035c1210e4a004400c806b013e03b43c9812b0436162c3448143038e03fc0a6813703e606dc290828b173e02f406182a504ce0bc4098414d8766004410d80e90e4a1e4c09585a507b620ac83a8c1702ae20a483683b30b3a06e46dc815c813f1e4c0bc814d043601ac04f81eb02aa057433f810e829b0044074409f8f26004410d806b0b161a240a181c7029a03a40b084db1186233404f8152829b06a40c3814d0312167425b84611f5e43f4254415382a606d42ce84b711fd03b60c580ed042e0a62035c1ed00d607820aac57b02b901ae09081c700d504863c9817880230d7c3c882210f261e440bc8791038e004424d8120825f057c249412185b202ca008c79105b21e4c00888170442071c0bc80b383c201ae0a380b3037500463c8822123060bfc3c880110b4a04842c586ab08fe21ec19d8725079e01ac90c81550e9a1e6c30082a680d70b643a691290bfe050c084812f04fa01ac0ef81e520690c066f4918085ff1694392830106e20bfc3c483190e990c0647687910f261c9418d874d06023b5c15d854302190c6e2d2872506321e241bd92eb24810c6640e91f0858314bc0d142bb8576094416043099bd2068a182c359109d0bee38f8b7685e3137c26e815a81b303641c38ad481b3036406d8b4485d32e0434b8b8c8487262c34b8990847f090c11f4183854225ba011c0230e623dbc12d846703050a8680382e905410bbe318807310350bb6297853507d10a8e15183331dad0bae7248e4b0d7e393a174d0070d7e1b0480942e58c6201cc48842d59dde0b547078e7c85c32da45b18ad716d6212c5b2429d853a117408442db88f6232a16cc1ed04410b5e00388752332121474f42d5820a040c70042cf84da3a9c23b8ea8858b22bc0e042bf8d6e255215bce430a52387215ac43b0213042415a879515310ad615a8a7f03a2042215ac2b515361e4408442b5856a0afc4fb42b5856e0ad497842bf8396042215bc1cf02110ad6414906d12c61e0c54842b388364d0420c41f7879e168a0e6d193045645ca085c1cd021507263c98177039207340ad81bb0286422c0ab412980da448a060c1cf0023050c0608759079e30543cd825103ee195c1d28669025202b40ab816103c215f432f836f108e232426d801102f106463c18156830b043c1028146825703a41c98178811b06442d482b3025606140df808c8567064442142b1a40e3e52037cadf17222e240378b8e855f404435f90168543403435e900e85330f1c1a1404f925622740279282804b141c01242938cea227a146c045233d0a2626d81608503409c140902f0d8240b2140d02705021afc81542818d7a409a13ec645232e17fc97c427b874a0b4c378830484f309e47098ee1044a3b6213cc2791c16089c704427984660b1213ac00926164b1c71d40df872e037a139c3711bc109b680e902508f23aaa128c1cf04a10966038927e84af1b8c2af4251838e0ad40a381bb02ae0adc0bc81ed07ca078206fc2e101bd09360ab869702ed077e25e84c903bd05fe12689ed039605fa126c17f04a205fc51b8791049909460e78958849b28ec8458a2e8493440c38b424391c62b943308b14847f199c589400d801a1c64105c38906ee015432d8275041508f68e78c9e844301240ad421f872e48da035c20f00d6087c1d9821b1b1e050c4808160843f07340bc40f7828e02ce1f2815680d7083c0e6817907660fdc10d814302ae0f940a3806b01ee03a41cb83db20ba20ac0bb90750166305c0ae406b872e0ff410f815d00d605fa10fc657043b41740bb421b83da0782107c1c7037507ee47d87ba83eb18c410e414584a60512012c43b217a219200cc019004907b600c81fa83d300645a841e5803215b20f1c0191935078600c8aca83bf006462641dd803215020edc0190a89074e00c8546837b006456041bb803228020dbc019162106d600c8afe835300645824189803230920c3c01917d105fe00c8a3482f30064544417780322b320bac0191211058600c8aa282bb006455c415b803225b20abc019155d054e00c8c10829b00646174147803229320a1c019159104de00c8b1c8253090495f909e82431ccc7af411f8032073c61f41198eb61d74045410f803229da086c0191435042e00c8a8901ef00640e781fb1596025e00c81cf14c6025c0e781c700320e5c5608a010716) (ReplayFast.packedGroup 6 0x43a035c6dd028d018e0318177039205e401a81ed03c20e5c0ab810d0696421c0a14063839205e401a81ed03c20e5c0ab8049037600640bf8011037a025c0b180c1028e03942ab810c8093071c01ac03502ee07240ad8049025605e40ab905d028500d603180350e86043a01ac15b009203a40e48179068e0ebc00c817f0c7620ac83a8035028e00440de84c70376050c3c581e100d60bf4046815c806b055c0e4817902b60124074863b1052201c83680dd032204340e4817902b609fc187804902560edc0c28334803300d40748221006a03a400c810f038e06ec1aa81e503920b64043817703c205e49788829051e03da043c1c90032043c01a80e90442071c0dd82d903c205e40a1812f065500d601a814280c707240ea403580c600d40ad406383da01a4008806280d30b74085406383921e6201ac1c902f20e5401a8157043a0064087878b01764a940f0868901aa1eaa01ac1c9220d00660e481790032050c0f082d901d20d1c3c58177010e055a00cc143039205e400c834b0219006633081c902f21d441d7839502ea20dc10f8829105615242a68d8f02aa15ec403880120ea1d8c00c8035028e0f5411c887f02d6084c2fa82cd0d1e1a543744035839205e41d78837105a228c414906700d207240bc83af106e20b4451882920ce41b4031877d02ee162c01a815b1a0e055a031c1c902f20ebc41b882d114620a4409906d02ea09342c581bd006a056c67581bb1a52055c385868d0d26131419086c9058e0b3415c4035838e06ec67581bc803307240bc8661075e20dc41688a31052419c10f81551b1e152412781750406018c0a38035046e01a4057824d04060062057c1c90efa05dc00cc3cf0552006416140698d121b143be86c3096605dc31986ad0022055c3f18160806b05d40e4817900c619841d78837105a228c63d8395105641d43b188011052419c10f81551b1e15342a4854b0ebe1d441279253016a05ac12a80ad006a0b2c16683170bea49540348111040e089c36480eb1396172c44c87a50d5202bc0b080fb02b504462fa817503e21f9c4ce80eb8d1a055a034cc7b10c21b0c4ce8227226d018e33083af106e20b44518c7b072a20ac83a87631002087c2a6854b10521d4427583d5047221fc102803502d617d416681f10fce2674347864c80b30dc409c405383420a7200dcfab003500c60988e048057380c09b8eac8017002c7a5802d1f1e00ac187831123923e02015c2171c5200b47c780531f2a08d409b800b1e960164015801b0f6a1ee4846885923260a2a015c2171c5200b47c780531f2a04dc0058f4b00b2001401580311d223e4402b852308920024031811f09f62ea47cb85e50d8204848a48f8080c7016409b80570a4e08d442a885d00f61ef440f816525160d441a7810516b5015e17c81b880a700b47c782171c52002c7a580590e7e3e748b3831500a606e4225844f10aa21747c88009211a01ec3de803103f223a40b4820d1f023c240998107020a01cc7488ed3008e1882029c2171c5204243e38f90805b085c714802d026e1d2c7ca402d8e96085c714819d1e1200b40058f4b00b23e540f18f91089200240299167041e006c3dc916d10b222240c581890a121b041588f9b02463e5a029c2171c520674784802d00163d2c02c81b910aa217403d87bd125e006c18782008017085c71481eb1f2204240318f95089e0024038803100163a44083805303e60832029c881042e38a402b8ed300c63e54311805b1f02358469b80711dc60a7c47b839103d63e44084844f0012002c748810708f201a40758053229101a60df807102b601a488590d680d3056c4be817d03a225ac76689be8017085c71481eb1f2204240318f95089e0024018825104ce062c42b90d30f9e303c0db8f9b0bde3e5c034862300e2085c71480310212220469b820d0016015c02d8ed31f020a8c0a48d611dc63c24088832f053e479c0ad838f05ba07443b782710755094610b8e2903d63e4408487b910b2099c0c54069820a01a20f9c7b910b206e4291927e83d7018c7ca8de900c6112c7ca4063842e38a4319827d00c622240f5828880c707cc12882171c5204dc03184070c66220469b907f0312179c2f28f9b1f2e12341768487092a00249078b57056107ae10b8e29005a07aa144c85b22da085c714813705120a2e7c081b90a464522144c2171c5204dc02d801a83e7018c23682171c5204dc7c88251051200c42f48f61216a06a2031c2171c5207cc7c8828b00c63e02145c2ef23910a2610b8e290c6609f6886823506523e3a128c61509c63e720f9c2171c5204dc319825105923c24224800904fa3e0488684a503e645b42f288891f2e062484b82b084fb085c714813704a2112400486090c66065c7c78235066e3e7430a827d20fe06242f282b1212e3e5a13ec2171c5208d409b84490012221c444885922da047c94584fb020e107c0258e9084a3085c7148f9b0bce01c40cb8f8f046a07cc7c090b9239107ce10b8e29026e185c0f9907e842f085c226825084cf141c0f5425184a23e42034c0691da5094610b84531f2a066c0f18f08836b062c85d81b48437168474f4217a3ee086c004888b1f32188c3188f951f020ad40ca8f911e96115c7cb85e50d76048410b421b813e04c47c882951f29085e0d08f8e841f480488641f39112)) (q (ReplayFast.packedGroup 6 0x3ddc09a91c9061e004c778805d00ad004e22981f51ffd000621085230372215c42a87cf224a423403d8f6d00263e9c7bc813523263f5c8e48065061e40f48f082e70a1200040a540138a4606e442a807b211a11442f280330d761b040098f7523263f4a019c5230372215c8928f6d10b6222442a807b08a206240e6822b0b8e184c0098f851eaa3f647df81350f863b740d9805d0696059c064836700663a6413180a48193035c07089c08027019c29191c9061e004c0d98f7b117e3d92009c0c91dd2004c80040c983ea453477940379e663cd47808f370d82179409081b91e32216c44481cd0c263c8c8a68f38800b114401681ab012a114c2108067033606540e5810b0a4600940cc85e90372215c42d90d3224a222422a81a9038200140db91b704de00240328f1a800b148c0dc885b1112115442b88910002001401b80c91e063c6c8aa8056819317a43608477039a1704309866d049e02947458e81117e3a0a052c0c9019e029410741c18a4606e442b90d30bd23cf478f8f131e0e23448e480651d120c3c7a291ff0a0a3afc0db805d000a015a0d4c5e904620b7c01e8fe3031211b41278663019e3cf44688e888333148c0ca8453012a1144016802503363cec7a0847703323c440f682de8333066c291819508a60254228802d004a3cec7a081a91e8611dc78281ab00ce182c0cc41a983da17b20cccf410bde108429181991e3a0c4403081b910ae2154869807b230a06a2012c507004a00ec0e0885721a61f3c0db85e30bee17bc7be8fb523d20b740ff4201823a2d645ae84c5130d07b685d81b883bb07ac06e8201031e1cec8c041d38e0a11a207ec1e901fa043400b8b74830f1314552416182c2061c4b74191839206b484e417f82fe259455284c5184105fe0bf896f096e27020bfc4cf097230c207cc3b30fd60f6c414906d1a5a0772016c1cb01f6196c0f0801101f200b40bf8b07165e2ccc1da91af164105fe016801103c22b4c1e0802d01f2078432d8acf235e2aca016c0f901f6196c016819102fe0f040f592f110520c4c83688bb0af61e0c2768aaa832300b407c801101f62a3c1cb8fcf105241b40e9402d8022072c50381ed039600b432d839722ca0ed4414882b0626419c83a85490afa15ec3b1925513fa27e436d870b0402101c0c8874c82ff054454540f983c203ec085896f002225c44b08973072e41744b340f18afa25543f7896081bb13b410e40b581ba027c0a68e54812f09d413c8103020a38146fd82271bf900b607d810b005a02d44b7865b002225844b9809712cd02d6085802d12de07ac07881c9032e06740d08345039603ec90184210e960a740bf84870c0a126420584230c3e046401381ad07d2471c279808b022619cc32980ab01f212441af830512c2070c4b982c30c9626044c180b512ed05fe14e875703d6108420584230526177c17941119dea04dc708402d83d603c40cb819d03420d140e580fb02160044102835906be0bec3a3874b053a472430280cd0226044450783dd105a228c14e8499068a05fc11d84210ce60b0c01682eb04421a1c08380e68477196c11b86c90d8a04dc14882e882ff05fc56f423782a6061c5c24111a21a09d48d886730842054c08840f1832e06741a281cb01f6042c0f08011040a0d641af823701e205ca11cc1db142505ce5328a8b10322aec17e8ace81e303c40b981ec81e30f7440c882b20ea23741ee882920da03c40ee423792ca25bc4b98961076a17644b840e79e4a039c7b342359d4a40240838e5084430abc804421f898a2a72046c08d058502a60f58fc4803302a400c40e581ca006207ec0fd003108768be80188437086c00c421785ca0062109d0d70031083e8bd8018841b0acc00c404f809e0062104cb7b0031081e49a8018840b0fb400c420389b20062100c89d003107e6941801883ef205400c41f3a2b200620f8d0df003107b6433801883d7168400c41e98afe00620e5c1cb0031079626e801883c31e5400c41d58f2200620e8c5b50031073e2d880188393160400c41c78b6e00620dfc137056a391a0dec1f7003106ee8f791490555064600c85a10e7e0c020c2c23b186d024604889c882ff0bdc5c2417980ce448a0bbc2e1131105d656c84cf15bd02be057801882d700f45aa4165910a183c658415d8482468c84f415b8e96055e005869d044608bc71b4155872e0ed41ec91d5105615246cd4149a226051e00a9160828701b488540a98152028486f41398c0a4252099c18709c101360268246825f38340c1412b826e04c472441239c960534801411f851a4ba2088c1871561043e17b89ea821b04346e28137195504360a68131195d042e0e7801881f7074400c40f78b2e0ed482d925481d7496c34b88ce81d332846c28107199903962c08e2c81bb40640848e5681ab44f488584a2818318740f440bba38e40fa031c37d0a2600762e68063003a10b205ac57b11cd02ce024905c815f16dc14e409782c24972046c1cf03c9021e7a88e23044a3d62035cdab126d01a613682db059d018e2e7841308d501261ca817e806b3da40988f66803301a40248035003205fc03180c1039205e40f680b280c701a403180490376055c01a81e5003205fc0bb820900d501a60e48179009206ec1d98157006a03a40a18069002205dc92788db0f621a04086406380c6) (q (ReplayFast.packedGroup 6 0x654805852900690166085806480770a740d0819b000200ec7908f270456452478a403b853a06840cd8059053a066c037807b1ffe00ec28381b5031611dc23c8857201a3a84869811b036e17dc005407b8002078c11591491f7d01be7fe900303c63c9202ccfef1fe6078c7904045853a03348e48059005a011415087d11439011602c802d03a2072c0ea810b0c52027403791ff008901be0ea8059013a18a40e5881903a2073c0f0829d019a472408580fb00de082c24480c9083a04645d98423238e2f9435a874d16da0d140e183d9017220a43e8800b13d601ec05340c983aa42a205cc10b12e6192c4aa409d853a42a420f406f853a03348e4810b1c1a44344ab405983a2073c0e581e103aa0a7403790a9239204a404e8629019a107c02281290c52042c89186b50d5e4c3c02c8244813b18145d480b9216201640ae406f81f6042c241829d019a4724037809d02161f444ab409d8cb6015414e8605083e121c5d98ba9019a47240748e0d046a1f4400580c9013a01b450e868705d6041c073813d031901be1508a650fa201bc1f98b90820701c40e5818c81ff10bc00f926681fb021c2948e751fd608947dc40f3950227e455487eb0dce2c5c1ed40ef92ae076c56c883b16fd01e694c91c900f21a1490640e183420cfa06fc709029e038c27c819081bb1a0c15f823f1d5d03664b7896b12ea261c4c889850486077a06bc3b301dd033e10791eb1bd20182064c3e9083d0306599859d18e502ee0878a148153042c24140a581f62582027c04f026e021a02bc14d00ae04c42948e22813f00ac5d681110a520404710403184ea00c413c409b80e2444a04cc1cf092d021608580cb0855020e000829c8063040c082803080fb270c07f898904ae26ca03dd06d0b3e16ec06c8d0e80ef2eb408181071c2901d65e4843080d33a747038eb716ce3a32032c06900ca061c4b240699562259c2678a9c80c701a407d806280d32a9410f896480c7018c0328ab080c7133c0bf81cb00c5019625b84b912dd018e4b2896f096e25fc06f89dc809f387c15a8e2280731194233808b084e009a014c1c90c520922010c2c30dd60aea002c003038e027c0848e668007013c01c806500c6460c03480751fce076402d807700fa1e7427e900d23320084477932d03f23d0475a84291cf205047d2903f0c223df477c802900060c7409a809b000901de8c18fe7039201dc085814d2082121401f800300f639e43c685291ef901ee30e80770a4607ac2b7852f1efa0c7404187f722b6218c49785e11e8248c4824407580d2013c01c806500ee47ac88c8de9002a4ba4030821a80d300e481d86231bd23de48f5852300c6460c7eb804f0392019403b8061238e000c32286010ffe3e9c36682250181018639f825a809f00e4032806300ee013c030814d2069018608584e4809f24b40f58061041a005c00a842d010a173420b8fc5009d01966ea8dbb0bfe0f9a031c0391cc24424737403980ee18cc09b8e61196a042c0988e67007239dc9188e1b00ca0724242803f2306000c71f80630a4607ac16b856f0f3a14bc3fd8e2480cb1824475841b002e00544968085015100e60988e67196a01dc01c8003266600fc316903f00c210b400a820c807f072424280ba807304c4733810b196a18cc03b86cd0072072424291831c7e018c29181eb05ae15bc3ce852f007e3892031c78d1cf214a47124039996a18cc03b88751c6224a427d91830f3a00e470d892d03d6018603187a080bb015c82181371cd9015e098814d1ce9011625084650d5d00fe36680c0807b007401bc00121e1007614e801d028e446200ec929125a003c27681eb03d204342b7801d08360df400a80fc8067058411b898a80533f9c77c8285208d00060008025821601140338ec08027167409940058f3e1fcc10a4001832a06840cd81cb0216148c0008b9f239200140098f291ee63f2c012831d1efe4082012c0611c563e7c0eb813500ce026401f8ea7005247843eb87db0f3e1fe404d8eed01e6100413f8033203d004e002810b00ce000404c803f00522e7c8e48e2b033606540e58523002600947c28f4d1d2607640308135062205a43eb87db0f3e1fe404d8ed501e6100413f8fa90067186c10a4025821603ec0e5819b032a00045cf800501ba38ac8e480130022009411882230b7a3f52012ca170a12140c50781e1103200944588b92804b4b9c50f40139e023c3478c822306222832002c10b00ce000404c803f173e4724715819b000a16f40e382b5013e037401680091e76027c28382e300263a6c0a28fde8027088c50b40058b7a000415a809f03420822000c067032a06840cd81cb0216148c229809508a200b40008005004a3cac797847700263af401980a500ea093c79685e908ee098c78582df007a20e441f88930f5204b47f18f31117e3c5a019c1f31d0a040c4b240139e5e3cb479586c123fe07cc55240058002114401684530342072c08590192036407436080051dda47fc0f980691549001600081a108a6406c228802d203a17940cd8f29032a3dcc09a90190d82148c02e81b900ae216c18788892392073430b8fca8003114401681ab012a114c0ca819b039603ec0858523000a00dc0008f77026a004c7ea831100c2015a009c523033606542298451005a001401b810b01f6072c04a81ab0002) (ReplayFast.packedGroup 6 0xc005803b03ca0102027c3ef0119010614e80011a7500ee22581f108ca2de2005c041000e00ec07d804f011a002c9028055811a4432027c08d034200048a48542808303ec001844b0c4600ec00381e50392190c0459053011a0104021c02d229101062de815a8077000c0f281c900760104311867320a62de2020c03b017e03140638007000607940208067004e03ec0d0819b0002072c8a4817923fe150c010826b06f6273c08a4041807601ec001403b817e031c00181c9004a102422584890072452401d803f82ca069444182251ad500ee01280070006112c0e480c7017e10242448039229211cc203803b084a073c037403b839e072400181e5018e02fc01284090896122401c90e9004e001c24c91490f3a09d43fa8e2708e603143c684070ade0bd409e813b027e03f4360803b03c22a2c4b78ab107ba0bdc886882b0576097c83a83cd11b900ee00383a50e8e0c2a01cc1eb0842108c08c8af6803f07240458673265d001e01c8003003e001c1af80cc8073000c0f2801f00a6001a00fc1e50392188c225860101161194829811b0425001e085800303ca001c033844d0086000421885cd03fa005401d400781f6001c00181e503920a7402084070812102c06688e508723f0c6788089074a09742aa8e2d0aa612845b9845f011618a43168421084a120c8958db51bd60eb415d827f11523ec40de829b25be038c0af81e1003e25bc1408031012225ea00fc2d5003e00c401c81a70b320a1c674835d030900e657d8713161100c61a5802f07b620a48368ce913e500be1cb8a7a803f01dc034401584ca098c0f940038216000c715802e8007000c00a801f000200be0018015015d007e8c190f1207e39e407d810b0906013c07e8529056a04dc7314015838e000c05880ce80071f1c08580252306007c00186291f4a43dc0178015007200fc2398055083a00c47d2405583d6104c38184ed0232125a01fc60d233233c43814039a1ee00547d281eb004a460c01c811705ae10e409288ef03f100e69a8848521ee00547d28025230611cc10d841d006300448544003838e007c0e4803f00061834066919919e215542dc4003807e00948c18275001e04c40a68e71007200941fb80030c92460c13a86bd029a04c471e861b1c5e17c4713847303d6065c02a852d0c5a125c186803112dd015613a8131010e07ac0a68e2f03ae38f402e91810a720c742aa893313b6157a01fc0252306079c13a8e270cb602046a28131029a32c402a803f028240fc018805712d500fe0a68025026232c402a84870392471c8d8867b007d01561768e78807f015c0168380803f009400f848d0035007e0129183003e071c0c1807f1c9244348c180251f8601448cc812511de07e401cd03f1cf2015c3c6401fa306009400f860d2219007e87b8015003e3e940f59183004a17cc20e8039047a3a7a017c6050225008e0b6900a803704ac091400d82321024007400b801a002c11782311c95003600592871c890016319810b006a00140068023038e0a7401f8065001644342f5802f12ae006c02a4065819a0144472860d06620d7c8ed83a503ee056410185b909e2490c08181a2807f00fc01a8633038e0a740858023000a03ec8e480730c620104182830f039607540f0800b046600bc03286bf0d82020c4b280f1131d020e08284cf02ea41145bf40659fe220242e2900905923c9201fc0350c66071c14e810b0046003400280fb12de2a9401f80550082072c0ea81e10016075c1198b6915be2e4405e8b8e807f00fc01140559f8204140838edb033e3a5a01fc22d1439008e01a8005001a008c01f8633015d00fe31984491c920bac3608e4d03c204e2011c035000a042c01180651c91008e01a800d0c66112472385e903c6385c01181cd0c2a185c7298e3723921cb48a44023910e21640dc818b0a4614148a48e512496443450e400d800a00d408584e50255001601a800d000a04dc64f4005806a0034041812b091a00140ea9183091e18cc02a8ca11bfe00fc01180cd0dea240a011c03501f6002c13b910d04a6008a02ac00d026d008e59b8b3b168202cc5a1400d806a020c0e4810b0c660794205840900460d7c02a81eb0842108c0fd887b2432046400691c900723f0c8e3856f0a5e047450640558c6600d4041840900460d7c0f281cb021608440ea91491f86029c31690e9143a007c9338055039e04640e4806f0ade42ac04e405580aa1b046c140a7a292034c1af82dd03ca00d4108874d0de202e40e780a71af6365c64f888d1ab1029e0f281cb0812042c03784250c52027405340b9806a32846cc8d5b111a35f2053c1c901be483c0d1409d890e12240a1812e80df072408c84310116007c23290cc804700d40418409081618cc0f2821100de078404e91c900e618c410b87e908620724011872d179502767e181e501f608440f08a0f008a148402d874d067e1c2403885d70861016e271818121d1006e30b805b003641fa041c633037e01ee0f2829c80df1d1c1ac91c906be00d407d8633033a071c05780cd221a04ac663840b008a283a01ac035096616f4012806f002a0254041842a80df00d425985bd00f600ec037407b821606c2037c5bd006a12cc00081950342042c4a9914901c2080201ac19b0b7a00d40e3806e806b11340e380fb0216000424185bd0682)))) (q (q (ReplayFast.packedGroup 6 0x1e14e810d00ce033402b809908ca032c0158111010e0a0c5d1400583aa07440e3807b00fa00140cb8195031e01c4003801107a602a40f08431008200ca008c3d303a2065c0ca818f002e001c054845d02be075400d8103027a004420f93110559006e0e88197032a063c00b800700e211740ea816f004e06b400e85650ace006c05784e30e99007603883d3015211740af8075002307840298010802f001c038845d002e103c025840b082210c42ea862d08d602cc3a680a1016e027a00dc0ed09f21b443a64011802201cc1d9800c80230f4c00d400d99d241b441483db07260e5c533400780e211740ea81e1005a14bc21085370e9a182408c8019000e00342ed86ef083e005c025846b01420272006c6090232001c02c86db02fa20640af808b001a103c02580510e1232ec02480c900ca15242cf88b10181003645580930185001e20580c5115500160e381e100f601f4008800708ba0014040808903460a340ea83d3001a02a400f805d006200743a680792496389c50a401d81021c2c3908819004a007407b8b22804b0094861802f01ed00962cc89e300ca058c53e401f87a60b243a6870b01e5003605e8034800b01ec1e981c70022001c22e828d034607540e881e100fa0094054802d017a108c2108005011a010c00682c90e9a1cb440c91c91c4e031a006c409001a01a400f84890171010e031932d0c1a007a012c07b038e001c03e8523002211740d181d503c245240198e2700c6492c02e80250e9900ce50a8595006602448358076804b148c8a483d3000a0aec046845d00220784385862d21d2086402d85590e6e413c13d932d04ca02ec5d18229142a00cc04880431d99001e0128006806700cc570403f810200d602c803180062852003c00100fa023c003808100b210c40208a14800f071c03d83d3009e093c00080a9012a066c00881d503c2001c27d83fd264248948a480090062064c0b54031a0323dd48198f331fa614a43ee90390e7240da003c07b00fa013c00083d3006a0aec047819b21d210c48a4803f00621d342eb85cd000e005438486b10f0d00c61e980a921d210c48a4803f067e11f4140881900de031c2948030819b073c3d940cb8216050a01dc1cf0075001e08580068193042c06e40c7821603ba062c1cf0321030e0e781d28043042c01040bf82160352033c15300cd02f60e782fa8017002c03340bb85aa019a05cc1cf17c902ce08580f48163042c06540af839e3f12056d08b00cd029e7068066814b418403340a19986019a04fc1cf241d02760e78f6e812f073c29c409181b6019a044c4cf00cd021e08080668107073c2b74081898a019a037c10b103203bc1a5802f01ee01bc60640198216073c859801880ff042c50a80ef01d60ecc503407d80f6280c03381e103aa2ac456882c5159d01ee07d8a8b01f627d403d81d5151d01ee0a8806680ef278c8384073940628140688a0680df2b442ec8ad280d71954357404f809e00d2033c1d500cd017e0f2805f018e00b424f4069804e2db405080e480cf01ac085806f00d207844b7806724b501be085897280d7042c4b3406982160292033c8db0f62042c978897080cb06bc0354063804a019202fc1e5018501760f2821080ab14b407f40458896052201cc1c920a500ce82e801d87262c3c06989f08037042c4fc8a8101f2259200cd10b0add004600c81e10396042c0d0835923920d7c14e80cd00c609d4008834503aa006a00cc10b03c20d640d091c906be0a7406680110f1a03ec009834508da075410881cb0e821d1c00d827500aa000c07e855f049e175c36590ab0bce47bc00e896f12e6258400c86c10d7e05544ee401d84f209d404b810517520adc3ce81d9044e185c36083cb1c65006e085878d01f62d4c05d80d88023042c0f582fb03c20044031800301f6068400d4011834207840088013053a108421180fb06b20d7c18280cd04ea006c0858345033a072c1028177103203bc0b9401b821600b41af8359053a07ac00981c90422102c204874100be283c12d8555008a00e405f91b0800b00148014013838e00743a5834500ce0d641af810b0f1a03ec45681d51cf210a47d2805d028240fc2eb8003039600cc06c809f003602b401083ad142a004c4f54067a1e200760e3810b03d600740e4874101f600441ac802d0396065c17d825b0006128450780ad13d6206450a801312ad00763a580010039017608584e50039014e0f4880e8087278c6438b0e8083175c001403f82f20a7201dcf6f0c1215bc7e288f280332744843400b975a01dc73f81051c0d001e00c90728007072400181e5000e002c01d8041004a03ec08581cb008618a43188055007e128413b82730286008201fc00303ca001c085800b0076010401280430c6200fc212840b0dda10840e5840700a625bc04b85b309f2015e0e783e880a7010c31680070c62010401280fb0216000c2108483001600ec71381e5080e102c02a867b032e03f424382750fea00fc21286ed0c5207240e5910d0d7e0aec0de81cf0e8e15bc1af84f90b66025c03e897312e20e5c0e2404381f6000c0208409004a002c01d800703ca0724045801f08ca015402184a08083000c005803b000e07940f881f308ce01043168631053a014c2a1804f033619ec13491570e9a4b3c18182d103dd014e0f280528083) (ReplayFast.packedGroup 4 0x468a4833f037604745dc8c13014a2bf2007c2bb011a008435880151f264c0c8e1400b8896019a004c02d00120184225820e8013108c320802d000205f4427844b0072127c01480bf16f216bc36c8a93142a0dec0108156800f016403d807d038e0014003800908a6112c038800b02fa49fa005c07b00fa071c0028007001201c422581d50e7e1d1422986430c8204643a581d103c249fc8e4807b103201c41e9818f00fa148c2978879018e006415d808d057a35a413080bb0142002c1a5834d010606e403588550d62472c18385c315f202b45f140098e8a1cfc3a581d500b2114c1e9800f0022108c03680090151004622583d308a6068c31981e124fe148c01680bd03ba025c12d8b790276004402680b300fe029c15e808d234233d2008c1a3004e01e4125846910f24dec055400f8896114c32080b10862068c02381e10a46077403c8879067e35a440c82bd0471001e00285bd00fa019c002873f038e01ec1e9800f031e001c054808510a6002600585291c423b240438e8e800f01ec03e81c7000a1d2c3a280070c4602d403381d503c22e7c40c86450c02002411c91c9052d003e3a58308800f122c05181f9008900160e3807d000a003c01e8037002607540e8810d053a001c008874d00aa3e1c28781a28023159491882c10075)) (q (ReplayFast.packedGroup 2 0x143a5873f0e8a001c00181e107a602a40048023113647ac225808d002a452415e80328013071c00281950136112c12c400383c20f4c03380810c860024054800b02be06540c782590816035c50a8003001a0b4c7c4400d801a27ea005c0670c82002c44d81a30102019c0148431024e4524008800f007d) (q (ReplayFast.packedGroup 1 0x1d1400380030012148c000802d001605c40be817b1bd219044278879011a01a4205805e801700b404b8207139e112c08f400980f601f40e381d103aa) (ReplayFast.packedGroup 0 0x1cb00f601f41e981c703a20754002874b0e7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32879 : (runProg 6 (evenMask 217) (s32879,get4 s32879 0) p32879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h76 h78 h80 h84 h99 h103 h108 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s32879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R Z7648 u24 24),(R u1 Z3 1)⟩,⟨Z934,(R (R Z5068 u14 14) u78 78),Z934,Z934⟩,⟨Z1735,Z5656,Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z6720,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3793,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1160,(R (R Z5139 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1945,Z5922,Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z6904,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z354,(R (R (R Z4158 u14 14) u78 78) u103 103),Z354,Z354⟩,⟨Z1353,Z5257,Z1353,Z1353⟩,⟨Z2145,Z6182,Z2145,Z2145⟩,⟨(R u124 Z2988 124),Z7178,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z551,Z4777,Z551,Z551⟩,⟨(R u93 Z1492 93),(R (R Z5390 u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),(R Z6456 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3242 128),(R Z7489 u24 24),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,Z7695,(R u65 Z26 65)⟩,⟨Z988,(R (R (R Z5087 u14 14) u78 78) u84 84),Z988,Z988⟩,⟨(R u99 Z1799 99),(R Z5717 u103 103),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2603 113),Z6771,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,(R (R Z5159 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1974,(R Z5984 u24 24),Z1974,Z1974⟩,⟨Z2805,(R Z6976 u24 24),Z2805,Z2805⟩⟩,⟨⟨Z392,(R Z4266 u84 84),Z392,Z392⟩,⟨Z1382,(R Z5290 u103 103),Z1382,Z1382⟩,⟨(R Z2188 u108 108),(R Z6246 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3029 124),(R Z7227 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4813,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5439 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6504,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,Z7514,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,Z7803,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1835 44),Z5752,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2662 124),Z6815,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5178 u14 14) u78 78),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2038,Z6024,Z2038,Z2038⟩,⟨Z2852,Z7054,Z2852,Z2852⟩⟩,⟨⟨Z455,Z4462,Z455,Z455⟩,⟨Z1411,(R (R Z5323 u84 84) u120 120),Z1411,Z1411⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6364,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7278,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4851 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),(R Z5534 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2495 49),Z6560,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,(R Z7570 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1132,(R (R Z5121 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u45 Z1873 45),(R Z5813 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2749,Z6843,Z2749,Z2749⟩⟩,⟨⟨Z315,(R Z3986 u84 84),Z315,Z315⟩,⟨Z1316,(R Z5207 u84 84),Z1316,Z1316⟩,⟨(R (R Z2077 u103 103) u120 120),Z6092,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2964,Z7101,Z2964,Z2964⟩⟩,⟨⟨Z524,(R (R Z4757 u14 14) u78 78),Z524,Z524⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z5362 u84 84),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u109 Z2320 109),Z6410,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3176,Z7330,Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4885 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5580,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6674,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3462,Z7608,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R Z7664 u24 24),(R u1 Z7 1)⟩,⟨Z953,(R (R (R Z5073 u14 14) u78 78) u84 84),Z953,Z953⟩,⟨Z1750,(R Z5668 u120 120),Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6734,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3799,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1170 u24 24),(R (R Z5143 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨Z2787,Z6912,Z2787,Z2787⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4169 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1357,Z5267,Z1357,Z1357⟩,⟨(R u44 Z2152 44),Z6192,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,(R Z7203 u24 24),Z2997,Z2997⟩⟩,⟨⟨Z557,(R Z4788 u84 84),Z557,Z557⟩,⟨(R u93 Z1496 93),(R (R Z5399 u84 84) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2381 u78 78),(R Z6472 u24 24),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3263,Z7495,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7709,Z35⟩,⟨Z997,(R (R Z5091 u14 14) u78 78),Z997,Z997⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5723,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6794 u24 24),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1196,(R (R Z5164 u14 14) u78 78),Z1196,Z1196⟩,⟨(R Z1998 u35 35),Z5992,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2813,Z6984,Z2813,Z2813⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4299 u84 84) u120 120),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1394,Z5301,Z1394,Z1394⟩,⟨(R u44 Z2199 44),Z6270,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3033 124),Z7238,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4817,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),Z5449,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),Z6516,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3328,Z7527,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,Z7834,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1845 99),(R Z5767 u103 103),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u49 Z2682 49),(R Z6821 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3877,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1260 29),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2042,Z6052,Z2042,Z2042⟩,⟨(R (R Z2866 u24 24) u64 64),Z7060,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4494,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1415,(R Z5339 u84 84),Z1415,Z1415⟩,⟨(R u45 Z2297 45),Z6378,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3093 124),Z7307,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4858,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1591 93),(R Z5543 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),Z6610,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3395,(R Z7576 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,(R (R Z5126 u14 14) u78 78),Z1136,Z1136⟩,⟨(R u109 Z1917 109),(R (R Z5824 u103 103) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2755,Z6859,Z2755,Z2755⟩⟩,⟨⟨Z323,(R (R Z4122 u14 14) u78 78),Z323,Z323⟩,⟨Z1325,Z5215,Z1325,Z1325⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6122 u24 24),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2970 u60 60),(R Z7108 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4761 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1474 29),(R (R Z5369 u84 84) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z6426,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3195 128),(R Z7337 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z894,Z4903,Z894,Z894⟩,⟨(R u80 Z1649 80),Z5603,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2525 49),Z6681,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,Z7620,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R Z7675 u24 24),(R u1 Z12 1)⟩,⟨Z959,(R (R (R Z5078 u14 14) u78 78) u84 84),Z959,Z959⟩,⟨Z1754,(R Z5682 u103 103),Z1754,Z1754⟩,⟨Z2575,Z6740,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z178 76),Z3811,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1175,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1175,Z1175⟩,⟨Z1964,Z5964,Z1964,Z1964⟩,⟨Z2792,(R Z6947 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R u80 Z381 80),(R (R (R Z4174 u14 14) u78 78) u120 120),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1368,Z5280,Z1368,Z1368⟩,⟨Z2179,Z6212,Z2179,Z2179⟩,⟨Z3016,Z7209,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z593 76),(R Z4798 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1500,(R (R Z5414 u84 84) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2385 45),(R Z6480 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7502 u24 24),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7725,(R u1 Z39 1)⟩,⟨Z1004,(R (R Z5095 u14 14) u78 78),Z1004,Z1004⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R Z5728 u103 103) u120 120),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6801,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z257,Z3850,Z257,Z257⟩,⟨Z1200,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z1200,Z1200⟩,⟨(R Z2002 u35 35),Z6008,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R Z2835 u120 120),Z7012,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z402,Z4342,Z402,Z402⟩,⟨Z1401,(R Z5309 u120 120),Z1401,Z1401⟩,⟨Z2231,Z6280,Z2231,Z2231⟩,⟨Z3041,Z7244,Z3041,Z3041⟩⟩,⟨⟨Z741,Z4825,Z741,Z741⟩,⟨(R u29 Z1555 29),(R Z5490 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6538,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3339,Z7543,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R (R Z5113 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u99 Z1851 99),(R Z5798 u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2713 113),(R Z6826 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3881,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),(R (R (R Z5189 u14 14) u78 78) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z6060,Z2047,Z2047⟩,⟨(R u113 Z2927 113),Z7082,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4630 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5347 u84 84),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2312 45),Z6386,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7314,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4867,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1595 93),Z5553,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6624,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,Z7583,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3763,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1141,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1141,Z1141⟩,⟨Z1930,(R (R Z5834 u103 103) u120 120),Z1930,Z1930⟩,⟨Z2769,Z6870,Z2769,Z2769⟩⟩,⟨⟨Z343,(R (R Z4131 u14 14) u78 78),Z343,Z343⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6146,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),Z7131,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4766 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1484 93),(R (R Z5378 u84 84) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6434,Z2329,Z2329⟩,⟨Z3209,(R Z7341 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z907,(R (R Z5060 u14 14) u78 78),Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5618,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6690,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,(R Z7635 u24 24),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,Z7689,(R u65 Z21 65)⟩,⟨Z980,(R (R (R Z5082 u14 14) u78 78) u84 84),Z980,Z980⟩,⟨(R Z1760 u97 97),Z5697,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2586 49),Z6756,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3820,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1181,(R (R Z5155 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨Z2796,Z6961,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4186 u14 14) u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1376,(R Z5285 u103 103),Z1376,Z1376⟩,⟨(R Z2184 u108 108),Z6220,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3023 u60 60),Z7217,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4805 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1505 29),Z5433,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R Z6488 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7508 u24 24),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z7746,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R (R Z5100 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R Z5739 u120 120),Z1831,Z1831⟩,⟨Z2651,Z6807,Z2651,Z2651⟩⟩,⟨⟨Z270,Z3856,Z270,Z270⟩,⟨(R Z1248 u84 84),(R (R Z5173 u14 14) u78 78),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2034,Z6016,Z2034,Z2034⟩,⟨(R Z2839 u103 103),Z7029,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5318 u84 84),Z1407,Z1407⟩,⟨(R Z2238 u108 108),(R Z6356 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7253,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4836,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5524 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6550,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3355,Z7555,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1119 u24 24),(R (R Z5117 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,(R Z5803 u120 120),Z1860,Z1860⟩,⟨Z2731,Z6833,Z2731,Z2731⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨(R u93 Z1299 93),(R Z5199 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2051,Z6078,Z2051,Z2051⟩,⟨Z2942,Z7089,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4753 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u124 (R u76 Z1449 76) 124),(R (R Z5355 u84 84) u103 103),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u109 Z2316 109),(R Z6402 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7326,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4875,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5566,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6660,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,Z7593,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z148,Z3769,Z148,Z148⟩,⟨Z1145,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1145,Z1145⟩,⟨Z1937,(R Z5853 u120 120),Z1937,Z1937⟩,⟨Z2779,Z6876,Z2779,Z2779⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4142 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1346,Z5235,Z1346,Z1346⟩,⟨(R Z2133 u97 97),Z6160,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z2984 124),Z7158,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4770,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1488 93),(R Z5383 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6444,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3232 u64 64),Z7357,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5064 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,(R (R Z5628 u103 103) u120 120),Z1723,Z1723⟩,⟨Z2548,Z6704,Z2548,Z2548⟩,⟨Z3505,(R Z7640 u24 24),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R Z7661 u24 24),(R u1 Z4 1)⟩,⟨Z936,(R (R (R Z5069 u14 14) u78 78) u120 120),Z936,Z936⟩,⟨Z1736,Z5658,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6723,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3794,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1165,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1165,Z1165⟩,⟨Z1948,Z5935,Z1948,Z1948⟩,⟨(R Z2784 u120 120),(R Z6905 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z357,(R (R (R Z4159 u14 14) u78 78) u103 103),Z357,Z357⟩,⟨Z1354,Z5262,Z1354,Z1354⟩,⟨(R u44 Z2149 44),Z6184,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2989,Z7180,Z2989,Z2989⟩⟩,⟨⟨Z554,Z4782,Z554,Z554⟩,⟨(R u93 Z1493 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R Z6462 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3243 128),Z7490,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7706,(R u65 Z28 65)⟩,⟨Z991,(R (R Z5088 u14 14) u78 78),Z991,Z991⟩,⟨(R u99 Z1800 99),Z5718,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6773,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,(R (R Z5160 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1975,Z5986,Z1975,Z1975⟩,⟨Z2807,(R Z6978 u24 24),Z2807,Z2807⟩⟩,⟨⟨(R u80 Z393 80),(R Z4275 u84 84),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1383,(R Z5291 u103 103),Z1383,Z1383⟩,⟨Z2189,(R Z6248 u24 24),Z2189,Z2189⟩,⟨(R u124 Z3030 124),(R Z7228 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4814,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1530 93),Z5441,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z6510,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3323,Z7516,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,Z7806,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1836 44),Z5754,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 Z2668 124),Z6816,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5179 u14 14) u78 78) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2039,Z6030,Z2039,Z2039⟩,⟨(R (R Z2862 u24 24) u64 64),Z7055,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z459,Z4466,Z459,Z459⟩,⟨Z1412,(R Z5326 u84 84),Z1412,Z1412⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6370,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u124 Z3087 124),Z7280,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4852,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1580 93),Z5535,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),Z6564,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3382,(R Z7572 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,(R (R Z5122 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1894,(R Z5818 u103 103),Z1894,Z1894⟩,⟨Z2750,Z6846,Z2750,Z2750⟩⟩,⟨⟨Z318,Z3998,Z318,Z318⟩,⟨Z1321,Z5210,Z1321,Z1321⟩,⟨(R Z2078 u103 103),Z6096,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2965,Z7102,Z2965,Z2965⟩⟩,⟨⟨Z531,(R (R Z4758 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1468 29),(R Z5364 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z6412,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),(R Z7332 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4888,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1643,(R Z5590 u103 103),Z1643,Z1643⟩,⟨Z2522,Z6676,Z2522,Z2522⟩,⟨Z3464,Z7609,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R Z7665 u24 24),(R u1 Z9 1)⟩,⟨Z954,(R (R (R Z5074 u14 14) u78 78) u84 84),Z954,Z954⟩,⟨Z1751,(R Z5676 u120 120),Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z6735,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3800,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1171 u24 24),(R (R (R Z5144 u14 14) u78 78) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1961,Z5958,Z1961,Z1961⟩,⟨Z2789,Z6913,Z2789,Z2789⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4170 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1358,Z5272,Z1358,Z1358⟩,⟨Z2156,Z6196,Z2156,Z2156⟩,⟨Z2999,Z7204,Z2999,Z2999⟩⟩,⟨⟨Z558,(R (R Z4791 u84 84) u103 103),Z558,Z558⟩,⟨(R u93 Z1497 93),(R Z5401 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,(R Z6474 u24 24),Z2382,Z2382⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7496,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7718,(R u1 Z36 1)⟩,⟨Z998,(R (R Z5092 u14 14) u78 78),Z998,Z998⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z5725 u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u113 Z2614 113),Z6795,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨Z1197,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1197,Z1197⟩,⟨(R Z1999 u35 35),Z5998,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2828,Z6987,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z397 80),(R Z4306 u84 84),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1395,Z5302,Z1395,Z1395⟩,⟨Z2205,Z6272,Z2205,Z2205⟩,⟨(R u124 Z3034 124),Z7240,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4818 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u78 78),Z5474,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2435,Z6518,Z2435,Z2435⟩,⟨Z3331,Z7540,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,Z7835,(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u99 Z1847 99),(R Z5785 u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2694 49),(R Z6823 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3878,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1266 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2044,(R Z6054 u24 24),Z2044,Z2044⟩,⟨Z2893,Z7062,Z2893,Z2893⟩⟩,⟨⟨(R Z483 u12 12),Z4534,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1418,(R Z5340 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2299 45),Z6380,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7308 u24 24),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4859,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5547 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z6612,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3397,Z7578,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,(R (R Z5127 u14 14) u78 78),Z1137,Z1137⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5828 u103 103) u120 120),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2756,Z6860,Z2756,Z2756⟩⟩,⟨⟨Z329,(R (R Z4123 u14 14) u78 78),Z329,Z329⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6126,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2972 u60 60),(R Z7110 u24 24),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4762 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1475 29),(R Z5372 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z6428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3197 128),(R Z7338 u24 24),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z902,(R (R (R Z5057 u14 14) u78 78) u84 84),Z902,Z902⟩,⟨(R u128 Z1650 128),Z5606,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2526 49),Z6682,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,Z7621,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7678 u24 24),(R u1 Z18 1)⟩,⟨Z960,(R (R (R Z5079 u14 14) u78 78) u84 84),Z960,Z960⟩,⟨Z1755,(R Z5686 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6742,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z180,Z3813,Z180,Z180⟩,⟨Z1177,(R (R Z5150 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1966,Z5966,Z1966,Z1966⟩,⟨Z2793,Z6949,Z2793,Z2793⟩⟩,⟨⟨Z382,(R (R (R Z4175 u14 14) u78 78) u120 120),Z382,Z382⟩,⟨Z1369,(R Z5281 u120 120),Z1369,Z1369⟩,⟨Z2180,Z6214,Z2180,Z2180⟩,⟨Z3018,Z7210,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z594 76),Z4799,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1501 29),(R Z5417 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z6482 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7504 u24 24),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7742,(R u1 Z40 1)⟩,⟨Z1005,(R (R Z5096 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1818,(R Z5731 u103 103),Z1818,Z1818⟩,⟨Z2628,Z6802,Z2628,Z2628⟩⟩,⟨⟨Z263,Z3852,Z263,Z263⟩,⟨Z1229,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1229,Z1229⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),Z7014,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4370,Z406,Z406⟩,⟨Z1403,Z5312,Z1403,Z1403⟩,⟨(R u99 Z2232 99),Z6350,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3042,Z7249,Z3042,Z3042⟩⟩,⟨⟨Z742,Z4827,Z742,Z742⟩,⟨(R u29 Z1556 29),(R Z5499 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),Z6540,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3341,Z7544,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨Z1114,(R (R Z5114 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u99 Z1854 99),Z5800,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2714 113),(R Z6827 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3882,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5192 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z6064,Z2048,Z2048⟩,⟨(R u113 Z2933 113),(R Z7083 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4706,Z495,Z495⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5352 u84 84),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2313 109),Z6388,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7320 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z823 80),(R Z4868 u103 103),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1606,(R Z5555 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6654,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3418,Z7589,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3764,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1142,(R (R Z5131 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1931,(R Z5837 u103 103),Z1931,Z1931⟩,⟨Z2770,Z6871,Z2770,Z2770⟩⟩,⟨⟨Z347,(R (R Z4134 u14 14) u78 78),Z347,Z347⟩,⟨Z1342,Z5221,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6148,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,Z7133,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4767 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1485 93),(R Z5380 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6436,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z7343,Z3211,Z3211⟩⟩,⟨⟨Z908,(R (R Z5061 u14 14) u78 78),Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5621 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6692,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R Z7637 u24 24),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7691,(R u65 Z22 65)⟩,⟨(R Z984 u84 84),(R (R (R Z5083 u14 14) u78 78) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1761 u97 97),(R Z5698 u120 120),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2588 49),Z6759,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3821,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1182,(R (R Z5156 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1971,Z5978,Z1971,Z1971⟩,⟨Z2797,Z6963,Z2797,Z2797⟩⟩,⟨⟨Z389,(R (R Z4187 u14 14) u78 78),Z389,Z389⟩,⟨Z1378,(R Z5286 u103 103),Z1378,Z1378⟩,⟨(R Z2185 u108 108),Z6224,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3024 u60 60),Z7219,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4809 u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2396 45),Z6494,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3317,(R Z7509 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z7754,(R u1 Z44 1)⟩,⟨(R u29 Z1050 29),(R (R Z5101 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1832 44),Z5741,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2652 u60 60),Z6810,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z276,Z3857,Z276,Z276⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z5174 u14 14) u78 78) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2035,Z6018,Z2035,Z2035⟩,⟨Z2841,Z7040,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),(R Z4438 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z5319 u84 84) u103 103),Z1408,Z1408⟩,⟨(R u44 Z2243 44),Z6358,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3080 124),Z7266,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4837,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5528 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),Z6552,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3357,Z7559,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3730,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1121 u24 24),(R (R Z5118 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,(R Z5807 u120 120),Z1863,Z1863⟩,⟨Z2734,Z6834,Z2734,Z2734⟩⟩,⟨⟨Z309,Z3886,Z309,Z309⟩,⟨Z1304,(R (R Z5200 u84 84) u103 103),Z1304,Z1304⟩,⟨Z2053,Z6080,Z2053,Z2053⟩,⟨Z2946,(R Z7095 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z505,(R (R Z4754 u14 14) u78 78),Z505,Z505⟩,⟨(R u76 Z1451 76),(R Z5358 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2317 109),(R Z6404 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7327,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4879 u103 103) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5568 u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6662,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3428,Z7595,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z153,Z3771,Z153,Z153⟩,⟨Z1146,(R (R Z5136 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1940,(R Z5864 u120 120),Z1940,Z1940⟩,⟨Z2780,(R Z6889 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4146 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1347,Z5247,Z1347,Z1347⟩,⟨Z2136,Z6164,Z2136,Z2136⟩,⟨(R u124 Z2985 124),Z7165,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4773,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1489 93),(R (R Z5386 u84 84) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z6450 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3234 u64 64),Z7358,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1732,(R Z5634 u120 120),Z1732,Z1732⟩,⟨(R u113 Z2549 113),Z6717,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R Z7641 u24 24),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R Z7662 u24 24),(R u1 Z5 1)⟩,⟨Z941,(R (R Z5071 u14 14) u78 78),Z941,Z941⟩,⟨Z1737,Z5661,Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6725,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z164,Z3795,Z164,Z164⟩,⟨Z1167,(R (R Z5141 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1951,Z5938,Z1951,Z1951⟩,⟨Z2785,Z6906,Z2785,Z2785⟩⟩,⟨⟨Z360,(R (R Z4162 u14 14) u78 78),Z360,Z360⟩,⟨Z1355,Z5263,Z1355,Z1355⟩,⟨(R u44 Z2150 44),(R Z6186 u24 24),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2990,Z7182,Z2990,Z2990⟩⟩,⟨⟨Z555,(R Z4786 u84 84),Z555,Z555⟩,⟨(R u93 Z1494 93),(R (R (R Z5393 u84 84) u103 103) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),(R Z6464 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3245 128),Z7491,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7707,(R u65 Z29 65)⟩,⟨Z992,(R (R Z5089 u14 14) u78 78),Z992,Z992⟩,⟨(R u99 Z1801 99),Z5720,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u113 Z2605 113),Z6774,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1193,Z1193⟩,⟨Z1976,Z5988,Z1976,Z1976⟩,⟨Z2809,(R Z6979 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4297 u84 84) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1388,Z5293,Z1388,Z1388⟩,⟨(R u44 Z2192 44),Z6250,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3031 124),(R Z7230 u24 24),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z618,Z4815,Z618,Z618⟩,⟨(R u93 Z1531 93),Z5444,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6512,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,Z7523,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,Z7810,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R Z5757 u120 120),Z1837,Z1837⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6818 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨Z1254,(R (R Z5181 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2040,Z6036,Z2040,Z2040⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7056 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4470,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1413,(R (R Z5332 u84 84) u103 103),Z1413,Z1413⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6371,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7284,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z776,(R Z4855 u120 120),Z776,Z776⟩,⟨(R u93 Z1581 93),(R Z5538 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6606,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3384,(R Z7574 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1134,Z1134⟩,⟨(R u109 Z1905 109),(R (R Z5819 u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,Z6857,Z2751,Z2751⟩⟩,⟨⟨Z320,Z4014,Z320,Z320⟩,⟨Z1322,Z5213,Z1322,Z1322⟩,⟨(R (R Z2079 u103 103) u120 120),Z6118,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z2967 u60 60),Z7103,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4759 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z6418,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),(R Z7333 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4899 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1646 80),Z5592,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2523 49),Z6678,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,Z7610,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3542,(R Z7673 u24 24),(R u1 Z10 1)⟩,⟨Z957,(R (R (R Z5076 u14 14) u78 78) u84 84),Z957,Z957⟩,⟨Z1752,Z5679,Z1752,Z1752⟩,⟨(R u113 Z2558 113),(R Z6736 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3803,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1172 u24 24),(R (R Z5146 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,Z5960,Z1962,Z1962⟩,⟨Z2790,Z6915,Z2790,Z2790⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4171 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1359,(R Z5277 u103 103),Z1359,Z1359⟩,⟨Z2170,Z6204,Z2170,Z2170⟩,⟨Z3011,Z7205,Z3011,Z3011⟩⟩,⟨⟨Z564,(R (R Z4795 u84 84) u120 120),Z564,Z564⟩,⟨(R u93 Z1498 93),(R Z5402 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),(R Z6476 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3293 128),Z7498,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,Z7719,(R u1 Z37 1)⟩,⟨Z999,(R (R Z5093 u14 14) u78 78),Z999,Z999⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z5726 u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6798,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨Z1198,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1198,Z1198⟩,⟨(R Z2000 u35 35),Z6000,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨Z2831,Z7010,Z2831,Z2831⟩⟩,⟨⟨Z398,Z4318,Z398,Z398⟩,⟨Z1396,(R Z5303 u120 120),Z1396,Z1396⟩,⟨(R u99 Z2229 99),Z6274,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u124 Z3035 124),Z7242,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4819,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),Z6520,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3335,Z7541,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,Z7844,(R u65 Z69 65)⟩,⟨Z1091,(R (R Z5110 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u99 Z1848 99),(R Z5791 u103 103),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2705,(R Z6824 u24 24),Z2705,Z2705⟩⟩,⟨⟨Z296,Z3879,Z296,Z296⟩,⟨(R u29 Z1267 29),(R (R Z5186 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2045,(R Z6056 u24 24),Z2045,Z2045⟩,⟨(R u49 Z2895 49),Z7064,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4593,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1424,(R Z5342 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2301 45),Z6382,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7310,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4860 u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1593 93),Z5550,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6616,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3412,Z7580,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3761,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1138,(R (R Z5128 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1924,(R Z5830 u103 103),Z1924,Z1924⟩,⟨Z2757,Z6861,Z2757,Z2757⟩⟩,⟨⟨Z332,(R (R (R Z4126 u14 14) u78 78) u84 84),Z332,Z332⟩,⟨Z1328,Z5217,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6132,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2973 124),Z7118,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4763 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1477 29),(R Z5373 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6430,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3199 128),(R Z7339 u24 24),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z904,(R (R Z5058 u14 14) u78 78),Z904,Z904⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5610,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2527 49),Z6683,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,Z7625,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7680 u24 24),(R u65 Z19 65)⟩,⟨Z962,(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),Z962,Z962⟩,⟨Z1756,Z5688,Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6746,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3814,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1179,(R (R Z5152 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1967,Z5968,Z1967,Z1967⟩,⟨Z2794,Z6951,Z2794,Z2794⟩⟩,⟨⟨Z385,(R (R Z4182 u14 14) u78 78),Z385,Z385⟩,⟨Z1370,Z5283,Z1370,Z1370⟩,⟨Z2182,Z6216,Z2182,Z2182⟩,⟨(R Z3021 u60 60),(R Z7215 u24 24),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4800,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1502 29),Z5419,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),(R Z6484 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7506 u24 24),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7743,(R u1 Z41 1)⟩,⟨Z1009,(R (R Z5097 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u44 Z1829 44),(R Z5734 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2649 u60 60),Z6803,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z268 u14 14),Z3854,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1230,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1230,Z1230⟩,⟨Z2032,Z6012,Z2032,Z2032⟩,⟨(R (R Z2837 u103 103) u120 120),Z7022,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4402,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z5314 u84 84),Z1404,Z1404⟩,⟨(R u99 Z2233 99),Z6352,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3044,Z7251,Z3044,Z3044⟩⟩,⟨⟨(R Z745 u16 16),Z4829,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),Z5501,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6546,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3351,Z7552,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨(R Z1117 u24 24),(R (R Z5115 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,Z5801,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6829,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u93 Z1292 93),(R Z5194 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,Z6070,Z2049,Z2049⟩,⟨(R u113 Z2934 113),Z7085,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4751 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),(R Z5353 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2314 109),Z6392,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7322,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z4872 u120 120),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5561 u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3422,Z7591,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨Z1143,(R (R Z5132 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1935,(R Z5843 u120 120),Z1935,Z1935⟩,⟨Z2777,Z6872,Z2777,Z2777⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4135 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1343,Z5230,Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6150,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,Z7146,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z544 76),(R Z4768 u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1486 93),(R Z5381 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6438,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3228,Z7354,Z3228,Z3228⟩⟩,⟨⟨Z926,(R (R Z5062 u14 14) u78 78),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5623,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z6694,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3501,(R Z7638 u24 24),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,Z7692,(R u65 Z24 65)⟩,⟨(R Z985 u84 84),(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1762 u97 97),(R Z5709 u103 103),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2590 49),Z6766,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1184,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1184,Z1184⟩,⟨Z1972,Z5980,Z1972,Z1972⟩,⟨Z2801,Z6969,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z390 80),Z4202,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1380,(R Z5287 u103 103),Z1380,Z1380⟩,⟨(R Z2186 u108 108),Z6242,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3026 124),Z7221,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4811,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5435 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2397 45),Z6496,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3318,(R Z7510 u24 24),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,Z7760,(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1833 44),Z5742,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2653 u60 60),Z6812,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5176 u14 14) u78 78),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2036,Z6020,Z2036,Z2036⟩,⟨Z2843,Z7042,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z4450,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R Z5320 u84 84),Z1409,Z1409⟩,⟨(R u44 Z2247 44),Z6360,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3082 124),Z7267,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z750,Z4838,Z750,Z750⟩,⟨(R u29 Z1567 29),Z5531,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6554,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3359,(R Z7567 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3732,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1122,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1122,Z1122⟩,⟨(R Z1870 u108 108),Z5809,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2742,Z6840,Z2742,Z2742⟩⟩,⟨⟨Z310,(R (R Z3978 u14 14) u78 78),Z310,Z310⟩,⟨Z1307,(R Z5203 u84 84),Z1307,Z1307⟩,⟨Z2067,Z6082,Z2067,Z2067⟩,⟨Z2952,Z7097,Z2952,Z2952⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4755 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u124 Z1452 124),(R (R Z5359 u84 84) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2318 109),Z6406,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7328,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4881 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5573 u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z6664,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3430,Z7606,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z157,Z3773,Z157,Z157⟩,⟨Z1147,(R (R Z5137 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1941,(R Z5865 u120 120),Z1941,Z1941⟩,⟨(R Z2781 u120 120),Z6890,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4147 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,(R Z5250 u103 103),Z1348,Z1348⟩,⟨(R u44 Z2138 44),Z6178,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z2986 124),Z7175,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4775,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1490 93),(R Z5388 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6452 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3235 u64 64),Z7383,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5066 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1733,Z5636,Z1733,Z1733⟩,⟨(R u113 Z2550 113),Z6718,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3524,(R Z7644 u24 24),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R Z7663 u24 24),(R u1 Z6 1)⟩,⟨Z944,(R (R Z5072 u14 14) u78 78),Z944,Z944⟩,⟨Z1749,Z5662,Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z6729,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3797,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1169 u24 24),(R (R Z5142 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,Z5954,Z1956,Z1956⟩,⟨(R Z2786 u120 120),Z6911,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z366,(R (R Z4166 u14 14) u78 78),Z366,Z366⟩,⟨Z1356,Z5266,Z1356,Z1356⟩,⟨(R u44 Z2151 44),Z6190,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2991,Z7183,Z2991,Z2991⟩⟩,⟨⟨Z556,(R Z4787 u84 84),Z556,Z556⟩,⟨(R u93 Z1495 93),(R Z5398 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),(R Z6470 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3246 128),Z7493,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3613,Z7708,(R (R u65 Z34 65) u97 97)⟩,⟨Z993,(R (R Z5090 u14 14) u78 78),Z993,Z993⟩,⟨(R u99 Z1811 99),(R Z5721 u120 120),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2612 113),Z6793,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,(R (R Z5163 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1987,Z5990,Z1987,Z1987⟩,⟨Z2810,Z6982,Z2810,Z2810⟩⟩,⟨⟨Z395,(R (R Z4298 u84 84) u120 120),Z395,Z395⟩,⟨Z1391,Z5297,Z1391,Z1391⟩,⟨(R u44 Z2196 44),Z6256,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 Z3032 124),(R Z7232 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4816,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5446 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6514,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3326,Z7526,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,Z7833,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1838 44),(R (R Z5764 u103 103) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2681,(R Z6819 u24 24),Z2681,Z2681⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R u29 Z1255 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,Z6046,Z2041,Z2041⟩,⟨(R (R Z2865 u24 24) u64 64),Z7058,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4490,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1414,(R (R Z5336 u84 84) u120 120),Z1414,Z1414⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6372,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7285,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4857,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1590 93),Z5541,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),Z6608,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3385,(R Z7575 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3756,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1135,(R (R Z5125 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u109 Z1906 109),(R Z5823 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6858,Z2754,Z2754⟩⟩,⟨⟨Z321,Z4015,Z321,Z321⟩,⟨Z1323,(R Z5214 u103 103),Z1323,Z1323⟩,⟨(R (R Z2080 u103 103) u120 120),Z6120,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2969 u60 60),Z7105,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4760 u14 14) u78 78) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1471 29),(R Z5368 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z6420,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),(R Z7335 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z883,(R Z4900 u120 120),Z883,Z883⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5593,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2524 49),Z6680,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z7618,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3543,(R Z7674 u24 24),(R u1 Z11 1)⟩,⟨Z958,(R (R (R Z5077 u14 14) u78 78) u84 84),Z958,Z958⟩,⟨Z1753,(R Z5681 u103 103),Z1753,Z1753⟩,⟨Z2574,Z6737,Z2574,Z2574⟩⟩,⟨⟨(R u76 Z176 76),Z3806,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1173 u24 24),(R (R Z5147 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨Z2791,Z6924,Z2791,Z2791⟩⟩,⟨⟨Z380,(R (R (R Z4173 u14 14) u78 78) u120 120),Z380,Z380⟩,⟨Z1360,Z5278,Z1360,Z1360⟩,⟨Z2171,Z6210,Z2171,Z2171⟩,⟨Z3012,Z7207,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4797 u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1499 93),(R (R Z5413 u84 84) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),(R Z6478 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3294 128),(R Z7501 u24 24),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z7723,(R u1 Z38 1)⟩,⟨Z1003,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1003,Z1003⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5727 u103 103),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2616 113),Z6800,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z250,Z3849,Z250,Z250⟩,⟨Z1199,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1199,Z1199⟩,⟨Z2001,Z6006,Z2001,Z2001⟩,⟨(R (R Z2834 u103 103) u120 120),Z7011,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z399 80),Z4334,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1400,(R Z5308 u120 120),Z1400,Z1400⟩,⟨(R u99 Z2230 99),Z6276,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3037,Z7243,Z3037,Z3037⟩⟩,⟨⟨Z724,(R Z4822 u120 120),Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z5483 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u128 Z2469 128),Z6524,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3337,Z7542,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,Z7846,(R u65 Z70 65)⟩,⟨Z1095,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1095,Z1095⟩,⟨(R u99 Z1850 99),(R (R Z5792 u103 103) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2708 113),(R Z6825 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3880,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z6058,Z2046,Z2046⟩,⟨(R u113 Z2921 113),Z7065,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4605 u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5345 u84 84),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2303 45),Z6384,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3105,Z7312,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4864 u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1594 93),(R Z5551 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6620,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3413,Z7582,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z5129 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1927,(R Z5831 u103 103),Z1927,Z1927⟩,⟨Z2768,Z6869,Z2768,Z2768⟩⟩,⟨⟨Z340,(R (R Z4130 u14 14) u78 78),Z340,Z340⟩,⟨Z1335,(R Z5218 u120 120),Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z6138,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),Z7120,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1483 29),(R Z5375 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),Z6432,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3202,(R Z7340 u24 24),Z3202,Z3202⟩⟩,⟨⟨Z906,(R (R Z5059 u14 14) u78 78),Z906,Z906⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5613 u120 120),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2528 49),Z6684,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R Z7633 u24 24),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R Z7682 u24 24),(R u65 Z20 65)⟩,⟨Z979,(R (R (R Z5081 u14 14) u78 78) u84 84),Z979,Z979⟩,⟨(R Z1759 u97 97),(R Z5694 u120 120),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2579 49),(R Z6752 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3818,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1180,(R (R (R Z5153 u14 14) u78 78) u120 120),Z1180,Z1180⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨Z2795,(R Z6959 u24 24),Z2795,Z2795⟩⟩,⟨⟨Z386,(R (R Z4183 u14 14) u78 78),Z386,Z386⟩,⟨Z1375,Z5284,Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z6218,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3022 u60 60),Z7216,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4804,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1504 29),Z5432,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R Z6486 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7507 u24 24),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7745,(R u1 Z42 1)⟩,⟨Z1042,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1042,Z1042⟩,⟨Z1830,Z5737,Z1830,Z1830⟩,⟨(R Z2650 u60 60),(R Z6806 u24 24),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z269 u14 14),Z3855,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1241,(R (R Z5172 u14 14) u78 78),Z1241,Z1241⟩,⟨Z2033,Z6014,Z2033,Z2033⟩,⟨(R (R Z2838 u103 103) u120 120),Z7025,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4422,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1406,(R Z5316 u84 84),Z1406,Z1406⟩,⟨(R u99 Z2235 99),(R Z6354 u24 24),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3051,Z7252,Z3051,Z3051⟩⟩,⟨⟨(R Z746 u16 16),(R Z4834 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),Z5521,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6548,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3352,Z7554,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1118 u24 24),(R (R Z5116 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,Z5802,Z1857,Z1857⟩,⟨(R u113 Z2720 113),Z6831,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z302,Z3884,Z302,Z302⟩,⟨(R u93 Z1293 93),(R Z5197 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,Z6072,Z2050,Z2050⟩,⟨(R u113 Z2939 113),Z7087,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u124 Z1443 124),(R Z5354 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2315 109),Z6396,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7324,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4874,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5562 u103 103) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3424,Z7592,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z147,Z3767,Z147,Z147⟩,⟨Z1144,(R (R Z5133 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1936,(R Z5849 u120 120),Z1936,Z1936⟩,⟨Z2778,Z6875,Z2778,Z2778⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4138 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1344,(R Z5231 u120 120),Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6152,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2983 124),Z7150,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4769,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1487 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6440,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3229,Z7356,Z3229,Z3229⟩⟩,⟨⟨Z927,(R (R Z5063 u14 14) u78 78),Z927,Z927⟩,⟨Z1712,(R Z5627 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6696,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3503,(R Z7639 u24 24),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3587,Z7693,(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1763 u97 97),(R Z5713 u120 120),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2602 113),Z6769,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3826,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1186,(R (R Z5158 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1973,(R Z5982 u24 24),Z1973,Z1973⟩,⟨Z2802,(R Z6974 u24 24),Z2802,Z2802⟩⟩,⟨⟨Z391,(R Z4254 u84 84),Z391,Z391⟩,⟨Z1381,(R (R Z5288 u103 103) u120 120),Z1381,Z1381⟩,⟨Z2187,Z6244,Z2187,Z2187⟩,⟨(R u124 Z3028 124),Z7222,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4812,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1527 93),Z5436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6502,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3319,Z7512,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z7761,(R u65 Z62 65)⟩,⟨Z1065,(R (R Z5103 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1834,Z5745,Z1834,Z1834⟩,⟨(R Z2654 u60 60),Z6813,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨(R Z1251 u120 120),(R (R Z5177 u14 14) u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2037,Z6022,Z2037,Z2037⟩,⟨Z2846,Z7048,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z452 65),(R Z4454 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R Z5322 u84 84),Z1410,Z1410⟩,⟨(R u44 Z2253 44),Z6362,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7269,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4850,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),Z5532,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2494 49),Z6556,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3372,(R Z7568 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1124,(R (R Z5120 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1871,(R Z5812 u120 120),Z1871,Z1871⟩,⟨Z2748,Z6842,Z2748,Z2748⟩⟩,⟨⟨Z314,(R (R Z3979 u14 14) u78 78),Z314,Z314⟩,⟨Z1315,(R (R Z5204 u84 84) u120 120),Z1315,Z1315⟩,⟨Z2069,Z6084,Z2069,Z2069⟩,⟨Z2953,Z7099,Z2953,Z2953⟩⟩,⟨⟨Z512,(R (R Z4756 u14 14) u78 78),Z512,Z512⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5361 u84 84),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u109 Z2319 109),Z6408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z7329,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4882 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5577 u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6668,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3460,Z7607,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3783,Z160,Z160⟩,⟨Z1148,(R (R Z5138 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1943,Z5874,Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6899,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z353,(R (R Z4154 u14 14) u78 78),Z353,Z353⟩,⟨Z1352,Z5253,Z1352,Z1352⟩,⟨(R u44 Z2139 44),Z6180,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z2987 124),(R Z7176 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z550,(R Z4776 u103 103),Z550,Z550⟩,⟨(R u93 Z1491 93),(R Z5389 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R Z6454 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,Z7390,Z3237,Z3237⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5067 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1734,(R Z5648 u120 120),Z1734,Z1734⟩,⟨(R u113 Z2551 113),(R Z6719 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3527,(R Z7646 u24 24),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32879 ok32879)
