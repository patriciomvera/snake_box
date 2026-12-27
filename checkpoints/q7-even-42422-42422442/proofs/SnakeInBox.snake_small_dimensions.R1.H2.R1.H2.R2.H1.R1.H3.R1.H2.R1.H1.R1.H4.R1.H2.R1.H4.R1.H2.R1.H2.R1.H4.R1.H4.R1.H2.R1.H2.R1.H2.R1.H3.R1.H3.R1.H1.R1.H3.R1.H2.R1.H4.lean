import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s17496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857686519414828) (lf 57349) (lf 57349)) (lf 1400875) (lf 119311441764553) (lf 3506557)) (node (node (lf 79791760605864921497911300) (lf 85221547360268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12416606375) (lf 7986798663) (lf 117653516083246)) (node (node (lf 1204243) (lf 11812274184) (lf 1204243) (lf 1204243)) (lf 14430036103) (lf 3326211) (lf 810727101253926928)) (node (node (lf 101715094446217) (lf 134151425392676) (lf 101715094446217) (lf 101715094446217)) (lf 1712209) (lf 3178821) (lf 774706000413687838))) (node (node (node (lf 1089541) (lf 116555749425198) (lf 1089541) (lf 1089541)) (lf 130304812916909) (lf 6510338135) (lf 83567380381720)) (node (node (lf 5033287691) (lf 1098963531162615828) (lf 5033287691) (lf 5033287691)) (lf 1515673) (lf 15906676909) (lf 954873077803057219)) (node (node (lf 117110136283283) (lf 11812306956) (lf 117110136283283) (lf 117110136283283)) (lf 57730333745221) (lf 3457297) (lf 900799096754339856)) (node (node (lf 1302559) (lf 118759604551736) (lf 1302559) (lf 1302559)) (lf 14430134419) (lf 3244369) (lf 7379508364282998194206))) (node (node (node (lf 11074117765) (lf 109957605818432) (lf 11074117765) (lf 11074117765)) (lf 11879678096) (lf 942147) (lf 86865915265054)) (node (node (lf 774698310208405636) (lf 14496784472) (lf 774698310208405636) (lf 774698310208405636)) (lf 175926223028280) (lf 16443547829) (lf 117655261069379)) (node (node (lf 87421443301523) (lf 738668412133474318) (lf 87421443301523) (lf 87421443301523)) (lf 119311039013061) (lf 3473695) (lf 83569326489624)) (node (node (lf 1400995) (lf 13959610448) (lf 1400995) (lf 1400995)) (lf 8117540287063797563540) (lf 3514795) (lf 954849989938020382))) (node (node (node (lf 9597689991) (lf 698140414741495816) (lf 9597689991) (lf 9597689991)) (lf 64324987297813) (lf 7852564517) (lf 10939269160)) (node (node (lf 44531361898509) (lf 108863463579718) (lf 44531361898509) (lf 44531361898509)) (lf 97926681115941660810297348) (lf 1777849) (lf 6641539514444890226704)) (node (node (lf 1253401) (lf 9003056024455457079316) (lf 1253401) (lf 1253401)) (lf 14832771269) (lf 3457325) (lf 954846689523925016)) (node (node (lf 56628003282983) (lf 7969885253729721565240) (lf 56628003282983) (lf 56628003282983)) (lf 972895731106496662) (lf 3228021) (lf 94562295332908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869282075574318) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11611234443) (lf 14564384921) (lf 810727101253836816)) (node (node (lf 84122371432583) (lf 882790748645785614) (lf 84122371432583) (lf 84122371432583)) (lf 12349489318) (lf 13282160193960349040712) (lf 954862082686738484)) (node (node (lf 7748434236364146507923) (lf 114358336749576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 48933166964805) (lf 3514795) (lf 79171280027664)) (node (node (lf 828746454143238280) (lf 127554489745446) (lf 828746454143238280) (lf 828746454143238280)) (lf 62128917192721) (lf 3293509) (lf 7822194193255813709854))) (node (node (node (lf 4630585349) (lf 900818886352961588) (lf 4630585349) (lf 4630585349)) (lf 8707655931444491223180) (lf 1585320401457315920) (lf 83567380529176)) (node (node (lf 1155085) (lf 882790749182656534) (lf 1155085) (lf 1155085)) (lf 417835) (lf 7986913395) (lf 109964249923656)) (node (node (lf 117110136283269) (lf 6051207674188580175886) (lf 117110136283269) (lf 117110136283269)) (lf 48933703852041) (lf 3277077) (lf 963849491537641488)) (node (node (lf 1288081174635470870) (lf 114362363281476) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 64327403610133) (lf 3359063) (lf 810734801861902366))) (node (node (node (lf 13221798021) (lf 116555749425216) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 1876131) (lf 900827138461597726)) (node (node (lf 25840603750411) (lf 1269878) (lf 25840603750411) (lf 25840603750411)) (lf 21475369016) (lf 205616661282918) (lf 13087146080)) (node (node (lf 10671562903) (lf 101165002326036) (lf 10671562903) (lf 10671562903)) (lf 119310502109321) (lf 3260709) (lf 774702705234247704)) (node (node (lf 88255274378863047984037892) (lf 15838658668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9003002018649834291348) (lf 3342691) (lf 94564442800168))) (node (node (node (lf 10134610055) (lf 828747552714588168) (lf 10134610055) (lf 10134610055)) (lf 103916265447589) (lf 15638241477) (lf 10939531304)) (node (node (lf 1225023080250851336) (lf 1044942876092203076) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 15369674949) (lf 3113076) (lf 7895918111459421437968)) (node (node (lf 31337759301641) (lf 10067296278) (lf 31337759301641) (lf 31337759301641)) (lf 14832672909) (lf 3424565) (lf 7822320290746845429784)) (node (lf 31338833174565) (lf 1777753) (lf 3211639) (lf 810742495222071340)))) (node (node (node (node (lf 1335429) (lf 116553870213166) (lf 1335429) (lf 1335429)) (lf 1351104630041640972) (lf 14564270233) (lf 963849490866135056)) (node (node (lf 684626317392527492) (lf 698140415546802196) (lf 684626317392527492) (lf 684626317392527492)) (lf 1515577) (lf 13282160193960214593576) (lf 98962489499700)) (node (node (lf 3556974613) (lf 792724803009429512) (lf 3556974613) (lf 3556974613)) (lf 57729796874311) (lf 3260681) (lf 810727104206766096)) (node (node (lf 972878684850667656) (lf 13288996934) (lf 972878684850667656) (lf 972878684850667656)) (lf 1712273) (lf 3227975) (lf 810734797835321374))) (node (node (node (lf 2483200005) (lf 98963563216948) (lf 2483200005) (lf 2483200005)) (lf 1360121175480811558) (lf 193520556769360) (lf 954846689523949592)) (node (node (lf 9887652990688889487364) (lf 85222218448918) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1548443) (lf 7852679253) (lf 963886881576763476)) (node (node (lf 7822230218758660702340) (lf 114358739402766) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 119310502125765) (lf 3375389) (lf 6641539518842936737816)) (node (node (lf 10671571086) (lf 13154304068) (lf 10671571086) (lf 10671571086)) (lf 119311307530437) (lf 3391835) (lf 86867861569566))) (node (node (node (lf 2617319431) (lf 954873078608461896) (lf 2617319431) (lf 2617319431)) (lf 16308920467) (lf 7315726437) (lf 954870333990141982)) (node (node (lf 9731956875) (lf 891802896575283236) (lf 9731956875) (lf 9731956875)) (lf 680003) (lf 2007273) (lf 684626312492679184)) (node (node (lf 10671546515) (lf 118757188632596) (lf 10671546515) (lf 10671546515)) (lf 128107132035209) (lf 3211559) (lf 963853888912736280)) (node (node (lf 125906229502117) (lf 828759099599945766) (lf 125906229502117) (lf 125906229502117)) (lf 48934106488855) (lf 3342697) (lf 954862082686615592))) (node (node (node (lf 13355901063) (lf 1098963530357309448) (lf 13355901063) (lf 13355901063)) (lf 103915996881045) (lf 15906676901) (lf 94564442800163)) (node (node (lf 97316510998665) (lf 1044949473161969744) (lf 97316510998665) (lf 97316510998665)) (lf 1630279) (lf 3187075) (lf 774698303832293392)) (node (node (lf 48929945329673) (lf 91270471270436) (lf 48929945329673) (lf 48929945329673)) (lf 129756332327052) (lf 3391803) (lf 7896161310237346398232)) (node (lf 57728185999399) (lf 53332287348761) (lf 3449251) (lf 900814488306450476)))) (node (node (node (node (lf 1597575) (lf 963880277192015918) (lf 1597575) (lf 1597575)) (lf 103915728511141) (lf 1810587) (lf 79171280199696)) (node (node (lf 900803498022609030) (lf 96767426330644) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737953443865) (lf 7584194667) (lf 116553870237760)) (node (node (lf 5704687637) (lf 1044931879700856840) (lf 5704687637) (lf 5704687637)) (lf 57729259986953) (lf 3244301) (lf 963849490866372624)) (node (node (lf 1269899) (lf 16376004724) (lf 1269899) (lf 1269899)) (lf 14430150867) (lf 3244363) (lf 963857187447619614))) (node (node (node (lf 10000343173) (lf 963869282746941492) (lf 10000343173) (lf 10000343173)) (lf 1450156) (lf 942183) (lf 83569326448664)) (node (node (lf 95117487743109) (lf 12349300792) (lf 95117487743109) (lf 95117487743109)) (lf 12685058221) (lf 13724904574675183108148) (lf 116555749425219)) (node (node (lf 47830836387863) (lf 7305649321597894688782) (lf 47830836387863) (lf 47830836387863)) (lf 114912455614601) (lf 3490077) (lf 7895918115857467949080)) (node (node (lf 352291) (lf 13288521798) (lf 352291) (lf 352291)) (lf 119311307415701) (lf 3375457) (lf 900806793335734302))) (node (node (node (lf 4764852231) (lf 117655261151318) (lf 4764852231) (lf 4764852231)) (lf 64324987412501) (lf 7852630117) (lf 86867861594142)) (node (node (lf 10671480967) (lf 882796796832153638) (lf 10671480967) (lf 10671480967)) (lf 1613893) (lf 16443580601) (lf 684626314640162832)) (node (node (lf 118208171532423) (lf 9002749779680795328532) (lf 118208171532423) (lf 118208171532423)) (lf 8560262138234951729288) (lf 3162411) (lf 7379508360984463310872)) (node (node (lf 1026915284114751620) (lf 101166881882168) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 119311441748167) (lf 3457393) (lf 109957605818408))) (node (node (node (lf 22541666230281) (lf 882790748511567884) (lf 22541666230281) (lf 22541666230281)) (lf 9002857885867424759956) (lf 9003074085041038983332) (lf 98959536537635)) (node (node (lf 936828446616682632) (lf 76974940848136) (lf 936828446616682632) (lf 936828446616682632)) (lf 98531217821732469624815622) (lf 3260675) (lf 7822194185559232315408)) (node (node (lf 84122774184073) (lf 108862657576996) (lf 84122774184073) (lf 84122774184073)) (lf 14027382927) (lf 3473729) (lf 963853890657894424)) (node (lf 57727112224777) (lf 12691792317210438565960) (lf 3391869) (lf 94565516705836))))) (node (node (node (node (node (lf 90117) (lf 963864884700430380) (lf 90117) (lf 90117)) (lf 3154485291) (lf 14564384981) (lf 3539325)) (node (node (lf 79791760605869319544422404) (lf 698139315632504846) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12416508055) (lf 7986798631) (lf 6442999854)) (node (node (lf 1543675923) (lf 101164197019656) (lf 1543675923) (lf 1543675923)) (lf 963880284776317062) (lf 3350935) (lf 79169132544016)) (node (node (lf 119307280490633) (lf 11006820388) (lf 119307280490633) (lf 119307280490633)) (lf 62128917192777) (lf 3195205) (lf 6641602572536254922782))) (node (node (node (lf 872488965) (lf 117654187327534) (lf 872488965) (lf 872488965)) (lf 130304007577741) (lf 6510338079) (lf 810731499300347928)) (node (node (lf 9597722763) (lf 85222084231188) (lf 9597722763) (lf 9597722763)) (lf 12416622745) (lf 15906668716) (lf 954873085252239432)) (node (node (lf 99516071190661) (lf 114358605185036) (lf 99516071190661) (lf 99516071190661)) (lf 48933166948361) (lf 3490065) (lf 7896161305839299887120)) (node (node (lf 34636696838159) (lf 127555697705016) (lf 34636696838159) (lf 34636696838159)) (lf 1744981) (lf 3391829) (lf 7822230222052832739358))) (node (node (node (lf 13221601413) (lf 109958679560256) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 548899) (lf 810737553727979550)) (node (node (lf 1171471) (lf 15570526312) (lf 1171471) (lf 1171471)) (lf 175926223028280) (lf 16443416757) (lf 117660831318102)) (node (node (lf 10268893331) (lf 82473304375316) (lf 10268893331) (lf 10268893331)) (lf 128107132035269) (lf 3522847) (lf 774702701878804504)) (node (node (lf 1466531) (lf 127557845188696) (lf 1466531) (lf 1466531)) (lf 9003002018649834406036) (lf 3539297) (lf 963857188119035934))) (node (node (node (lf 10134560903) (lf 10402988040) (lf 10134560903) (lf 10134560903)) (lf 11363716797751741530132) (lf 6778560549) (lf 109962102112296)) (node (node (lf 44531361898505) (lf 118759068229720) (lf 44531361898505) (lf 44531361898505)) (lf 11953940565910645915652) (lf 15638143161) (lf 711647910256951312)) (node (node (lf 13745439023113) (lf 90170020102166) (lf 13745439023113) (lf 13745439023113)) (lf 15906513093) (lf 3359023) (lf 963853888912883736)) (node (node (lf 56628003266567) (lf 891813889208533048) (lf 56628003266567) (lf 56628003266567)) (lf 118761685926038) (lf 3277173) (lf 900814488306303020)))) (node (node (node (node (lf 1106053) (lf 98962489376814) (lf 1106053) (lf 1106053)) (lf 94569476931722) (lf 14564368585) (lf 79169132453904)) (node (node (lf 84122371432581) (lf 972862741193359374) (lf 84122371432581) (lf 84122371432581)) (lf 12349489302) (lf 108807456308923179341512744) (lf 963869287243235380)) (node (node (lf 1220629) (lf 118756383326216) (lf 1220629) (lf 1220629)) (lf 57729259987013) (lf 3547567) (lf 810727102059282448)) (node (node (lf 972861642219094152) (lf 11141038118) (lf 972861642219094152) (lf 972861642219094152)) (lf 1513271052884049936) (lf 3342661) (lf 7895981169550786134046))) (node (node (node (lf 1409392645) (lf 954862082686713908) (lf 1409392645) (lf 1409392645)) (lf 8707709976289488486540) (lf 1585320401457315920) (lf 900803493190197272)) (node (node (lf 1140957195) (lf 972862741730230294) (lf 1140957195) (lf 1140957195)) (lf 172627486720042) (lf 7718199347) (lf 963886874261880867)) (node (node (lf 810731505810817156) (lf 90169483231246) (lf 810731505810817156) (lf 810731505810817156)) (lf 57729796874249) (lf 3162391) (lf 963849492611383312)) (node (node (lf 1288081174635470862) (lf 118760409858116) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 64327135043605) (lf 3211609) (lf 900806791725056030))) (node (node (node (lf 1105927) (lf 117654187327552) (lf 1105927) (lf 1105927)) (lf 16308936883) (lf 1990851) (lf 954849988058570782)) (node (node (lf 25840603750407) (lf 747687708499165220) (lf 25840603750407) (lf 25840603750407)) (lf 565315) (lf 205616661282902) (lf 6346364587667236257808)) (node (node (lf 118208171548823) (lf 107762072190996) (lf 118208171548823) (lf 118208171548823)) (lf 128106595131529) (lf 3309861) (lf 810731499300438040)) (node (node (lf 88255274414891845003001860) (lf 16375529588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1761367) (lf 3178857) (lf 116553870065704))) (node (node (node (lf 11208351879) (lf 882790748243132424) (lf 11208351879) (lf 11208351879)) (lf 101716973625493) (lf 15638241445) (lf 900814488306286627)) (node (node (lf 97316511015053) (lf 1098986071620747332) (lf 97316511015053) (lf 97316511015053)) (lf 14295801989) (lf 3113068) (lf 711647912404434960)) (node (node (lf 48929945346057) (lf 7305739397988488773654) (lf 48929945346057) (lf 48929945346057)) (lf 15906414733) (lf 3178809) (lf 7896107267041817853976)) (node (lf 22542605918217) (lf 53332287348821) (lf 3252619) (lf 7822230229749414133804)))) (node (node (node (node (lf 1597573) (lf 117653516058670) (lf 1597573) (lf 1597573)) (lf 1351139264859291684) (lf 778323) (lf 963849490866397200)) (node (node (lf 7379382255801213173892) (lf 10403086356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737953542185) (lf 15638241481) (lf 107214464090164)) (node (node (lf 5704458261) (lf 828759097586679816) (lf 5704458261) (lf 5704458261)) (lf 44535120453641) (lf 3293449) (lf 810727105280507920)) (node (node (lf 972878684850651272) (lf 13960085584) (lf 972878684850651272) (lf 972878684850651272)) (lf 14027399313) (lf 3260743) (lf 86865713938462))) (node (node (node (lf 4630683653) (lf 7822320306140008218676) (lf 4630683653) (lf 4630683653)) (lf 1360112928808026126) (lf 843877) (lf 954870333587488792)) (node (node (lf 95117487743115) (lf 11007123492) (lf 95117487743115) (lf 95117487743115)) (lf 1466539) (lf 7852679221) (lf 116559172075604)) (node (node (lf 954862087049461892) (lf 9530425358) (lf 954862087049461892) (lf 954862087049461892)) (lf 128106595147973) (lf 3391773) (lf 711652308303462424)) (node (node (lf 87421510402190) (lf 114362497499206) (lf 87421510402190) (lf 87421510402190)) (lf 117112149942421) (lf 3490139) (lf 86868935311390))) (node (node (node (lf 4764803079) (lf 963880277863219272) (lf 4764803079) (lf 4764803079)) (lf 1482805) (lf 7852597349) (lf 963857187447529502)) (node (node (lf 9731956871) (lf 972867689868099620) (lf 9731956871) (lf 9731956871)) (lf 1614019) (lf 2007257) (lf 7379382255796850196496)) (node (node (lf 118208171532435) (lf 127553281785876) (lf 118208171532435) (lf 118208171532435)) (lf 128107668906121) (lf 3309863) (lf 83569326538776)) (node (node (lf 125905692565637) (lf 1044931881714122790) (lf 125905692565637) (lf 125905692565637)) (lf 65426915254295) (lf 3195245) (lf 98962489376808))) (node (node (node (lf 13356032135) (lf 85221278924808) (lf 13356032135) (lf 13356032135)) (lf 134702322458773) (lf 16443547845) (lf 94568939520044)) (node (node (lf 114908697043081) (lf 1044953871208480856) (lf 114908697043081) (lf 114908697043081)) (lf 12027736550504451858498) (lf 3195139) (lf 6641602564839673528336)) (node (node (lf 48932092846101) (lf 11812503588) (lf 48932092846101) (lf 48932092846101)) (lf 129757137731724) (lf 3350935) (lf 954846690329395224)) (node (lf 57727112241161) (lf 53332287332425) (lf 3187075) (lf 954857684640202796)))) (node (node (node (node (lf 1335443) (lf 109957605818414) (lf 1335443) (lf 1335443)) (lf 97318390243469) (lf 1728667) (lf 107212048171024)) (node (node (lf 900803498022609028) (lf 882790749048438804) (lf 900803498022609028) (lf 900803498022609028)) (lf 1405154423310975000) (lf 7584194661) (lf 117653516083264)) (node (node (lf 83418980840614172431630340) (lf 78074720927756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 48933703852101) (lf 3211535) (lf 79171280175120)) (node (node (lf 19059081228) (lf 1441910) (lf 19059081228) (lf 19059081228)) (lf 16309199059) (lf 3293515) (lf 86867861422110))) (node (node (node (lf 11074084997) (lf 963869283820683316) (lf 11074084997) (lf 11074084997)) (lf 11879678096) (lf 843843) (lf 83569326710808)) (node (node (lf 9731940485) (lf 13154607172) (lf 9731940485) (lf 9731940485)) (lf 4362592303) (lf 16443662549) (lf 116561319690324)) (node (node (lf 47830836371475) (lf 7969732108252646506510) (lf 47830836371475) (lf 47830836371475)) (lf 128107668906183) (lf 3522845) (lf 711652310450946072)) (node (node (lf 417827) (lf 118761215164496) (lf 417827) (lf 417827)) (lf 121510330671253) (lf 3408225) (lf 900806794409476126))) (node (node (node (lf 2617434119) (lf 698134917183275016) (lf 2617434119) (lf 2617434119)) (lf 31339638464533) (lf 7315693637) (lf 86868935335966)) (node (node (lf 711647915559436422) (lf 891803996086911014) (lf 711647915559436422) (lf 711647915559436422)) (lf 11953940565910847266882) (lf 16443449529) (lf 684626315713904656)) (node (node (lf 14429708439) (lf 9002758786880050085908) (lf 14429708439) (lf 14429708439)) (lf 8560262142083443769480) (lf 3309867) (lf 810731502253277208)) (node (node (lf 1026919682161262724) (lf 891820490170613828) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 119311441748119) (lf 3482023) (lf 116554675683368))) (node (node (node (lf 40133852274697) (lf 972862741059141644) (lf 40133852274697) (lf 40133852274697)) (lf 9002839869819446395028) (lf 7986815079) (lf 98960543219758)) (node (node (lf 7674638247921714299016) (lf 78074452492296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12027736550504384708614) (lf 3285391) (lf 7895981161854204739600)) (node (node (lf 101715094462613) (lf 114360215797796) (lf 101715094462613) (lf 101715094462613)) (lf 1712271) (lf 3506497) (lf 83570400690200)) (node (lf 57728185999369) (lf 12691760790363645214744) (lf 3416479) (lf 7896107278036934131756))))) (node (node (node (node (node (lf 548869) (lf 963864885774172204) (lf 548869) (lf 548869)) (lf 3154468875) (lf 119311441764505) (lf 3383707)) (node (node (lf 79791760605869320014209030) (lf 738675560569667598) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 12013854871) (lf 6912794663) (lf 98960341893155)) (node (node (lf 10134659219) (lf 107761266884616) (lf 10134659219) (lf 10134659219)) (lf 1646665) (lf 3416479) (lf 954842291477266448)) (node (node (lf 119309428007061) (lf 11812519974) (lf 119309428007061) (lf 119309428007061)) (lf 53331750363153) (lf 3227973) (lf 774706001621647390))) (node (node (node (lf 1409359877) (lf 117655261069358) (lf 1409359877) (lf 1409359877)) (lf 130303739076749) (lf 6376054815) (lf 810737553325326360)) (node (node (lf 11476787339) (lf 10403102742) (lf 11476787339) (lf 11476787339)) (lf 516147) (lf 62129722695761) (lf 963880284506996808)) (node (node (lf 117108257235077) (lf 127552744914956) (lf 117108257235077) (lf 117108257235077)) (lf 57729259970569) (lf 3522833) (lf 954842292282884112)) (node (node (lf 1288063580368977934) (lf 12348997688) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 64327403610181) (lf 3424597) (lf 7896017198347805163550))) (node (node (node (lf 11074183301) (lf 963886874261880896) (lf 11074183301) (lf 11074183301)) (lf 11289920812058490978322) (lf 106994141370981130044981282) (lf 86865915412510)) (node (node (lf 25839664226311) (lf 15838961772) (lf 25839664226311) (lf 25839664226311)) (lf 175926223028280) (lf 1103514964915290292) (lf 10939662432)) (node (node (lf 118207768879251) (lf 90169885884436) (lf 118207768879251) (lf 118207768879251)) (lf 114912455598217) (lf 3178789) (lf 774702703086764056)) (node (node (lf 1351717) (lf 14496481368) (lf 1351717) (lf 1351717)) (lf 9002984002601856041108) (lf 3162467) (lf 963857189192777758))) (node (node (node (lf 11208302727) (lf 738675560167014408) (lf 11208302727) (lf 11208302727)) (lf 101716973740197) (lf 15906709733) (lf 109955995164712)) (node (node (lf 44531361882121) (lf 1044936279022436408) (lf 44531361882121) (lf 44531361882121)) (lf 14295834821) (lf 134155989614776) (lf 7379409277394614468624)) (node (node (lf 31337759301653) (lf 108861718052886) (lf 31337759301653) (lf 31337759301653)) (lf 14027366541) (lf 3408175) (lf 83569326686232)) (node (node (lf 10847144904496058220550) (lf 972878682501349432) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 118761685827734) (lf 3309941) (lf 954857684640055340)))) (node (node (node (node (lf 1138821) (lf 98963563118638) (lf 1138821) (lf 1138821)) (lf 1417261) (lf 119311307448473) (lf 900827137522073616)) (node (node (lf 110510650499205) (lf 1044920335231418382) (lf 110510650499205) (lf 110510650499205)) (lf 12349390998) (lf 13282128667113555558440) (lf 98962489376803)) (node (node (lf 3556941843) (lf 127552476479496) (lf 3556941843) (lf 3556941843)) (lf 40136939708425) (lf 3178761) (lf 7822230214356251344912)) (node (node (lf 972878684850667668) (lf 12349472824) (lf 972878684850667668) (lf 972878684850667668)) (lf 12396716473473078722576) (lf 3162439) (lf 774706003769131038))) (node (node (node (lf 2483134469) (lf 963869282075672628) (lf 2483134469) (lf 2483134469)) (lf 8707709974640019669132) (lf 193520556818520) (lf 900827138058944536)) (node (node (lf 3020005387) (lf 1044920335768289302) (lf 3020005387) (lf 3020005387)) (lf 1548467) (lf 134156727763122) (lf 963886879429279828)) (node (node (lf 954846693886673028) (lf 11812323342) (lf 954846693886673028) (lf 954846693886673028)) (lf 57730333745161) (lf 3277079) (lf 79172354179088)) (node (node (lf 87421510402190) (lf 127556503011396) (lf 87421510402190) (lf 87421510402190)) (lf 12544182333624451366932) (lf 3277145) (lf 954849988058808350))) (node (node (node (lf 1006706695) (lf 117655261069376) (lf 1006706695) (lf 1006706695)) (lf 1466515) (lf 1990819) (lf 954852741804097566)) (node (node (lf 9961376916589078724614) (lf 828752501791981604) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 581699) (lf 1684411689229664342) (lf 684626311284719632)) (node (node (lf 118207768879239) (lf 108861583835156) (lf 118207768879239) (lf 118207768879239)) (lf 128107668971721) (lf 3326245) (lf 83567179055128)) (node (node (lf 88255274414894044026257412) (lf 828759099465728036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 48934106587159) (lf 3211625) (lf 6442827816))) (node (node (node (lf 13355835527) (lf 972862740790706184) (lf 13355835527) (lf 13355835527)) (lf 134702591025317) (lf 16443613413) (lf 954857684640227372)) (node (node (lf 97316511015049) (lf 107762542362692) (lf 97316511015049) (lf 97316511015049)) (lf 15369543813) (lf 25502318700) (lf 711647913478176784)) (node (node (lf 48932092846103) (lf 7969822184643240591382) (lf 48932092846103) (lf 48932092846103)) (lf 129757137731780) (lf 3211577) (lf 900803494800850968)) (node (lf 57727112241189) (lf 48934106603545) (lf 3277175) (lf 810742497369554988)))) (node (node (node (node (lf 1138823) (lf 6442975278) (lf 1138823) (lf 1138823)) (lf 1351139264859291660) (lf 190221820510282) (lf 963877532305375248)) (node (node (lf 900799099506311300) (lf 738675560972320788) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737953542169) (lf 15638233288) (lf 109964249595968)) (node (node (lf 46732801155093) (lf 882802293115224072) (lf 46732801155093) (lf 46732801155093)) (lf 57730333745223) (lf 3326217) (lf 900799095143661584)) (node (node (lf 1302683) (lf 14496956504) (lf 1302683) (lf 1302683)) (lf 14027399313) (lf 3293511) (lf 900806791724908574))) (node (node (node (lf 4630814725) (lf 900818887963639860) (lf 4630814725) (lf 4630814725)) (lf 1360121175480811534) (lf 827459) (lf 963853888912908312)) (node (node (lf 9731940491) (lf 11141341222) (lf 9731940491) (lf 9731940491)) (lf 1466523) (lf 7852564533) (lf 116554675683395)) (node (node (lf 954862087250813060) (lf 6125057700878335901710) (lf 954862087250813060) (lf 954862087250813060)) (lf 110514274869385) (lf 3440925) (lf 7379409281792660979736)) (node (node (lf 303139) (lf 118760544075846) (lf 303139) (lf 303139)) (lf 121510599237829) (lf 3539291) (lf 7822320294045380313118))) (node (node (node (lf 1543626759) (lf 963886874932985940) (lf 1543626759) (lf 1543626759)) (lf 29140480991253) (lf 7047258181) (lf 963857187447791646)) (node (node (lf 10671497359) (lf 1044925283906158628) (lf 10671497359) (lf 10671497359)) (lf 1630403) (lf 2007225) (lf 7822104113566684741648)) (node (node (lf 14429642899) (lf 134150351650836) (lf 14429642899) (lf 14429642899)) (lf 8560262142083443769540) (lf 3326247) (lf 83570400280600)) (node (node (lf 810742502000967812) (lf 972878686393663544) (lf 810742502000967812) (lf 810742502000967812)) (lf 65426780905495) (lf 3285391) (lf 6442975272))) (node (node (node (lf 7305658333200028598407) (lf 738675560435449868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6936804533563976614036) (lf 16443547813) (lf 94564442988588)) (node (node (lf 114910844559501) (lf 1098997066737025112) (lf 114910844559501) (lf 114910844559501)) (lf 12027664485213765386246) (lf 3219847) (lf 774698305040252944)) (node (node (lf 48932092846089) (lf 101166076067876) (lf 48932092846089) (lf 48932092846089)) (lf 129757137633420) (lf 3375425) (lf 954846691403137048)) (node (lf 31338833158153) (lf 53332287332377) (lf 3219847) (lf 963864884029161516)))) (node (node (node (node (lf 1597587) (lf 963886874261880878) (lf 1597587) (lf 1597587)) (lf 130304007577765) (lf 14765670554) (lf 711652308504789016)) (node (node (lf 1006739467) (lf 972862741596012564) (lf 1006739467) (lf 1006739467)) (lf 12416622745) (lf 7584194605) (lf 6442999872)) (node (node (lf 99516071190675) (lf 6051171644292049518604) (lf 99516071190675) (lf 99516071190675)) (lf 57729796874309) (lf 3244303) (lf 79172353916944)) (node (node (lf 2326548) (lf 108863999754296) (lf 2326548) (lf 2326548)) (lf 14295916691) (lf 3178833) (lf 86868935163934))) (node (node (node (lf 13221568645) (lf 98963563479092) (lf 13221568645) (lf 13221568645)) (lf 11879678096) (lf 942187) (lf 107212585041944)) (node (node (lf 11611021453) (lf 13288824902) (lf 11611021453) (lf 11611021453)) (lf 4362592287) (lf 16443662517) (lf 117654187327555)) (node (node (lf 47830836371463) (lf 8560027918612425900046) (lf 47830836371463) (lf 47830836371463)) (lf 119310502125705) (lf 3359007) (lf 810731499300388888)) (node (node (lf 1351843) (lf 127557308317776) (lf 1351843) (lf 1351843)) (lf 134704470204565) (lf 3473761) (lf 7896161313535881281566))) (node (node (node (lf 4764917767) (lf 698136016694919176) (lf 4764917767) (lf 4764917767)) (lf 64325255864357) (lf 7315693605) (lf 94568939094056)) (node (node (lf 1187857) (lf 972868789379727398) (lf 1187857) (lf 1187857)) (lf 11953868501719538221060) (lf 1908953) (lf 6346391609265000529936)) (node (node (lf 14429642887) (lf 9002839851673342902292) (lf 14429642887) (lf 14429642887)) (lf 8560262142083443753096) (lf 3375405) (lf 810731503327019032)) (node (node (lf 8412526040113556504708) (lf 1044942877501489220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 119311441649815) (lf 3178869) (lf 116555749425192))) (node (node (node (lf 79790579942186610048679940) (lf 1044920335097200652) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 9002857884217955877012) (lf 7047274567) (lf 109964249595950)) (node (node (lf 936845489248256140) (lf 90169080578056) (lf 936845489248256140) (lf 936845489248256140)) (lf 14430052551) (lf 3293443) (lf 774698307187736592)) (node (node (lf 101715094462601) (lf 118758262374436) (lf 101715094462601) (lf 101715094462601)) (lf 1630351) (lf 3522881) (lf 86864505929758)) (node (lf 10920940896786378440740) (lf 12691792317210438467608) (lf 3441021) (lf 900814489917128748))))) (node (node (node (node (node (lf 548875) (lf 98960341893166) (lf 548875) (lf 548875)) (lf 90068884478223274941366282) (lf 14564384969) (lf 684626310546522128)) (node (node (lf 79791760605869320014209028) (lf 96767426281486) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 101167016493206) (lf 1908841) (lf 954862087988478004)) (node (node (lf 14161191059) (lf 108860778528776) (lf 14161191059) (lf 14161191059)) (lf 44535120453701) (lf 3482023) (lf 963849490866225168)) (node (node (lf 119309428007049) (lf 101166210285606) (lf 119309428007049) (lf 119309428007049)) (lf 62127843385361) (lf 3260741) (lf 7379472335485979164702))) (node (node (node (lf 2483101701) (lf 7516979246) (lf 2483101701) (lf 2483101701)) (lf 6936768500368374268044) (lf 53332690018385) (lf 810731500307120152)) (node (node (lf 765696608578928779) (lf 738675561106538518) (lf 765696608578928779) (lf 765696608578928779)) (lf 516139) (lf 202317723697232) (lf 109964249792584)) (node (node (lf 117110136316053) (lf 9396207628) (lf 117110136316053) (lf 117110136316053)) (lf 57730333810761) (lf 3178773) (lf 954842293356625936)) (node (node (lf 1288081172555022350) (lf 108864805060676) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 48933972254741) (lf 3539285) (lf 810734800788160542))) (node (node (node (lf 13221666949) (lf 116554675683392) (lf 13221666949) (lf 13221666949)) (lf 1482931) (lf 1876163) (lf 900806791725080606)) (node (node (lf 25840603766799) (lf 16375832692) (lf 25840603766799) (lf 25840603766799)) (lf 21475369022) (lf 1684411689229664342) (lf 7516979267)) (node (node (lf 87421443301511) (lf 11812372500) (lf 87421443301511) (lf 87421443301511)) (lf 128107668906181) (lf 3195173) (lf 7822194189957278826520)) (node (node (lf 29140078370853) (lf 15570223208) (lf 29140078370853) (lf 29140078370853)) (lf 9003002017000365523092) (lf 3309923) (lf 86868935573534))) (node (node (node (lf 13355786375) (lf 747682759421771784) (lf 13355786375) (lf 13355786375)) (lf 99517816152213) (lf 16443580645) (lf 116559171977256)) (node (node (lf 1225023080250851340) (lf 972885282054144068) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 15369576645) (lf 25502318700) (lf 7822131135164449013776)) (node (node (lf 48929945346069) (lf 127553416003606) (lf 48929945346069) (lf 48929945346069)) (lf 15906513037) (lf 3277107) (lf 83570400428056)) (node (lf 11208507526) (lf 118211594469526) (lf 3162487) (lf 94564442816556)))) (node (node (node (node (lf 1204357) (lf 109955995140142) (lf 1204357) (lf 1204357)) (lf 59926403915789) (lf 14564368537) (lf 954870333050617872)) (node (node (lf 110511187435657) (lf 1098963530759962638) (lf 110511187435657) (lf 110511187435657)) (lf 11946737814) (lf 13282160193960348811304) (lf 98966986031156)) (node (node (lf 5704425491) (lf 9127772168) (lf 5704425491) (lf 5704425491)) (lf 48933703852103) (lf 3211529) (lf 7896017190651223769104)) (node (node (lf 7969822186296669536392) (lf 13154779204) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1712329) (lf 3211591) (lf 774706004842872862))) (node (node (node (lf 4630618117) (lf 98962489475124) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488437388) (lf 193520556818512) (lf 954852741401444376)) (node (node (lf 3020038157) (lf 1098963531296833558) (lf 3020038157) (lf 3020038157)) (lf 1548459) (lf 2007157) (lf 963886874261880899)) (node (node (lf 954862087250813074) (lf 108861181181966) (lf 954862087250813074) (lf 954862087250813074)) (lf 114912455614661) (lf 3408153) (lf 711652307095502872)) (node (node (lf 10671571094) (lf 134153572876356) (lf 10671571094) (lf 10671571094)) (lf 12544308436063486623764) (lf 3359067) (lf 963857187447767070))) (node (node (node (lf 1543577607) (lf 7516979264) (lf 1543577607) (lf 1543577607)) (lf 1990835) (lf 133056209371298) (lf 954849988058832926)) (node (node (lf 9961448974183116652550) (lf 882795697320525860) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 614467) (lf 205616661184598) (lf 6641512492847125954576)) (node (node (lf 14429659287) (lf 114359142055956) (lf 14429659287) (lf 14429659287)) (lf 119311039013001) (lf 3162407) (lf 900803493190025240)) (node (node (lf 99517413499013) (lf 8560181053094384680996) (lf 99517413499013) (lf 99517413499013)) (lf 65426915254343) (lf 3309929) (lf 900818886352863272))) (node (node (node (lf 11208417415) (lf 1044920334828765192) (lf 11208417415) (lf 11208417415)) (lf 134702591025301) (lf 15906676933) (lf 963864884028997667)) (node (node (lf 114908697059465) (lf 1044943975603830854) (lf 114908697059465) (lf 114908697059465)) (lf 8412670170696942895236) (lf 3162371) (lf 900799095143464976)) (node (node (lf 31337759285257) (lf 828744802727559190) (lf 31337759285257) (lf 31337759285257)) (lf 120960239304844) (lf 3359035) (lf 900803495874592792)) (node (lf 31338833174537) (lf 53332287348809) (lf 3309943) (lf 810742498443296812)))) (node (node (node (node (lf 1204359) (lf 7516717102) (lf 1204359) (lf 1204359)) (lf 97318390292645) (lf 1810643) (lf 79171279937552)) (node (node (lf 900803497552822404) (lf 747682760227078164) (lf 900803497552822404) (lf 900803497552822404)) (lf 31339638497305) (lf 1941613) (lf 116553870213155)) (node (node (lf 3556941829) (lf 891809492369981448) (lf 3556941829) (lf 3556941829)) (lf 48933166964745) (lf 3178765) (lf 954842291477413904)) (node (node (lf 1269907) (lf 15570698344) (lf 1269907) (lf 1269907)) (lf 5839167571) (lf 3342663) (lf 954849988058660894))) (node (node (node (lf 9463472261) (lf 954862083492184116) (lf 9463472261) (lf 9463472261)) (lf 1360121175480778766) (lf 827427) (lf 963877532842246168)) (node (node (lf 11610988683) (lf 1441947) (lf 11610988683) (lf 11610988683)) (lf 103366039781530) (lf 7852433461) (lf 116561319559252)) (node (node (lf 1237015) (lf 7231862345302922264590) (lf 1237015) (lf 1237015)) (lf 128107132035271) (lf 3473693) (lf 7822131139562495524888)) (node (node (lf 319523) (lf 127556637229126) (lf 319523) (lf 319523)) (lf 134704738771141) (lf 3318163) (lf 7896107270340352737310))) (node (node (node (lf 2617368583) (lf 116555749523540) (lf 2617368583) (lf 2617368583)) (lf 64324987412517) (lf 7047258149) (lf 963877533244899358)) (node (node (lf 10671480971) (lf 828753601303609382) (lf 10671480971) (lf 10671480971)) (lf 1728707) (lf 16443580633) (lf 7895891089861657165840)) (node (node (lf 10671546503) (lf 9933078548) (lf 10671546503) (lf 10671546503)) (lf 7969930299079227113608) (lf 3457321) (lf 810731500105793560)) (node (node (lf 1026919682631049378) (lf 1044936280431722552) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 103366625961301253300994070) (lf 3408241) (lf 963880277192015912))) (node (node (node (lf 1122313) (lf 96767426265100) (lf 1122313) (lf 1122313)) (lf 9002857885867424759972) (lf 15369543845) (lf 107213927219244)) (node (node (lf 114910844559497) (lf 127553751662696) (lf 114910844559497) (lf 114910844559497)) (lf 12027736542807803314182) (lf 3227907) (lf 7379472327789397770256)) (node (node (lf 10330428896601853558792) (lf 107763145932836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1712327) (lf 3408193) (lf 963853889584152600)) (node (lf 57728185999397) (lf 53332287234073) (lf 3375485) (lf 94564442964012)))) (node (node (node (node (lf 7158066364012550996100) (lf 116554675683374) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 103915728511117) (lf 1810645) (lf 774702703288090648)) (node (node (lf 2885787659) (lf 1044920335634071572) (lf 2885787659) (lf 2885787659)) (lf 1515701) (lf 13429734148749317144620) (lf 13087014976)) (node (node (lf 117108257235091) (lf 90169349013516) (lf 117108257235091) (lf 117108257235091)) (lf 44535120437257) (lf 3408145) (lf 7822320286348798918672)) (node (node (lf 2326540) (lf 114361557975096) (lf 2326540) (lf 2326540)) (lf 16309215443) (lf 3211601) (lf 810734798640676894))) (node (node (node (lf 10000375941) (lf 954873077803057216) (lf 10000375941) (lf 10000375941)) (lf 1450128) (lf 876611) (lf 83570400452632)) (node (node (lf 11610988677) (lf 13959913552) (lf 11610988677) (lf 11610988677)) (lf 4228243487) (lf 16443547861) (lf 117660831187030)) (node (node (lf 10256777027746147745798) (lf 8707601871202370748430) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 128106595147913) (lf 3408159) (lf 900803493189976088)) (node (node (lf 1368227) (lf 134154378182736) (lf 1368227) (lf 1368227)) (lf 9003002018649834406084) (lf 3490145) (lf 954849988864278558))) (node (node (node (lf 4765048839) (lf 698139315229851656) (lf 4765048839) (lf 4765048839)) (lf 64325255864341) (lf 7852564549) (lf 10939121704)) (node (node (lf 9346855575561) (lf 1044926383417786406) (lf 9346855575561) (lf 9346855575561)) (lf 11953940559313576148996) (lf 1908921) (lf 711647909048991760)) (node (node (lf 7895918115861830975622) (lf 7969930269934786052116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1486246156182241290) (lf 3391789) (lf 900803493190172696)) (node (node (lf 1368103) (lf 1044943977013116998) (lf 1368103) (lf 1368103)) (lf 118761685926086) (lf 3195253) (lf 7516979240))) (node (node (node (lf 79791760533807327459983364) (lf 1098963530625744908) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 9002857885867424645268) (lf 7047274535) (lf 116553870237742)) (node (node (lf 936845489248239752) (lf 91268592222216) (lf 936845489248239752) (lf 936845489248239752)) (lf 13490512007) (lf 3318163) (lf 774698308261478416)) (node (node (lf 119307280507017) (lf 127554355527716) (lf 119307280507017) (lf 119307280507017)) (lf 13960265870) (lf 3547567) (lf 954849988058611742)) (node (lf 10920940896786378424328) (lf 12691792317210304249880) (lf 3473789) (lf 900814490990870572))))))
set_option maxRecDepth 524288 in
private def p17496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ec15545718c0a15c2122c5d5048916862ea85ec86bf17ac1af459b8bd61682277c5f309dd11162e484448b33171c22244158b6a10522b8c5af0829159e2d984148ab716c420a435f8b320d7a27cc59b06bd0aae2b882aa848b159c12242078ab6081a004c4f9001113de27b800889df13bc00444fd89fa0022280c50100112a9e02f8aa688bb0c5c55541c988ba0722534c05f14d106ce0ca81b2949307dc5244109832e0422105c1c1041507760de81dc83b706f40ed41d7837a075a0ecc1bd03b10c0e16a830283ab06f40ea41ad832a06b2574c06b03cd2b9e02c805f12692b96159828895c703c40484ad586422b52570c06302fa025a0f2c47f036e29840f2422f80ca079a114c229055e08ba56fc0ed01212b760768a9c951f00cc5474adb84a604c22aac5730aa92b2e0f88aca95b30a0415b4ad7807a0d245434ad58066291c5098a8e8a5b07c42964ad380ca025a530ca6109192b46279858e8b4717ec2d14a8f859611545474ac380a212345618ac6959f283c1604ac5859a2b121ddc10708390ece1dd83b285c30b2c1704acd836e0792565c1b708fe0792278c47d09e12b2623e82f6958f00940b88082958b0f4417c45d18a2a17442454ac38ba21452560c10302ce04fa557c181155d2a160388a848beb107c1e145d38bea174a55fc45f075612e255ec183155d2a9623483b9154915be302856f05552aee0818167074e00cc08d4ab982e20ea41fd4ab785ea01fa551c3d115452ad621982f685eb14542b98597059a0bd2551c2cd03de12145518aa69567060c01c80929543017c5508aa6879305e404b43c5878a105c1e4408580be0212550caa10aa92ac627f84b8955f00e404b42ef85a60bba551ca9705f1160e2c185f500be2a8a295c5f30a552a7e21b843303c9021654f8a97036e0212556c103027d2a1616a833b15092a5e54b85949557014c54f45898666125227fc4ff0b11179e2f985e6899f133c03f4aa38b1e29a2043caa300fd021624181e4800302140008086954b0b4c5524a638a6614fa267ca630b05132e267843909952aa60148a92954b011c5524aa7836e12140f24aa5868e0bba551c515154315cc2cb8a68953f0b3424083cf05f12a760c380988a9f12a4266452d84be153c2964a9b8016006423983b705dd2a6650d858e952f16dc2a94a9588a2123253ac48d14ae172a10fc21f14e92a4e165845f074a0b8252dc2d5066a296a202c40515230e641f14a8f874e0b8252ec473076e2972501c2d314052a3653c80531517173c544c0830a2716dc2894a8782fe018c04b4a49836a2922296c1b70a5914762f5851c950b0f74181452d88fe016c0f2427f8baa14b213dc27f055a09ea541c2fd07bd2a065408a8312fe07d44d14a8383f207ec4ba4a81921a240c0fb88fc899317cc2f384c894ff06f402081d494fb0af42118a3a94f7041409545ff8bfe15862ed856094f311f42464a77840608d21d9c3b30839129e1c484a694eb028c0604a7381ae007a538c10502bd17462b985d094df11bc25141c9836a00b410781c894db028c06d4a6b873612b22efc5f50bbd297e0e08209003d16360298a5e89e31434278858d05ed29a624282f7859a0bda533c2cd00be0be22f1c5d50bc5299604085478a8e298e2fa850e94c328042e54a5f859a0bdc04085f18b1a17cc28645a58be2169252ec2d30692296e01e82ee8bf300242a285f309dd07360da8a15039914162fc850514b316ec21642df85960b7a179c47b059a0bca52bc5f30b1929564b9899703da2612529c41906dd29460da81c8949f018c0494a4d80e60dfa525c2cb08aa0c7416f4a4984b6115c01881ca948f1154190848c8a9f0a6c2a785f30ad5029605280da948b041409641b3829606ca51dca3b0859290e20f82e506dd290615d82c6947f108451ec42f14770b1c27ac5bf0b8215ea0d7c195035d04d621683a9033904be097800f0269026e0de803b08ea09b40ed40998136002c04c44f3801213d42794a3994521442512c05301ba289411f8990946f115c0e44a2581ca014c0268377144a24c20f3c1bf03cd28d620f83729467091c1444a31808e04c22d6c54d0ad913ee27d85ad07f528be16981bd0092007a516c399083928ae20f841c8bcb28ac24644ff89fe1792515c5cd0a9b17d42a345038a061532053c199014d28a62ea85ac8a17150c217850b0b8514f629e86050b71047e08f8125003d289e20f83c0944b0dec1be89b29447285c2174a21932624b41bc89908a3317ac28c4a1f823628762c385298baa14a250dc5f50b0516a630285a8943314cc2dd455f8bf6157a50bc9f90b7528562c485b70a9516ae1fd85830bea16aa509c5830bea17322b4c5690be217f22ecc5390c01141e09482eb0791129e505849d0bfe129c28385d8942307040e182b6941f15dc299c5fb0a65148e50482c28a131424291455989e215641034a0d821612bc1e14215893a0852505c49d09d528264fc8576940f08fc1154a05832a05240d74a0388e60bba500c5f30a9d27fe161857d8a1615f22e2c4f10b8a11122b1c6050ac527f6082801e836306540d849fb87320f0a2ebc4a709d6175c4fcc5fb0bf127de15e82c713eb06ac4f9c57513e3181429e49ef857627b616380af0af6067c29cc5090a7127ae05789e9833e039c29985fb0a3d279e21182bd0351) (ReplayFast.packedGroup 6 0x54c0ac801e83bb09cc0ee4b2785a60db2592c15b035d2c8e0a581ae9643055c0d64b1f962628642164b1d96262c6e50c842e963310c407385258a4a170a58bc1ab162b14f42164b13815e067a0eec47503b92c460a2840907c52c2e2be841482130e8408445fd961617f2587c14f05152c3623881d895f7042c57d455d8ade15741094b0b8b4a0eba584c4b709d102e605c80b3003d2c1e06880a688df11bc1774b058a4613a2581c2c316032824275426384c613a22d3c53b0b4d2bfe24b84ea95fb0e641f04afb895e09e257cc12704f110a63008573085115a624e8a0b0bfe084a297c1110339098e2b4826282ef05dc299852e95ef11ac0eb41d583aa2bd600581e68a8314842a042f980a20c5c24280830be20be2538c17914e116ae0b983a7006616ac1704af388d600ec0ec45f3867e17ca578ca0304ba16b2577c16f127a151c00049fd80d227f2576c50d14022bb2512c083144a0002576c47f00a22b32547c3ab151d2bae06e858c95cf11fc2464ae384a6072a56fc025064624a22c4c4690b112ad623b8ab495b7151c0e54a4f808a293a1fec46307f909c6022827114f52b46022847504e6076a565c02502de16da098c10504d604c2562c3dd06620c0a560c26d03b52ad602482ee8ba3174404043d986c20f6420e45978b2e072a2fdc0470bf5293e2358a4b84d6076a501c25d140513b630184ec940711840e549cf88c60b7a4c0c343092925f6123828a8b5b16b414d45978b2e046a4bcca750a1925de03781e684d3086413481d492c7085c15b494189de24fe28b80b082ff05fc527493d8066096c0e5493b86a600ec543493980b62b3249bc0bd06e124d60a28108925711ac0ec4503806a118c494825b0b16140c0e54929874e0b8248fca750a89247655a848a8bd705e404845db88ee076a2eac3510929172610d81d88b27059c27dc23b07a213ec2c945c78206027401585c682fb018c0be80908b8f0b34568823a8b7f00ec0ea45a19492115c2f2459f80660b2c08185c11575167603280908b37019c19f80948b2f14a42a44591807a0d2c04a4585891617342aaca1b05bd147622b848c89ab16542e784cd88fe2aaa1fec03505c2072c1d18ada87f301440f98ac6871700cc2e4426f8bb6292a11dc05d158904062548a93099a16842c3408d805e0232050c42d0ab616ea046c38b0b3e167450d8a570b7d02161238274801f08bc4b9892b12e20214050859b06a625f44bd859b036e015c1828a690b2628a411d85550b1e286c166833f06a609bc007808d01e2247c28e809d005e13cc16e8101074604b2137c5eb006e16cc00b806312c6280c26a83fd07f205b40b383a3074a25d44a2813104de260226ac3890ef205b426f8974801f166c11d8555090a0cfc1a9800f09aa258c501897502da1b5a2aac30506a625f453485931452163c50d81610b0a05e44b183d107f60e942aa4585928a00cc549855589a2260228ec9450baa247a11dc34b12ed003e031800e8143166c042833f12f102162cd897b0142021428e8935127a24ec49c89cf15ce0d2449b8305082208ec0788adf123908ee2c18a4b123a08ec2e58a5705f216cc031892907aa250211dc57f047624fa28ec0850142166c28e835512e20c144bc84e10aa908ee111823a8aab25fc53485970aaa25d402b8aca8a3b0d244be4085925625c405089cf010a25ec2cd83050b0a147426ac3e90b360c144bc8a0314d2164c2d084d48a9f14cc0ce44d589aa153a28ec0630b6617ac4bc82cd14d2163c2c8851d00ae06dc48f809d019a06840af8a710202171c4a245858b3605f40c085849547114c244458580ae0fa41828979128a280c4b18a690b2609fc5604085810a25fa2bfc451094a1222042c0a10b360c144bc808512e902864b880a112550ffe02d8aca8143166c19e83ff12fa019c4bd8ae3014216cc2f5897f123e0274525802f0b0a1464058820d04710f3613783be801f003c04840a18b3605f40c0897f00ae06dc0b082cb060a25ec55180a912c62514019857f074e040c2c0858709de28a405083cc95470c144b1891f15462512571c59b066a25da1ffc3ff12fd2a8e019809d15c50ffe5758aa2879b0ffc1fd819f084e0f342b8853095d707c44ba4ae38596040c1d384ef0b020b72551c59b00ae0cd41828977154625fa56fc58314952ad62e58a7594ae29a217bc47d05ee115453a4aab88aa1232551c45503c92a7e229848c949700bc5254a8f88be0b8251bc02f05bd153e4c0854f1305033e51b80ce939f11fc24289ce951b00dc04a4a378a3a13da2cdc5f306fd12462cd8584891f0a841464433892210cc2474a0392f225f41e889628c0b11bc1b945fb877a280a2f9c067060517b623484948b7f2ad416f400f801e16fa2f5c92b01c2247a2edca1308aa122a042c1f1010a260a2eac02b0b930e9c16e45c7805613ca2e0c529001116fe0d8815e8b6f0c6454645b580be2a8a2d9c03715c516c60308ade8b5f016c54f421f81d6087a0dac1b5146d141e20f8506839706d40e542db85960b6a16ec2cb05b90b8e16582e285f30b3417c42fb859a0bea2bfc321151d150e2bf85428a7715fc29d45258afe14922b3c5c10acd15ce2e085be8a0315cc28045158ae6145227cc5b709f113f62db84fc8b2b16dc2ca45578bb6155a290c5db0a41156e2fd855a8557)) (q (ReplayFast.packedGroup 6 0x117619c8a8c87fb286c2a683fc883317cc23483cd86a2296a1b3c469066601cc177830306a3107c516432184762a5c49c41cb84c2072a136c463006a0b7c50a8a508483075c0b78a890a95088e2318aee83af118c49e41c58232044c36741a388aa0b7a0afca2309d500de01b88b682030e3c1bf4037918a068c01b810102be22cc0f588b482bf236410e8041169a0e3c529410183ce00640378b48806f137c080800f006e25dc4304037826e00da080c101056a0a3a080c00f10ce075c0808887008a2362080c00f048221b40cb8195149e05ec43988650906088c43583cd038a00d4005815f0796136408088708447065c023829f0255075e00781d7043a137c443421d809223620ebc00f10d6075c26c82b50511075e0e2800f048221b442f803308ca21c454985870bc621cc2548abf04c2225443241c5860a2d320d1c8c50482003c20c8223038a11c446c821d008a09b401081d704a6068c1a88b3710de21b442f887108aa0c8449485870bc62afc254887286a3230c0f988b4834723141118471043a075c129841904da090446c8049008a0f140108041038a003c20d828315d20f8c1a8845d034622344458883111e22245a783671551117645688a9112222ac45888af08aa2b7c1d384a91561068e02681a311e6239c43d889d11ea2d3c06f8163099e2d120d1c1a307a623dc47688a308aa2b7c1b3ca1d1575068e0ca8367037206ec3378653034615721b3c45d11460d9c440445d88ba227c450889b169e11ec080445d86ce21f443f8879169e2aa425484fe86cf05ac02680df013a167c47488eb169e2ae451c807e86a3106c1f18021166e21b442f885b10c2217443982cb15760e9c081809d00aa0f4c29386ab09dd088e465800f10ea11d41a8800b00d622141b380dd01be088c43e43678482106400788750506229c23a88f306a201cc47783d1062e2354013816b009e2ada1a8c2410832003c43a8283114e11d446a802711e605ac027841b11ee0f8c1a883670a1a01fc1828317060623ba1b3ca5708ba2cb4477435188ea03741a8888501be038c43e836711e111d60fc88b28833003c20c85b308ea22622d9c8690b6621ba20cc00f067621da120c00f05620ad420c824108e2236410e804503ae09e426b889310ef21dc437886703e221a2449c24106772bd446c424188320904007888715d2224c43485b3067621ba449c241001e10644438ae911260cec44c48938482003c20c888715d211d419dcb4d06760dfa443c8bd10ca219c0f4886888330904007841909c6221a20cc41911b20104024836e910f21d457481e7149a21d2111c199044521d644b888710dd090612083931182232c12080f5114a11c446c821d008a21d427184d7166121d60eb82530332065c51788751176230c44981fb064a22e413688c9118e12a454784ff89fe2afa452c8a511952306465800b11b22302452cb4d1149221644681f91109229e45681f9114d232e0078862912b08742514241801e218c460821d048121de43b8894918322941a68b4c917b22f40fa81ef119522f646b81eb1199229645981f91185226647281f9119911d60fd8474912f225c46f81eb11a9225e0f981f91195225647281f311ad221e43381ed10c921de0fd81ef11bd16ce0fb81fb10c911d643781f511a906360a7818c86a306640ca80da8447088c060400f845e003c45a4037856a0a2a007c00f117207a44598225116d003e15088b7044a003c0cb8195114a018c0af8283116600dc43b42258076236201bcb4d08360cfc1a983de801f089404c800f006e00e401e8a53069e0ce420d813707c210641e088bd06a22302112c00f006e22dc01e841901ee0dba007c1370832089423a88b70b62221c04b85b306de106c1a58349168e0cd41f081bf10ee003a443c067116e16c4112837e90ef22d40f688c288eb236445b4225844a03dc45b4351912611d445d422586c604dc20c841b01320244182834f06a20ce4025806100ca0f841e683c1112e225423888d903b2089443b88e9113e23bc23a88f290ef06dc23f888710ee238c47085c71131225620d8419078204dc1f08895119e234423a88d303da23ca468c8ef03da2342467c8cf03da23a244ac89f03da225246cc21d1619225e20d8419078204dc1f088dd11b6236444b847587a20e9c0b38770877b11d45604273877a09ca2cbc46104c2165a5adc46b09292d662a38a48951b03cc5464b57832e06640df8073003d29965328a5096ab07ec0b4800096a707ac040449189220b7a5a8c45103e6122a5a7c325065a239a2e0c5c102352d2615a8b4905152d3623284948b6b0c5c2da42f982d60f4417c4b47832e0664169803d003d21d60cb819910ea28bc5a34b4b88ca128a16eca1b09e6043c16e4b49837e119415a841b089e13642564b47804600a443c4b45951e2aa444e4b3185620ad457b8b31008a09e243ac027004621d20eec04503b92d0e30a83eb0c1d29ee0238a7a84e709cc0994b41872603fa1e6c1970832106c09683cd02552cf602981f516792cfe0f78b3d82ea020a59dc1c90a96144c5124b39897a09e259bcb37009200f44324b3790d600ec4674b1788462c5a59ac3cb009e058c5564b31832e06645984b3386f60dca598c1d9037a111c00f4b2f857a0b12596c07303cd09b613681d696570b5c16a83e09653) (ReplayFast.packedGroup 6 0x283c0ce4abf81ee025255dc41f077d07360e682e291e7005c4794ab98b76298e29989f9033e13ac494c0a9125113fe2978a6309fd2ac6123829d15f12aa624e8a9796020b1a4edc19506a117f658484b70bf909ee13d83250632276a547c57d05912a3614f8a3288cb07e42324653804e194a0e5c031039529ce013897a93bf07cc57642dd85960b722e3c0590b8d1d7e4ef883f07ea1d7a4efc3f707e61d824eec3dd119527464e886a507d61a8a4e9c41108120c0a4e8c3ef07e61ac2498cacf033d092608e82489233031c5394917857a13fa448c89104552456063889e919701c418140c1802a002c06046d392621b4a13dc9dd061a277a13cc919122a0c2c48b4129886213d416440d98572036413b827b038604a446540d98572036406b81bd039e22844448278926b0654456471f817e09f41b846d38e3e1b4a498c3f707e61b5217bc05305ed09261d082489247248c3b083f11089248e1fa83eb0ec509f6024827c91f7108c28581a6817702ec00f4249849224d206dc423162a069a006c00d0016036a0c4c143031123e647d88f91246037c48448f981c2038c47c491b80ce244e01d809491f724c448d80e511f524062118b15035109f615c8043008e09f2439c99310e62402488c91313a2274c0fd891092272a3448c81f112252a360f981ef13ad2a260f4897294132824164453d885e14f40d54a73857e2c5a38fc3f50e3d142628482c8836703540d94a51817a0e4451a4569857e13fa0e3c1c7040615a2496c53313f2067c27580a914a117662ec8a0a848300a412049219242240406f892c94e300ec0484a6b86fa0dec1aa400f801e08b252dc1c70fa91506063854089cf0e7c1ef425784060aaa109c9f909ce157c1558257042523f614a88870a5d147e4ba88fd033909fe47f851e827f09fc09f4a51892e08a2526c4d30959098e25b811504c5239e0ce84e90216239a51cc8f70bb22c2250ac29513ff2b3c29742a991fe27fa121c2a904862852517c24d051528962018a9094470d44097425584aa0842473c4af11cd28761f483c4942b0a240ef82308a03043408b8500940f0af416349fb940a1d024e7c46b03b512ee25d8a6a846f00ec0ed4177822205da119c237054e08ca459c14f116524f617488f09253125c1b84405829e101247fc53313f2067412f84e891fb098427448f7823206722edc0490bb513b6276819e91eb0b5c16983be91e7002c09648f1883e0dd2477c46b08ce09ea476c2e5144d23ae1cc8401083e0b941df48e982ae054400f48e5883e239a143c29f050d231648688ff03da23f2460c3a1083922b612382b6850f239414388ad05760b1c2ba85631182231451948ad850e22b213cc12104f1239e20189fa91cb0a1c40a87f7040602bc58985370ac2085442748ad915a209a460c0c3018e06c446048e3858e282427448e1883e0db246dc247161d226644c8b1289db14ec27648cf802600740964677873e12f433b48cd88120f92143c29f050d22960d7806903610a1e46688db050e1a7e123897705150a1e34f80dd0faa263445b898503de091c143890100c6233c0a188a491bf237c0fa81ef12e1237e47f81e911f905de0bb819c91bb0e1c07448db81ba08fa467c2b900c6233c04848c7835e231c0d848cf839e233a46bc4090321229615c82b7114a048c52f48d580d20292469c3a909d123460ad828a919f00e413a48cd853e0374467879b1199233e0d8824715d20a22466c2c7115722ac2bb48cb849222840d848c782822282462c1df046d230e17e835691831e3443b87c6917b105c1ba48898386222245ac5d9033d22ae4fc8533057217cc0cf84eb056622aa459c409051a2cb41f248b18572074426082768a13142407448af80c20252456c8770fcd22ae0548497140d22a6085819c914f225c0ce48a585720adc13a81cf14bd228e0e884c104f5228606c8a7285830b044f981a8913f0afc0d5489d9132067244dc0c7057e220244cc5d909d1225e50782c6912b27cc163479b85760af43cd488f93f214cc57f888e90df101c43748938a660ae4447c88f11230acc2f9488f84562236054819e9117091c2f946c985660abc13b4677849612b2339c6730cee113a362c6c50d92113a444c249003d1426284857a808301044954887941e0b22439c0e5124109f6439827c910b07441144265857209944b1487b883e21ea441c38f06e1220621281aa90ff0af40d5487d871e290a2e4c0410b9121ee172836c90f30b9c23c487794161764589487585320b22439c2b3045921c611f822890df0bf41f2408d860e023208dc03102350c86242832090db11fc5a8486b80a22cfa329c317167900b60168b3a84df0c7413742f786160bda1b3c65306cd072e23081ca90d30e845884867804628921fcc32d07f12196234898090c300b44e7424583760912103c1b9040d15660dc855886bf0b3c1af44f9859e13e2296c1650a591176033845c90bf00d44e7485d86462aa242dc033151d1aae0318a708cdf01c4562421f807e087a329c2d516ad181603983028be714cc4fc819d15f613a22e0c113033916ce302836e8b3f1084216455d82b606b22a0c1ab0a8203a2293c09d0056170227fc425027206a2267c3f10861120e06a81b088eb0524143447186e6012420f847705dd119601384570b6d046e1d482610235))) (q (q (ReplayFast.packedGroup 6 0x269a29ec3b914610ff6082817900720ff229ac7a114721ed227ac47309c913b60288ade890303c454e444b857a225c0cf42b3852a0c3a157c389147902ee15982af04e902d600980b501750fb6491884710960fb43b2444787260d72094c38902510f1e1c48430875f153c2dd438d852a0b12120c1f504810d5e299819e864b14cc446430f922e27cc597430789ea0b12171c2bf09fd0b5e15f854085ab23dc2d383ae81ff0e4407f42d3933a240c18c89a2839b286421841a791be261a079c5bb13f22c22049c29305910176240805c803b00d40e64019935626d4186890a8027007418282d50032004c16982d7060e024c4d389a9135a0c64482809501ee263a049c01d05ae0c1c1828019061e0c34184830b137a270c48683251346024c05480f3033e2acc299853b12a616ec301843109d2097c3064093803a0c3c18582d7060e0c1418489c3061a243419289a30032004c492802f06ae2acc0bf809312a6259c0b0810305c616ec218860d1472069c35b42e38bae23fc50f82e286af0074187830b05ae0c1c1c889bc85c727e42eb84e908be0b8a192c0190026291a187c01d060a0b5416b89b3060e26dc192890705aa0064009809501ee2642183c305088e125216bc01d05aa0b4c16b84dd060e269c18789aa860f0c6c18389b485af0b5416982d7134e0c444d642d7860e0c744db41a7871a134c16982d7083e0f1c1ba810b092e2b020a5c1b903760aaa048c2bf0a7900760a58091034e112c27686b71472238430685a50a6a1adc16a801d00260b4c1ab808f0c7a04b4089895e8b4b13b42258091029614d42d2894f0822233a2d2c6b70226104431e4535889613b435b8a390c1a0e4c0a544ed8296102c1c6c2d305ae289c57c838c8897069c048814b089610c421783e911c2108429a838f09d914d61f482d505ae0f7c358444b82960b4c2dd853313f2067c27580a9092e220a0d3c14b071e069a1c6c41f11e9069e04882d3135102460a58091071a069c1f484070822102c35f863d0d6e0e5c213c5c1022614d42d283ac834f02441f481a70b76101c213438d829602441c082d3071a112c55c83e907020b54216842708461004328837f01aa1aec1c4860e88971adc20f8a72871b052c04883e90702111c00e801308960b4c1d18a390bae16ec2038411084e04b4306863d01ba1704089853b0c0613ac24b89370ce612741c6803503b22512213c5df08590246213838105a60b541ab8019002618540488381088e112c362863d088e112c16984ed0d6e170429d860309d6282c24b89370ce518561c082d305aa109c1ab808f0c1a28e427686b68c1b186c1438692884f0e04169860d1572109a306c2d705aa0f7c2efc42108460e0416a865706fe035436183890c29109e1c082d305aa0d5c216842709da183435886c307ea0e242ef86368c1b0fac1f886bb0c660e242efc08f1685109e16a82d707bd052e353814b0c1a109c1c486a8884f1a9c34a82d505ae19f4217842107be1a920d3c38105a6298a0a5c6a70d2a052c35181a70bbe16ec213842f070213b2213c423090619220d3c4270b76107c494414b8d4e1a54169814b1356175c2dd81a68baf14cc4fc819d075613a2213c6a7034f10c421683810bad052e1d186a70d2a0b5416b85df07ea27440a5853f0c5a0e04213837f07c206cc0618137034e192257cc4af0216227234ac3e90d2924a616982d70a6627e40ce84e9021612bc1e3469595f62be42eb467d8b8615f433e8a410d29175e16a82d30d4e108c324837f01aa030c30686a90712175c4948b1895f72be416986a7157210b257cc6a715f2192453e869495f30e0421885bb0a660b4c4fc84eb092e067c05488f10d461704502862c82970e8c2ef83f513a216ec316842f08462cac0a5864894e70b4c593836f092e25ee05488b5916a13aa470c3a5074e2272276c2d305ae107c1df88e106de12bc24b80a909d9177e4fc853305a613a40ce84af02160ea41e286a28ba70eac171449f92f629cc501443d8b9a174c2ef849f087a12e23e8c7d102261cf257ac065155d2596027896494cb28045664a3780a6009c53249af88ae122a4b2c02702d207d4041427b8756216c12f8a1e84f309ec13c445b88b628da4aac95512ca0f4c4dc495587a20f3c4b4494b935e252c1d28954935f0ea41d389ae8bf3040c2fc4a93881e0f122c1c58310bd17b61a585ec948f061c04b445988b2286c2e6857e8bd7018c2f541a38b9a286c0d14a139526284c523408d867203dc48d405980b203840464aef80b22b22563c16d09f5292e029802502de020a2f0c58310b501160228a4a8a3303dc04c40078bba17842e28519000e02c217ac2f5010504c60228130892325e45634273809209ca040c02301ca020222cc459074a0b6a1c6c45b09220e32489c06512250bee22a830b14f1017602e83d505f525c646281f903e625c229ec389018e14f2576c2bd084628f249cc49d02bd14f6211853c8adb15dc2bd853313f215cc2b5c13509d1118e089819d14322b120e6c46303990c860f483208793018c01c83c88a8f151c501429b853615ac2b68a010b5d15b62b6856b0bbe280449c4439887212e256fc02716a50fee0b583d107f5010610d804094cf12145334939897210e449c498792ea261c0f58902958b0fac2cf4ac189d6180429c819c941f) (ReplayFast.packedGroup 6 0x11442ca85cf064e1232228c061138e11f401e899b047625a4570817d068a03b421ec9c1054a24ca1a5c1f70b41096e4e280ef1306255c03089c7007a0c5419a88c9069626940fb825b0f9e139426083cc8697019c1508096864f07b427d4315807a266c03089c7060a0c5419389b91382019c55f40ef938a266c03089c701de0c5419389b9011a2702077c9c5133603bc4dc808d066a0d2a077c99b044a272423b803d03b6094c0ec820d00c2271c228895708fa03bc4e084a508e2269404d89cb075210f45514471894a11f422884890b96280452b82a512662ba44c581f1154d0d2e4cd822508ee172423840ef80c2271c23e847713361724493803d12ae0d1407b80ef12260254499898b00c606dc2e38968868f0d8c4e4432986ca249a189c3b7156901864cd84dd00c101d6189854e80c311a4030890f06961252030c9c500c2255c012817100ea11a44c0893300ee27040718329010e16244dc4087809a01fc2868a5714d2079c4c5407592ae27140b8802500c224cc026807700ea25a4038806f1372262c18b886501c6021a03ac957138a05c4012806100ee04dc0c58077138a01b44c1821f131601d40f583330e7e219419489c0843f24cc026807700e621944dc895501c60c5c55b406d801601dc4e289330082249c06f806d07ca255436b886501f101b602088d906662194238406192ae0d1c005806100da01ac48789b91316009410f8983133624ac4e784dd138a19a418b858d0be2299a1a3c34706d313744e2434791920d1c4c184911372079c4c5804912ae0da44878025062e266c49589cf12f21636464886b04ca2692248c33306060d4455a43698b1a266a1a3c957068e2ba44c543478b2200c4051837b1381028e242899b0b1a243c0f580a306262baa10fc99b0b1a243c0f5802708d2002c034806d12d226e417c89c5068e2a9454d82ef12ae272c1d181630206165a072ca751371028e4cd80eb138e163448781eb004e028c19989b9068e271434380e512ae014446483690a1a020404189270cce087c5084369933603ac4e3858d121e028c19989b90d0e29d2072c99b01d6271c2c6890f03d627140288490814703ac4e3899b0b1a243c0f5868708d22324377866301ca249c02180a306d20bbc00f841d873a1072343c3130b230df44dc458d80c203b42c840eb93361634493804301d60dac4e484a50d66243c0308687060a0252343c061133603ac02181ed08fe115c24585cb14ea1a1c4dc46b38b1a249c1b589c9094a07b423f8051065621b453285ca8b1b1acc487832b01ca1632359c99b01da08fc4cd46ad86ee2702347ca030d17135c4e543fd890a017c1fe855115991a1e19a809486ab2714243830513621a1c4dc835501ee059c27dc22f1315059e23e81ed03e2260c4d2803b044a026c0be89c9139625a41d2823b09f6163c0b38a1b12ae116c1358927043616fa343c30506722704117898b08fe07b40f88983134a089404d89c908b2272a17dc47d05f62b542e5895714ae131411d89688cd301a403689548ccf05c40b58957002625a2326c24f0515190e1cd8a2a87630ec420e462f84be05bc39e462580762b4a2f5c2bd1551056e0ad852e8ba715d42bb89f10a66279c0b3819c895b07ec565405b80b612b22a0c0330ba5131601c85ea82f70a7c4be413182f604c2152c31115dd08de235823684870a9412142dd80660b72256c1f103c9088e0fa822288eb0e441a8837f0332065c18080b5003e0bac529444d849e12b21f0c39908020f82183c307085908a605e822881c30af42118aed058e03844fa4445854222ca0dfc1bf037a1a8c26f81a6838712d4259844482b714cc2dd862c80370fbc2cf4011889a0044343801b0a8218940ce84630a661a2c2dd86a70846056c321401b8036070c321401b857a108c2b682c68023006c00881331472131431741c3837e070c15084748c5f1504317819d142a14cc15e85bb0c9a18b40ad86ac898b28e415086670526252414981bd12ea0a4c1308a0909d11136224844d098a006c0088133037e06f434786b3096e04644ac895b0cd20a4c0f6895d09be258235bca0914151a4e15d8aa8871b06fc0de869309be2952131c38d054a098a358cacf0b811aa61c48a3e8d4f0fd421645418d4e150431746a78226044434346a5884624522c2c31d0b09150608c86248033150400c46a392e223144c481eb12fd147e29989f911fe147a0adc1bf0386056c147438d9612180c2be838c8b5b096c52481730b591a5612e88988d2726340df81bd1512261233ec06900e20dfa292c0e90a4a10ba339c2870e41040617e81008caf0af444a89148ca30e441b9464987de0e14218463d82720fc4480463781aa06b2319c52501d118b61f8859e87c30bf41f043c38a6627e447343bf878629ec1df42e193e2279a16ac53313f2067450684e8807f046416a402f805e0b82009c0a3007e004a30dc8871625038e4e0893301c6243a293c19d0a4e067a009c01313f91856009888881b3004c06c460f802623a2306c013118d177e00988a08baf004c594411f8026047a05cc0130171169e0098a5e889f004c227401f8026007a2d2c47f00a207d4566847f08ae07d4530458d93be13b2077c0ef115d0f360338335079a0c0a21cc45308722a7a2a7c0e30b1915062a08907061224122a0c323062e)) (q (ReplayFast.packedGroup 6 0x2cb44dc847d03f2009c03a8ae9126500b60188305004a0d041b28363138a249c4e48043130607e4016816100b5010e018834105ce0b94000898b00ee009402381e7008a005c0378191025900060188305004a11fc0f980010086143c286854d14ae0b940258341065e0d941b189c51372249c4e4823b039225a40988982809700c41738001004a012c02289828097270402185130b9e143c2a681f308fe00c41828077004e06d44d780eb1336083425289c906d603e411e404380a207cc018830500ee00940218983004e13b4041816100960d044e2805b82d625a402382e51489012e4e080eb01c5010e077800183e611fc0188305004a26942d2899b130606f40258043124e086c0ee89cb08a62a7c02d85cb12d2295c0098365060a01dc0718a69000226e40ba83311389012e23f8031060a009428685131402173c1ff8a9f12d2272c08282728087008c0288305010221ac4e08341138900c601280470bf6272c22980310086012c48780611306009c501854d0b9a049c23789c9076210cc53c84a50695049e0308983008600942fd89cb0062012c4878027140615342e685490bc609741d183b908720cb44e24061804a17ec0218291090e2ad41dc84e4809708bc01285fb1396010c229898b00960ee455a8983024e016c2d28969121e05e40304127804a012c1dc8ab51306262c02180310bf6272c093890f0632009c4dc8a030cde15144b48a0107fd049e4c5802500960ee455a89831336011c23789c9008600c40c1806112d20ffc2a8854d0392249c07880988097010c1488487004a17ec2724043804a269402580431305012e02589a480c3011c522404b80c2262c025890f0542138401889c502e203d6141896880c3012c4878027006200942fd89cb08a601440308161030a27141968a8b15cd0186025890f00a200c401285fb1396114c03089c5065a0792030c0610096243c46480f506320cac4dc89c107b20c0a07ac025008e0ee423789c90096232407a812706c20eea07ac90f00a211fc0138031004a17ec4e58453138203ac25280e30ba10186025890f00620094023801700c226e4038896902e203d44e24171865a05ac39f4127808e03d61dc812c80c3005c028847f004e00c401285fb1396114c18c873f00c2270407a893300d225a40b58a65138a1514571853c81eb266c07a86ef01be0ca207ac0dd01ea28dc493820f068d018623f802707f1012e018802515ea2abc0c0898b00ce26e44cd851913820c445504031804a00c44d28043130607e40f6890f15ea262a021c477008900c6012804703f607dc0f8890f1306262c3128477156a049c0ed402580c2271c4cd8025008626940b8803103f607dc0f8890f1306262c01e8a5d0c4a11dc55a81d903b608645584031806226e40b8804b12d2085c02189a500c2271c4ab825b139612b429684fb121d096e0b880311372010c4d2802500c2271c4ab8a5d076e243c55a831914962d644c14171806226e402189a5004a01844e38957060a0d2448781fb00a605c2025c04b042f009403089c708ae114c4c183131395012e01889b9008626940128061138e255c2568ad7121d00c601288c9066200c41328982806300941988043134a01844e38957006207dc025890f14ba272c4ee896902ca2bc2025c043134a01844e3804b13160ed42d2404b808626944ab816f00c2271c52485450a560094198866f0c0a25a41e5804f1559012602489c6808701844e38043009311f418a89b88087266c46480431316012c4c1804908ee09a40ec81cb842e2b62025c043131600940e5890f00c2271c0fc804a839700f41a4818715a5012e012804b09b6272a025c99b0086262c0128061138e255c0e585450a56012c12d8305063226e41418605166a25a2025c957039615342e680610a3a271a021c061138e255c0db80ef130607b41de804b121e01442288043124e11c423289ca88e3136c0124451836e03bc4c18061138e07b41de804b121e01440128451124e11c44e58473076e0bbc1a089c113be0202238c05100c2271c0f6895708cb072c2a2854b0a2602044e0837701c911460db80ef130601844e381ed077a012c487845712ae11444e585e50395114603089c703da255c018802508e60edc1778365066227044dc83f981d601d4499404b92ae00c4012899b007a0d2452e8add030e2b5c04b84810cca272c49989690096249c0e5809d0bf10ef6012899b00c2271c1da825b921e00f412d43b580c2271c1d8c31906560d2e35689b884cb2ad41da83b084b70c140c380970a32019c4e08311137103be4cd804908ee0764464826503b5009603089c712ae2714077890f065a00944dc825b134a0c541a5898300920ef459689cb1316114c0f98ac2869701844e3802513720c544e280ef121e0cb44ab845703f20d2c561898a86970094193cb2d13710c5623f8b2d1315096e03089c7138a03bc487895703f6096c2d6898284b701844e389c501de243c0fd802513720cb44cd8957165a262c23f83f90a26173c54a821d139100964ab89c501de243c03089c7065a014c01289a503f605c62788a4a804b01844e3847d12ae2714077890f02e20cb4012825b130601241de89cb08a60ea42db859303e625a44bb898a84b705c423240ef938a03bc4c1825b137201844e3847d062a115c4ab834b134a) (ReplayFast.packedGroup 6 0x5c4c58025121e00740138983133600b44ab802f030200c4557809900ce03c44dc892714d22a644304031802e262c0138983004a243c00e800113620cfc2c189b8805f00b44ab802713060074012890f002e262c00089b1134a07a401789c500620cfc4dc832107fa25a2018c017005a255c012890f07920a32017c017004a243c016895700720d4c543828c805b005c4c5802713060074012890f000226c426f89a503d2075c2818545138a295c1a9802d0085009e01389c509c600944878027138a24ec4b4802f12ae040c00089b1006600744d2816504f61a2a017c025121e009c4e2893b002e293c1464027804a243c01389b915e606f400e8017131600044d883e90096255c5278ad10062272c1e583e508be0e945338063020a13142c780b9143600ba025c4d1003a00044d8804b134a272c22f85ab07960132025c025121e009c4dc801d002e262c00089b10136012a017c02f124d0136012890f002e262c01389b9003a00044d8803112ae1344025c5e1139500c64d280171316009448780271372121457982370572007400089b115a2272c1d28ac712d21aac5728934804f11ac19f8494803b0c140138025121e00044d884dd138a0c244dc831b138211744938305169a2724107899b01ee17542cd84670072272c4a5895704c20072016c001136200d400b898b03d200944878067150a2af426b896912ae272c0b281030756165a012c031002e262c0288001136200a40f78025005a154c289859510d6020c4e2816912d22a140214025804a260c1828b5a805b005c4c581ef00a200044d88029005a16042c5851510d6020c4e2816912d22a14072402d802e262c0f78001136200a401689690b5e0b7a016c001136200b44dc802513062a144e2885d13962b441c58956805b005c4c581ef154d0096012802d0a1e010650d8040808729a44dc40418002217c4d8402d802e262c00089b1004a07bc014886b12ca27144b48a851372005c4c5891f0d1d009600089b1061a0c7c1a54017800226c400b8957045e243c012898315d224cc026802d134a09040fa8305061a0c8c24a89b9138a119c47780731396274c317402d804a260c021822f121e005c4ab8283005a138c26c89690b0e27144e581030a52046a012c99b004a08bc4878ae9008224cc06f8926804b0094021822f121e00044d8801712ae00cc5748933009a012c287851114361534514802d134a013c4c18b5b060a0d3419b89c513720e9c1fd897712d1013e0fa81d6809700044d8807f00fa0c141918b5b138a260c27181f513490096012899a808b10440c94025802e255c00089b1045e243c4e0831f008a00944d282231306010c0198ae9008224cc493804d013a01fc2878a1b05be10dc16e404595d2038a012c22f121e0a0c4b4804f000226c418f8043002e255c019807f0a1e286c42d8024808708bc487801712ae05bc0b180f51349005e00b8023845e243a00bc017138200044d8807700520c7c4bb8969009e008c4c18a4f03ce2b444d2806b139605a4071845f00fe1554287402392ee25a400b89c1004600c626f89a4804700044d8831f005201140114017802e010c1a6833700622712022c96503ea151a021c369002e0f2c302803192ee2552016c0011362138c26c89c510ba272a012c4d91395005e26f8017045e243c4d28b2d12ee26e44b48169004a07d4013cb5b1305009600089b1061a1f5c222873e802f005c193402389a2272a00bc305000226c4117890f00522694178805315d2079c4bb893312d22c840b4801701c62ada00bc34d03220f943a88739018e0e4c36b4001802e271c00085ed121d005e000890f09f600c400b85950b9e008c4c18457060a07b457340178002243c018834513820d244e28305002e26e423e802504760a944b48933098a03b44cd402380620c1400b89b908fa00044878349138a008c4b4823b0b2a173c1a289c10afe272410e899a804711dc000890f004a011c464810500c605e40ec81db04e2169c13382b6802f000448788c908320cd401889c68003232400089c7004e260c00b8969004626e403884908047009400089c7004e260c52789a5002e25a44bb898b03de2a944e28175037a0c5c01189330026249c433850d14022a9a011c027130600044e38025002e25a44bb898b090a293c4d281ef1336010443289271382008c03a4017804a00044e38aa5138a009c4c18a4f134a05d403b81370322005c4dc85b51316079c035806d1335005e0128001138e2a940138983149e01dc09b8191138a26940ba8469008e2324199849106ce17ec17780171316272c1d181ef0536094c0954027804a00044e38469008e232401389b906660112013c027004a00044e38aa5138a01dc18b802d03d607d44c589a515d20a0c499886512d2038c0b5821f010d00b60128001138e2a944e2831700a60bc4013802d12d225540b582f4805b010c4c580250002271c55289c5062e009c03b828300de26940ba802d139617ec1a18ae91266038c0434043804a00044e38469008e232402189c1068601161d982ee8087009c0128001138e2a944e282f9090a25a403a893300d2028a016c461004e194c12e81f515b50006000898b165a26e4018830500ee0094173802d1382010c4c181e7008a01ac03789a51266038c4b482a50be22d52021c0011316)))) (q (q (q (ReplayFast.packedGroup 6 0x13ac24b84e9032a110c2208005087610d421f80810c621ae42978a0b016a12e43368677000e007c06e81d110e1020603680a30af615cc07a857713f213ac24b84e9095e14cc0ce80e511ee0ea4313863f086219dc5058383003e187c040849303a221e207ac06d0182167c35780e50c69028e07a857713f214cc2ba805f00da0b4416784e9033a15c42108b2300be01b4357869b0d820ea424180a30c2503d62bb89f90a66017c0ca840f09d20674257810b078a025e174807f8c86007a02fc05f00da0b44167807f0caa108458580f480ff03d42bb805f0a6606744fc807f09d20ea4327841f078501fe02f806d012e195407a85770af614cc4fc8573033e13ac21880a9092e0e041b98a35082e01fc2048a830cb60e0c32340f580be19145208640812f01b4210809681e3067c275842f0152125c07a405f80da108c16882cf01ee10542b3805f0a7618042dd84e9026a03c434c410588d2007a07bc2cf05a201b421185670c022bfc0368423059e0b4420a853b033e02a402f85bb085e03d61c08a3481e30b3c168806d084610542be8a0681df067c05480eb89d6125c51a40e9898623aa05cc1130171039603683f500dd038e24b865080db038c30c82870d2201b4341869d057606545208a97147215dc24b86b50a66107c321819f01520dd4174801e81c7120c036c6590d3a0af4036842501c61af433a868314822a5c2bb84970a66067c0ce80a902161a0c0728373083e1ad447b81130d2218ec15186771146007a072c659059a0e441bd83770c32031c497406d8d3a0b3c16885710a62067415e806d026e17dc2ba84e9165e097c0bd8690811b107c04640e3857a2aa436340df871e21ea009c399020223b40098a428183037c1fa80c081bf18c41f886ae819f1a641fa862881830fac31a40b985960b441d640b586a21a22051c3c70b8615f404dca410d01021e1a880430332065c45d80d3010d025604a8a2a812f0b4416780a0812b0e74019408d945a0e640cc8197011a05341808afc811b00bc00882eb0781021e175801081071a0446d867a81031a84037862a80ff1874037864e80fb091c4684075848e0a74587407390f6125c4bd8a4280cf019c275406f85960b44213406d85a20b3c20a85430351019e24b887a80c7023c07c4061895e27e4274405f859e0b442ad405b87ea2c242fe8601082615cc35340598b820fd40e6405387a60f3c4b5404f8ce620d2026c96b12de0f3c4b6404b8096044408c876880971d6408988328093105c1b9402788a612e2007c00f004d010e00784748027003c0094041801e02d201dc00f0c1d00d6007860c8067003c2ef4031801e175a017c00f023d007e007844e8023007c007c00f071a0042016c38312710046330865f0576198400781bd002219741638973152e15dc10783568023003c0de82c7125a15da007c00f047e08e4330865f0576004424b8a970cc1004605e81c1037a294411682b90021003e11f81bf01e203b407b84490472003c5088221126e0f341bf400f838206f4158800e8053142413f80e8804b108c32b4023871224e2010c4291611007615c88ac802f0a1415b401582060154277400b80aa02740674001801600044d88017138e0c744e0830b06ee26e2005c017000200544d8890f0052271c0d18017000200b44d8800b1556271a00ac99b001600044d88017138e115400e89c9002a270425280230916161413785cd0b9600840198035124e286c5008957130603c410d82db03ba16fc4e584c504d60e944b489a5138a0ffc0c1859d1315008e00b89c708fe13ea00ac00b004a005c4e38001002a26c200ec225130608bc4c5801d002e271c23f8001136200d400580250046272c50989c5067a010a011c0011362002c23684a3041a09b200ac34f01ee0ce44e282fb1371002e00589c9002e271c4cd8015131607cc0f6890f044a260a00ac99b002e271c19d80148017266c01280011362005c4e384550016262c0f981ed03e2243c4c189a506aa00ec04d8187067a0d3c2d889cb1372270449984a5054a01642c789271436086c53f854104d6255a005c017138e002c00ac98303f2008a005c1e7002e271c46480150016019448781fb134a09a40e5826904162b62012c025121e00bc4648017138e266c0fd89a503e6262c0fc898303ce002c11c828104d2258a017c0011362005c4e38455005e26e40188315091900c600089b1004a243c01480170346271a017c00113620094487801705ee271a016c0170091009601284fa804f00e41e4801f020e0f8a012c017138e00044d8847f004a260c01d802703e226944cd809b044a272c4e4802d1372019c04680971382061c22c89c4805b00044d880251306005c4e38027133608944e4802d124e116c2c08a57007607c44d28ae112d211fc11d89c5153a2b7407b843c805b00944c18017138e009c0f889a5133600044d8802f090203c44dc81671389009e0128983004e2724112899a804f00944c18017138e11fc00089b108aa009c24585cd1436116c493802d137200be48d80f1133500b600089b1002e271c23f8455123a009e01289830076005c4e38001136212944cd89c1011a03dc4dc8095004e286c22d892704360302013c05f0b1e2b22012c017138e07b402085cd000213344d8401d800226c400b89c703da135200bc0011362) (ReplayFast.packedGroup 6 0x11c00b84e10cee035a034c2a30572029c0e780bf024602ec0ac4017808e01d402382b900d20e64261801680d3011c05b80318cee00c4080838f10de2a0c0348a6d036902de05b86d301b708fc4ca40d7848e22c400f40b7816e01c6201804709860e6415c80178bea141c0908a2507be01c42d380110332005c54640c1832a100c26183990bea0ecc55d40b7811a01fc02380b714821e5c3ce838900ea016439740b78aee14cc0cf80a9008e19dc11f801f02d22212046c047006319dc0d880d706f6007c0b484c1035e1c7c018406b907e23dc4144065839a23da02ec5bb0b8615f4060404b947220a2023c04700932894201808d08060e641a8841f056a0efc25d80a0808f0124204814f006500f60cb88c080670f941f1839f02d2106c0b88869060200f40538379006629b41b9403d817e00f40b883e306ea0e7c0b4403d807a011c0c5404980920bf41828001164a04bc1e5840710de139c2658115003e17bc2ca805d020206440068a6b009613d202ec95305e62532025c28302fa059c351817902321f42024c001164a04bc1e584cb0bde16540c283e909ba134c27080490322012c0c1813700ba1934145894d03460934180837d014d012e3708a390dcd01260c284e109a6137400083cb099617bc2ca8b25016e1934146828b049a05a40d1804b06fa0dec03583e714da0122025c12f014e0c04032837f047e24841b2804b129a01744a1404b84f2012a05bc4e109a613741f480010796132c2f4854d164a04dc1ee83db02ba05540de8169034605fc00880a7016e030c1bd80db06e22ad429a8a81070a0b4c4df849f121106f61278a4c8347007c0b482ed03a611e20c2c12f030a1b4c0c88950830b06141f183e502e20e7c1d0830106ee0df400f8169014e0bb41b64185964a05740aa818503460df453684e707be06d600f84170b65068e05380bf013223e20c2c37706f60614053c0a7016e00420c8c1c50daa04443864187956a11bc1164185817e139c1ef801f02d20bb445e410585fa230c082835a830724040c0c2bd057e1c0a0bcc7cb0efe02443ee416b95d205aa0bac29f00f905c620b83e282d7091c14741698942007a053c0a70021059e4e785db06b1058e319843082b308fc113414582b2029c0184033918200ca08ac493003d016e08a805a814f169c0534135873e2a0a098c14d028a0042095c4230a161a92070c55f0576080c12a8256818323fc59740a1897e007a036c497117900a604a806d01420304411812b0f860a1c41c80c705760b1c2ba857711c62a5c4f88533096e125c0d28855026e103c0cf819d0152042c20f837303160e0403b802881830284036812b01820b1c2bd85730aee14cc54b849711c612bc0cf819d0152038408587c5078e0fa41d487bd11e217d4096c2e90736007a095ca050129049e24b8b32823717fc10a40a1909601b404a80a1140a1eba00ac11b024d00160028014801700140054127800a070a08fc0050a4d046e0028500820f001427b4009800a002207bc00509dd03d6002859881e300142e240e5800a13f206cc00509e5030615e82bb0f3102d603d88dc812b02543bb884b00da0a1c41c829510460aec4ff4095816a01b406087630ef206c404a8750819f16ec2e188ff151d02560ca82bb1482238c54b88a70aee15ec24b85330ae6067c1e380a907521dc447882eb0129030605a806d0362030406780e5104a0e2402c88fd103a2024261829f01b1039605a806d0182033c15d8a41152e15dc24b8533033e02a40d888a510e208fc538837b10e5033e03680e5047a033a072c87713de2092067c1b1100a0e241bd8992818306c40ca806d109a0e2443b80590fea211420f8095017e0bac1bd836e817301cc3b540b580da02d44258777050e20e43e182bd142902d603680b90846028415e80b4817301b43d787390f32290415d857b152e15cc24b87c5078e0fd41fb87bd01be1eda05ac025055e2092050c8130122213203fc0e1089501be2918a0a80db01bc37487070e3201b437d8a410aee14cc0cf80a905762a5c24b88a70216028436b8195016a02e43878a3900fe1c8a05cc533033e02a415c82a3047e224205ac0a30e1e28e449e872281470a8c451406d8e320aec03640a180de1ba438c819503621c1c15d8a150e1e1cac5208aa911c6229c54b85770df612bc08984970a66067c39180a9083e025413e837481070aec51e406f80de108c394406f8e521c1c15f806f041a184438c88951482279c0d585770103015406480078a66001a037c6fb0e320af4036caa90e55017e2bb8a40800f00140ce819f020600ac4a04005800a02040038699148219fa003c00500da0394003805f1646020a036c05f01060204591806d0c52033c037408381460204002806d01421084357869b0c6a28e41508a410105028602f808100da0b4416780a1140a0302051c08100da0b44166816101ea03042dc85bb0b5214cc2d1852f01721a24357842107ae026e14f813712f9020604089db00bd0206002806d0102108404d869a810301b416882cf0ae214c42dc85f701e1001e5208620800b017c0ca806d05a20b3c2ba80a3000a001c2b8842106a218d2003c43b088201b42bd85730c5a10d400283a30aee14cc29789f909d212e42ee85e7098e0002002c0a300be15ec2b980f50aee14cc0cf80a913f2)) (q (ReplayFast.packedGroup 6 0x205c3818389018a10aa013c01700660074261823d133222dc013899507e20d440144027874613744cb800108f612a401384c90bb900ce3c980590f2e107c019877d10ea15dc2bd83c30ae61e6406a859e806700cc03e82b9001a133c062c1150b7501663ce83f508c601643cc838100fa0e0c33b8795080e040408280ed132902ae074880e803b02ec00e407d8dbe0e243ce4075902e282c3f040338dbe1e742538780803b1e4c3a68811003a108c03a401d818a1d3200bc017012a005c055801d100e0a8c3818033001a108403e881680671c0c3f08877102d005e00e80ab002e201c40b80f50fc200cc0a0881080671d342318033102503d63a68a0b0c0214e40a080c58b822042055c48302f20074385817502f20074006883108420e2421785bb13f214cc2dc85630d0a057c0ce819f09d2126424b849b005602a4055815110560e5c2ad810f096213e41af80f5020e0314073c1e30465005e0bc817501ce1b3c00684210c5a005c2dd870d0a6605fe4fc819f02fe13aa073c179003a1d5c0ba8179003a003431685bd0a4206c4061842110620e2407380b5015220a443e8183802e20aa0bac179003a1c2c0bc801d02e905fe054849702a105d63f488771061011e1c489ea806719dc023803282df0e240af842f092e16ec19288bc82a3025c478406d833e13ac054806c80270e3c00983e0803b120c00e40d581aa0e540b781510ea105be1f883f71031035606a875100e605461f7874e81ab0fc41fb8073103100ce0b4803280af02b402b4033817a03541c8871f0065051e1ca80728283107c0a8409581aa06cc31b8141028e0e441bf804100c60c0a02bc231046a06dc02b401d940a007203ec38902be10bc24b85bb047e224a033cb2300c31084014401d80ce007403086cd0d9e0aec554803b0d950186033801d00c21d2c03e803b0e8501f601186b708420a4403e802880c30aec1c48061147e0032030c2bb0712018451f80948253025c50e4061857606543498a4111c60d442bd87470ae60f1c1d488a6803b019c094816f0e0205d4378800d0c5a16ec030801c82eb282c30081750ae618b404a416f85762904554857b0ae618b4014800d02ea1bca094c067071205fc006842107e2133c09485bb0a6606c40ce80c302de14920bfc17f00ce0e24253823d032a06c402c80c30fca0d4404a842107e214944ca807b08161f8a0bfc0670712129c0ca82bb148228fc2bd8029001a15cc1e383f502fe0d443f5417f82ea00a20b6c4c311c9019e0b6875d0db61d540ba8a410576025451f85770af60e041c289f90ae61dbc56280670ee905b60b6880d02f30a7c0a9416d857629042ba857b0ac615cc3168095001a05d42ae87ef018629da037c179139a121c2df81d5122100de0378239105e00dc24b8a511472211a01bc06f04721f5401b84eb0c0214e40bf816594a2190c0b44143857e080c24e82130aca29da071c41f146a0366537836e819b0a840a18a2e80df120c06c868d01ba1e9c03780e3041a202c066875b088a20e40a5c42501030af452085750aee27c40d580810351038e06c87a7107a17ac3f6406f81b21e9c41e82bd058601bc3f6857713f214cc27484eb033a125c1c88a51106e060c1d4875b054226844cf84dd094a268a037c0d90f4e0af4037883c81b303640718293052a27ea071c2c90aee14cc29780d904720b242bb89f9017a28145848773083e05b206cc79b04720b1c2bb89f9161214cc2ba8563017a083406e814b01c613ac274819f033a126424d84b30056043412c856f013e02c428b80f701e215640f1823301960362071c85715fe294206cc7bf083e038c27540cd819a05943ea40cd852e0a64417405780ae03640664183906e202c15d86b082ff211c47b882e82fb023c5a04005800a24fa0b2c2950fa5055e150816481fb08e407e415181aa06b40b6815702a201020bcc9d715ee27320b9c2eb06dd05b61c8809706dd038629980e1033505ae12c825682cf034c0084165829e235a0b1c56302b3090c2b74155811200420a9c69f146501160478044829b0474091801080c70e4c031414584122c1a09ac1b9037615ba01fc4b7007d047e081811e80770a7c123801d116212f400f401d832a007414f86c9057224d410481cf007605ac0d641218572045614f888a81b3036428d40db857e18f205fc383086102ee21182bd017e10b418380bb1201035e21180228183285c50540bf817e174c597853102da0b8205fc19d0ba605cc59740bb82ca0eba009c401002502de14a8262812f065404b400d801a00a2053c2bd0581029615e8900811b0aec15e879c80eb2864353407185fa0e4c1bf40698572223a023c4c1003d00ce0d68153028900c609a801e803314fc4f8853313f216e42b540178d4e28642e0400d802e011c0068019006201d43684031802e011c02c87170182289407486e3026e1c541fb81828033005c38e8047070602dc38a400d808e005c038808d0032029c0064019881200c2006c04700e202342048b230492005c15c8033026e05340348a6d014a030c006818711f61eac3d683f31376058c1bc807700310236023808d016f101c018408d802e0234053c389070a210a046c047011a005c3af80db09ba134c05b817b06f619dc0d180a6816f22fc0bd82b907ba0dfc46a88ac814f05740aa80a6802f) (ReplayFast.packedGroup 6 0x15ec2b98577114e042c0578015152e238c24b84af01660e0c04680110722015c562859f0f461ed41f482b905461c7c047818f006617ca059c7c5158a1f0200ac0ab05760b1c2bc85570aee229c08c87c10c961dfc54b88e3094a126400a40af858e15ec2b98577147a10c421080d50f7901460568010802b23fc12c8261055607f40ff820500a2078400a40ad817a0e4420f85b3003e059415a84ba815702ac00e40a5857610bc049c5bb0552170a046c1790f49020e02b8166808b0114069814c80cf00744054059841a004202bc0b30289003e55e800e808f0e2458d404388460ebc216402f8842108c3d7402d81e62122011c40905fa139c02c40198f8203cc3d4401180ae008c033817900321fe43d98831084628e442480110e3a2c741c0838500c1006602b80230186019c00c802f0846020c01680a50de900b60238939005a0e04021408380ce008c02b80190023107c0748010805f019c01180570032030c3c2804714161b8c300802f011a15cc05f87aa803305e408280190fd228e43f940198186006451c814310210066211882b003a006444f401187220042035c01d11ee2042030c073108500be1c880d101a6004401782e5081a0e74513405780ae108c056802280af01ac033817900ae1e0c36e87810576229c08c878901061014030405780d6019c049805680d7008c0358423015b030c4fb40ab94721e5a035c02300ce05e403587830f020aec453811907221e2420f80e9002101ae035839100ce02ac2bb853313f2067c47b80a9141603ac3e040ab872229040668a3900221e5a035c0670229010e0398714804701ac033804300461e1437a87f9014b02443f0402380d6010c052842301562c7c0118b1d07020e14421810100520fac03988488157108c0bc871d0e1624e41c083830e2a28e40398716814b01ac03380430f6621dc371406b80d6010c03f806702f2024c3c787830712020c2108029080a04043c480ab00c9020e03f878f0712020c3c04093815e2c4c4f6861b13de14dc153856104221a5400e406b8086024c37f81790de601ac15e8aed114e0e041c181190dee01cc37c409382c2010c0358093057a108c53e88a7058e045c08685750aee27c429989e70356067c02a80ad026a000400483d3027d024e0bc85eb0e2501ae02180670dba015e3768aa905761b7a021c04300ae01ac0528093018300f442640a580d6010c02b80c1007a1fd41f780a50fe1030602b839101e90016064800480d701ac211842d0b7614cc02b841f033e02a41c880d90ca1029604782e5081a037c5a5844681270fbc0a3884280d7010c02b806700d6023601e87af07de051c3d5406b80ce010c3d9878500ae00f43d780c10b3d010e02b806b011a010c049803d1009024e1f781470ffd010e02b806b011a05e404983910086209441d8a410aee038405480e281270fa41c8837f01260f2c4658605091d0236046806b00ae03f408780a5028e00f43fd410f88460fa406e83ef0722043c049c08f05ca024a087c7e30cd6020207ec5eb011b01ac02b806702f203f43d4878f011a1e7416388a70aee05ac47140fd80ce107c1c880f50f0229040a385770f0e0f0c1f7878a81eb038c05485d9033d01ae53e806a8127037c5a5835c80d7015c033806b011a28ec21084050f8901ae02b806700d6170c060857d14821e02035c0670b3e10c41c18043028e1eda02bc05700ce03f403588490fe617643f980670f5a108c07a8845033e02a404940f590920404016883e81270e441f78093107d01ae07e83f307d601ac4268101108501ae0bc806b0a76180c07a810114161fc207ac0f50fe901ae03588f7020220b207ec0dd02f2041407e8697109201f440840fd884610b42dd89f90a6605e447b810e80af015c503857715da14cc1c0819f015203f2049c08f047203ea02bc0dd00ce024c08d8a390f121e5c5208203057615d42bb88a70ac6038408b810d00ad046e0bc87a307d60fcc3d281010f41024e03381150126167c2188a390f821ef41c181010f6904560bc87a90f061a4c00e410f9062282c3f441058f3e28e43d640938b76170c299857d11ee024c3bf40a18266065c1dd406780ce00d60ca8643014200d409282eb1525019e04a8067020a043c3f98095020a043c38b80231091043e5918105012a00a4210810f0df21f9415d82af1001043e210810f004627bc410410f8e0a0aec5548726820b2c8c00b8095005203ce0798ac481eb282c42640e9832e107206ac53313f2234c0ce40418e720fbc39a4011883e034c068804102e60042043c08b02a900f61c8841f010e010c1a8803d05b2034c0208a52818b080c08d8a0a81571e241f98786814b0e0c576405988120e4c02c407d857e108c4808b17085a015406485bb13f201f204dc5eb010101f65058006803b01f400e8806804f02f40be401d80fa005c3c882bd084619e400e8161112a279c0d5809b0aee15b42998026813701f400b8a070f2101f600e80758546054a02cc08f020900ce33e8614804f015408f819c803b0074403801d0e96005c05d8790803b007400b872f0e9a0af444a809b13cd007600b8033004e007415c805907e20fdc1fa80bb1026203c074881080b3108c08a8a58803b108c00e80bb00b20fdc05580d480b3141403a4027802e00cc01382b9001a0fc409c80a50846))) (q (q (ReplayFast.packedGroup 6 0x23c013401f817a023c1c8801f00ae048c08e8087010603ea047c0bd0722015c01b808f02460474043808301f1023e01b808f05720e44123829d04ea073c1bf80ed0312020a047c037017a0e4402b837d01f2023c044808704920c0a051cab50451007e15c80a3003e092c1518b38800300043cd4037800200da027c001009d0386000873a81bf00043a440db8002185a06cc0010e11035e000875281ab000439640d380021c6a068c00110a1033e0008724819b00043df40cb80021dca064c001108d0316000881e8183000440140bf8002214a05dc001109502e60008858816700043dc40b180021e9a057c0010f6102b600087c68157000437540a980021d92053c00110810296000884e813f00043f6409580021c42049c0010eb502460008836811b000441c4081800220ba03fc001107901f6000863880e700043bb407180021dea035c0010ed9019600086fc80c700043c6406180021fda02fc0010e81017600087d280b700043e6405980021f2202ac0010fa9014600087da809700043ec404780021b62022c001104d010e00088148083000442b403f80021c82019c001106900c6000881a805b00043fe402585322cba011c0010032120c3d8882f102a008c00087f704060afc150884f093a282c10985f70aca0562011c001006e015c0668087004302f407f401d91fe017a00dcb2f12622c1458185750aee12cc25a84990ac604d4299819d021a045c12c856f013e02c428b80f70ab203c406580e68033000400c848301ba006c34688390f4e10942f5808100cd006e0008483003200dc06e801b00021e6c15080dd003a008414988ff0aee29043e64021841a2cbc4988b05160615d42bb80a9092e12642b181350a660674086811704b215bc100809f045602c41568517051203dc2ac81df019608ca00ec001147202b43df401b80021e6c554878d10061f9c338814a8033000401b848310b220f43e384250542006420787df052627544ec83d3014d0066000883d1472215a00bc0011472214200ac23709c9004600087f714b620ba006c001050d002e2128656800b227425783be8007052424740018002005c00e8005001a000c0bc8011001629042bb857b0a6615cc31687a5007a17043d14011801a05e4000801d000a02ec211800301ba0aec311875d15520202006c0050002005c0bc80150dc21ea4008800d094e1e0a00ac00102f2007400282bb0846005432b871315521bca00ac00500020074012820d084618240404011803a0aec00b86e10d521ea2002c001003a005c002800302f21e7c3ab842301b620b401e8182800b000400e801702f220c43cf80910e15000600288fd0001001600884830002056c008800501820004297853b0c06056c0088a0b015a00f43fa4005800214bc29d860309d6125c02d811102b600440b08253000a04144228a0b00861fcc1f4875f072224dc1738030802300040b0825302b60444014800d047a22dc51189468003000424180150022000400c80cf00362c94014401b94721084324842f007e1dbc1c080730ee9006651c80150022000436680330daa0aec00680cf114e238c210842d021612bc094401580221d9c00a80110059005600887670002068436881b10712030c4f589e90e8a02a400684210042057c20f812680232814000c0110006008c00080150e7228e401e8736802b000c2118a3900ba10bc00a8775007a1de200ac2bd08460e440018895070621fc0618015007a02e200ac77100e21da2000c0110046000400a401180460064014800d002208f445b8351003628e439b401b8846006a01fc389019e10ba00cc0190045006e03f86db0c0e026c36640198842094c000803f019e006c21783810712006403987ba807f03cc21086ed0dce1b7c0528381070601cc372400180ba167c15e889513ce0f4c0004023804600fc0018767005b28e4016403f801a00443a286d10e66035c3b3402381e6008c0018767005b1d84001802f015a1d3405480c50e89008e07984210046107c01687330dc61ecc2078389085e16ec16a812d02dd00b601686d10ece02443a6402d805a1c7440b891902560fbc1c08060805b103c01680a910fa00fc407801b07de16ec47f82a1134100fe048860b00fa0fbc38a402d884200b43818047033d00b6048860b00fa22d41f7849701be1c52011c811005a008c04887ac80671b2c36d8aa905761b32017c391015a038a011c0f30e2d00861e583ed0ec2002c1cb803e802b000c39782bb01e610841e580030e6e024c21681470081002e0bc80170e6100164248a391061000e001801508460044028800500460afc1c880bd001614fc4fc84e909d612bc24b8651126e105c1738020801706a40d581370186002a011c01d14722042005c37f05420a3417f81e6800b014400180150846016406e8005085e10b400581790706012c41f4005884616e42dd89f10a6601ac0ce819f057e00ac09a81a9000a06aa005c84907e6210a001c015057a108c02c80dd112a279c0d58055114e0b1c08185750aee04d42998081000e067c001800a8043113400f4015812a00543d980510f5a008401181790f561e7c1c183f300c9008600a809500a21eb400887b300ae00bc3d783eb017a00841c187ab01e61e7c151804500c500863d6802102f21e7a00ac09500a2111405582bb058e) (ReplayFast.packedGroup 5 0x5e4000803b007a02c404f8093004a080c0b18574807b05e401b8293131900ee01d8066804f08e4013823e807304bc0048946802700340408033001a02040b080dd058e15d42bb89f10a66170404880390162245c046801306a2005c03d809910c500e60068081058e15dc29985c102fe0242019c2bb00cd00c60058053015100b601c8062805714cc4fc80ee802f029c00b82bb0061005e015804f007e003450a8017058e01ac207841f008d00ae24180b3057a0064015800f155200b2015c06b090602cc01980bf00560c3a019c033007a0342019c06b016e00cc0bd8a8d02ba079a015c2990095002e0058299052e0202005c055052a0172004c0090126046406540098222028a003c425057a020c16388a7152e238c2ba8577093227c409a85330352067c09e813b013a00ac004800701ca041c005820706be0aac2ad84ab04b2091201dc00104a600ec0628b090c0615f4020403b8076035c129840f083e0114023c5770a6627e416a812d00d90116000804181920b1201dc001142900e6007801d801a006e00d8a0501a6007400d80470076025407480d8803b019406c80190d26034a00dc0390156036400d82a301b2006406985eb148222ac032401b8156025415f801901a617ac00e801a807300e402380ab01a6006406c8a15012a036c04d8425114e00a4085808a8073060405540198032035405280eb015a00e405c800b008900e60bc804101ce053c204840502ae05c40c68039014101060bc807f014a03ac05682bd00e20064159802901ce0a5445c8295011d006607580ad014a0af40bc807f142a28e400c8071080a0102075c0a5008a05e403f8a0500e203a615d8a148033029415e80b900fe006427f807081cf029407380ad057a0a84038829f142a01fa073c1af140a01c41418a8d11fa01fa071c00d0041033e069800d083e0082064c05b00ce0a4c02140a382260242047c3510d620102045c11302da033a042c06711ee0312010c0210101017e5078a4080a7024c149805e80a3014c4f14027806e01440138a8c80a3120c0284027810a00dc15c800f0116086c013408b810a0e4457480f880a3003c028805e810b00dc1178a8c80a301540428001152e044c24b8a5100a1022615e88a6810b015400088a6804f091c14f808504ee009c26188f2810f229c0544083857a22544404077884a226c16b853f00ee14cc454819280af282c03f402783ce069a010ca390191007e055800d147202c200bc0170065003e02b80270042022404580870106094400f8131001e042200fc01f0045020e013808f010500860478020810722dc1c8816502d202f40518370804f)) (q (ReplayFast.packedGroup 4 0x15dc0038069018100360bc80310022003c241801b035e04dc00680a9010205dc03c8054801b120c00d82c90aee14cc0ce800d0222004a007c0190022001400b80af0002003a00bc0170d6e001c04480730222023200bc0a90086020417180ba802300740028483003200440548043017602bc2b4853f13f2282c09080608023006400086b7058a15dc090806301be0c3c060400d801a004400c80dd01ae03840028073084a01f404d80a88023035c070801b000a01cc2128657015100360ca848301ae006c0548a41001a15dc049853313f22c24065809700da28aa005c04d001627841ea89e480170f44028400582f2012459280048013007c0664005800a002c00d817900020b1c2bb853313f202140048011018e02c458480cc802300640a788cd10de0bc400b8387004e2882004c2c70af214842ba89f100320024043800f018e069405a813710de005a007c00f01610016005801b000a1014071400582f200840bc808101520444005840315220e640678004801f2854070400b8016003c0058179006e02f40178038801711140bc80190022002c1488025008601840e38080804b006424181790076009434980de804b120c00082c30aee27e40bc8a1500ae027a008c05500b61a4c02c400b82f200dc01280a90022002c03740258906) (q (ReplayFast.packedGroup 2 0xa400e800d054221dc00380010362052400180c306fa077c00482bb006628e401a80c480130b1c47185750aee158c2998233010a0674033840f04be002a000c2a1000200ec0588009058e238c02f840f0aee12bc0858193002a147a007c00d000a0a8400c84830002008c013800f155200b2007ca070bd6) (ReplayFast.packedGroup 1 0xd00ea00340008005004500060068a0500020074006801b000a02ec15080af0042103c021889b00ee14fc1c0802a80030064007801b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17496 : (runProg 6 (evenMask 217) (s17496,get4 s17496 0) p17496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  intro h14 h16 h24 h62 h63 h64 h80 h84 h91 h102 h103 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u95 := (R u127 (R u93 (R u91 Z1592 91) 93) 127)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u91 Z3032 91) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u127 (R (R (R (R Z3260 u95 95) u111 111) u123 123) u125 125) 127)
  have u119 := (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u55 := (R u119 Z2787 119)
  have u117 := (R u127 (R u119 (R u103 Z2827 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2830 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2833 103) 119) 127)
  have good : Claims4 f s17496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5490 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1042,Z2270,Z3878⟩,⟨⟨Z164,(R Z6094 u123 123),Z164,Z164⟩,(R u91 Z1388 91),(R u49 Z2589 49),(R Z4399 u87 87)⟩,⟨⟨Z406,(R (R (R Z6781 u16 16) u24 24) u80 80),Z406,Z406⟩,(R u103 Z1809 103),Z3327,(R Z4813 u87 87)⟩,⟨⟨Z605,(R (R Z7408 u16 16) u80 80),Z605,Z605⟩,Z2030,Z3632,(R Z5208 u87 87)⟩⟩,⟨⟨⟨Z35,(R (R Z5568 u87 87) u120 120),Z35,Z35⟩,Z1136,(R u45 Z2383 45),(R Z4067 u87 87)⟩,⟨⟨(R u1 Z207 1),Z6222,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u124 (R u91 Z1449 91) 124),(R u102 Z2779 102),Z4563⟩,⟨⟨Z495,(R (R (R Z6934 u16 16) u24 24) u80 80),Z495,Z495⟩,Z1832,Z3395,(R Z4863 u112 112)⟩,⟨⟨Z724,(R (R Z7437 u16 16) u80 80),Z724,Z724⟩,(R u109 Z2122 109),Z3691,Z5237⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5712 u96 96) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1253 u84 84) u96 96) u120 120),(R u49 Z2502 49),(R Z4199 u87 87)⟩,⟨⟨(R Z294 u78 78),(R (R Z6322 u16 16) u80 80),(R Z294 u78 78),(R Z294 u78 78)⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),(R u124 Z2987 124),(R Z4679 u120 120)⟩,⟨⟨Z539,(R Z7093 u123 123),Z539,Z539⟩,Z1855,Z3464,(R (R Z4947 u84 84) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7466 u16 16) u80 80) u123 123),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2184,Z3763,(R Z5294 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5966,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1327,(R u49 Z2531 49),(R (R Z4270 u84 84) u96 96)⟩,⟨⟨Z357,(R Z6458 u24 24),Z357,Z357⟩,Z1736,(R u128 (R u124 Z3097 124) 128),Z4771⟩,⟨⟨Z565,Z7280,Z565,Z565⟩,(R u102 Z1961 102),Z3531,(R Z5005 u96 96)⟩,⟨⟨Z943,Z7698,Z943,Z943⟩,(R Z2237 u111 111),Z3845,(R (R Z5420 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5515 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1076 93),(R u124 Z2278 124),Z3997⟩,⟨⟨Z172,Z6130,Z172,Z172⟩,(R (R (R u91 Z1408 91) u95 95) u123 123),(R Z2649 u60 60),Z4443⟩,⟨⟨Z455,(R (R Z6785 u16 16) u80 80),Z455,Z455⟩,Z1820,Z3337,(R (R Z4821 u87 87) u112 112)⟩,⟨⟨(R Z612 u80 80),(R (R Z7417 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,Z2050,Z3639,Z5215⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5598 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1144,(R (R Z2456 u46 46) u64 64),(R Z4079 u96 96)⟩,⟨⟨Z247,Z6254,Z247,Z247⟩,(R u29 Z1477 29),(R u49 Z2895 49),(R Z4576 u120 120)⟩,⟨⟨Z505,Z7054,Z505,Z505⟩,Z1836,Z3417,(R Z4889 u112 112)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z7445 u16 16) u80 80),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z2152,Z3716,(R Z5243 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5734 u96 96) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1286 93),(R u113 Z2510 113),Z4216⟩,⟨⟨Z314,(R (R (R Z6342 u16 16) u80 80) u123 123),Z314,Z314⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R Z4696 u112 112) u120 120)⟩,⟨⟨(R u91 Z544 91),(R (R Z7191 u16 16) u80 80),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1859,Z3493,(R Z4961 u112 112)⟩,⟨⟨Z906,(R (R (R Z7481 u16 16) u80 80) u123 123),Z906,Z906⟩,Z2188,Z3774,(R (R Z5322 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5986,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1344,(R u113 Z2551 113),(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6546,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u102 Z1755 102),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z4778⟩,⟨⟨Z573,(R (R (R Z7305 u16 16) u80 80) u123 123),Z573,Z573⟩,(R u102 Z1968 102),Z3566,Z5014⟩,⟨Z991,Z2242,Z3852,(R Z5432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5535 u87 87) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1116 u24 24) u30 30),(R u124 Z2288 124),Z4025⟩,⟨⟨(R Z188 u84 84),Z6170,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1413,(R Z2654 u60 60),(R Z4451 u112 112)⟩,⟨⟨(R u14 Z471 14),(R Z6806 u24 24),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1824,Z3355,(R Z4833 u112 112)⟩,⟨⟨(R Z616 u80 80),(R (R (R Z7425 u16 16) u24 24) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u103 (R u102 Z2060 102) 103),Z3645,(R Z5222 u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5604 u96 96) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1170 u24 24) u55 55),(R (R (R Z2461 u16 16) u46 46) u64 64),Z4095⟩,⟨⟨(R Z270 u38 38),(R Z6286 u123 123),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u93 Z1487 93),(R u62 Z2952 62),Z4652⟩,⟨⟨Z509,(R (R Z7074 u16 16) u80 80),Z509,Z509⟩,Z1846,Z3451,Z4924⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z7451 u16 16) u80 80) u123 123),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,Z2164,Z3735,(R (R Z5263 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5769 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1299 93),(R u49 Z2523 49),Z4228⟩,⟨⟨(R u103 Z330 103),Z6366,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u49 (R u1 Z1679 1) 49),(R u128 (R u124 Z3089 124) 128),(R Z4740 u96 96)⟩,⟨⟨(R u91 Z550 91),(R (R Z7195 u16 16) u80 80),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1863,Z3500,(R Z4973 u87 87)⟩,⟨⟨Z927,(R Z7567 u24 24),Z927,Z927⟩,Z2198,Z3800,(R Z5345 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6018,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1350,(R u113 Z2555 113),(R Z4349 u112 112)⟩,⟨⟨Z391,Z6606,Z391,Z391⟩,Z1765,Z3318,(R Z4799 u87 87)⟩,⟨⟨Z580,(R (R Z7398 u16 16) u80 80),Z580,Z580⟩,(R u102 (R Z1973 u101 101) 102),Z3591,Z5036⟩,⟨Z998,Z2249,Z3861,(R Z5454 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5545 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1132,(R u109 Z2317 109),(R Z4031 u112 112)⟩,⟨⟨(R Z192 u84 84),(R Z6186 u24 24),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1430,(R u62 Z2736 62),(R Z4527 u96 96)⟩,⟨⟨(R u14 Z478 14),(R Z6823 u24 24),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1828,Z3375,(R Z4853 u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u109 Z2110 109),Z3665,(R Z5229 u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5638 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R u49 Z2496 49),(R Z4101 u112 112)⟩,⟨⟨Z285,(R (R Z6306 u16 16) u80 80),Z285,Z285⟩,(R u93 Z1531 93),(R Z2970 u60 60),(R Z4659 u120 120)⟩,⟨⟨Z519,Z7086,Z519,Z519⟩,Z1851,Z3456,Z4931⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z7459 u16 16) u80 80) u123 123),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2177,Z3758,(R Z5272 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5853 u112 112) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1317,(R u49 Z2527 49),(R Z4235 u112 112)⟩,⟨⟨(R u103 Z344 103),Z6410,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1712,(R u124 Z3093 124),(R Z4746 u112 112)⟩,⟨⟨Z556,Z7212,Z556,Z556⟩,Z1868,Z3517,Z4981⟩,⟨⟨(R Z932 u84 84),(R (R Z7641 u24 24) u123 123),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2217,Z3829,(R (R Z5377 u84 84) u112 112)⟩⟩,⟨⟨⟨Z158,Z6062,Z158,Z158⟩,Z1356,Z2574,(R Z4369 u87 87)⟩,⟨⟨(R Z401 u80 80),(R (R Z6716 u16 16) u80 80),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1789,Z3323,Z4806⟩,⟨⟨Z593,(R (R Z7402 u16 16) u80 80),Z593,Z593⟩,(R u103 Z2010 103),Z3617,(R Z5043 u120 120)⟩,⟨Z1005,(R Z2263 u60 60),Z3874,(R (R Z5460 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5494 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u29 Z1044 29),(R u124 Z2271 124),Z3879⟩,⟨⟨Z165,Z6102,Z165,Z165⟩,(R u91 Z1394 91),(R u49 Z2590 49),(R (R Z4403 u87 87) u112 112)⟩,⟨⟨(R u1 Z408 1),(R (R Z6782 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1815 u115 115),Z3328,(R (R Z4815 u87 87) u96 96)⟩,⟨⟨Z606,(R (R (R Z7409 u16 16) u80 80) u123 123),Z606,Z606⟩,Z2047,Z3633,Z5209⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5572 u87 87) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1137,(R u45 Z2386 45),Z4069⟩,⟨⟨(R u65 Z221 65),(R Z6226 u123 123),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u124 Z1455 124),(R (R (R Z2782 u117 117) u120 120) u126 126),Z4564⟩,⟨⟨Z499,(R (R Z6938 u16 16) u80 80),Z499,Z499⟩,Z1833,Z3397,Z4883⟩,⟨⟨Z741,(R (R Z7438 u16 16) u80 80),Z741,Z741⟩,Z2136,Z3708,Z5240⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5713 u96 96) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1254,(R u49 Z2504 49),Z4202⟩,⟨⟨Z300,(R (R Z6326 u16 16) u80 80),Z300,Z300⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),(R u124 Z2988 124),(R Z4680 u120 120)⟩,⟨⟨(R u91 Z541 91),(R (R Z7173 u16 16) u80 80),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1856,Z3467,(R Z4952 u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7468 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2185,Z3764,(R Z5298 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5970 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1330 u30 30),(R u49 Z2532 49),(R Z4274 u84 84)⟩,⟨⟨Z360,(R Z6466 u24 24),Z360,Z360⟩,(R Z1737 u38 38),(R u124 Z3098 124),(R Z4773 u96 96)⟩,⟨⟨Z567,(R (R Z7293 u16 16) u80 80),Z567,Z567⟩,(R u102 Z1962 102),Z3536,(R Z5006 u96 96)⟩,⟨⟨Z955,(R Z7703 u123 123),Z955,Z955⟩,(R (R Z2238 u111 111) u123 123),Z3847,(R Z5421 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5516 u87 87) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1091 u87 87) u117 117),(R u124 Z2282 124),(R Z4005 u96 96)⟩,⟨⟨Z178,Z6142,Z178,Z178⟩,(R (R (R u91 Z1409 91) u95 95) u123 123),Z2651,Z4446⟩,⟨⟨Z459,(R (R Z6786 u16 16) u80 80),Z459,Z459⟩,Z1821,Z3339,(R Z4827 u96 96)⟩,⟨⟨(R Z613 u80 80),(R (R (R Z7421 u16 16) u80 80) u123 123),(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R Z2053 u38 38) u39 39),Z3641,Z5216⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5601 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1145,(R (R Z2457 u16 16) u46 46),Z4083⟩,⟨⟨(R u14 Z249 14),Z6266,(R u14 Z249 14),(R u14 Z249 14)⟩,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R u49 Z2913 49),Z4649⟩,⟨⟨(R Z506 u78 78),(R (R Z7068 u16 16) u80 80),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1837,Z3422,(R Z4890 u120 120)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z7446 u16 16) u80 80),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z2156,Z3726,(R Z5258 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5738 u96 96) u112 112),Z88,Z88⟩,(R u93 Z1287 93),(R u113 Z2518 113),Z4225⟩,⟨⟨Z317,Z6350,Z317,Z317⟩,(R u49 (R u1 Z1669 1) 49),(R (R (R Z3022 u27 27) u60 60) u63 63),Z4736⟩,⟨⟨Z545,(R (R Z7192 u16 16) u80 80),Z545,Z545⟩,Z1860,Z3495,(R Z4966 u87 87)⟩,⟨⟨Z907,(R (R (R Z7486 u16 16) u80 80) u123 123),Z907,Z907⟩,Z2189,Z3793,(R (R Z5333 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5990,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1347,(R u113 Z2552 113),Z4329⟩,⟨⟨Z382,Z6558,Z382,Z382⟩,(R u102 Z1756 102),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z4779 u112 112)⟩,⟨⟨Z574,Z7344,Z574,Z574⟩,(R u102 Z1969 102),Z3581,Z5015⟩,⟨Z992,Z2243,Z3854,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5536 u87 87) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1117 u24 24) u30 30),(R u45 Z2302 45),Z4027⟩,⟨⟨Z189,(R (R Z6174 u16 16) u80 80),Z189,Z189⟩,Z1424,(R u124 Z2668 124),(R Z4452 u112 112)⟩,⟨⟨(R u14 Z472 14),(R Z6818 u24 24),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1825,Z3357,(R Z4834 u120 120)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u103 Z2063 103),Z3647,(R (R Z5224 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5610,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1171 u24 24) u55 55),(R u49 Z2490 49),Z4096⟩,⟨⟨Z276,(R (R Z6294 u16 16) u80 80),Z276,Z276⟩,(R u93 Z1493 93),(R u62 Z2953 62),(R Z4654 u112 112)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z7080 u16 16) u80 80) u123 123),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1847,Z3452,(R Z4926 u96 96)⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R (R Z7453 u16 16) u80 80),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z2171,Z3739,(R (R Z5264 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5774 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1307,(R u49 Z2524 49),Z4229⟩,⟨⟨(R u103 Z333 103),Z6374,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u113 (R u65 Z1695 65) 113),(R u128 (R u124 Z3090 124) 128),Z4741⟩,⟨⟨Z551,(R (R Z7196 u16 16) u80 80),Z551,Z551⟩,Z1864,Z3505,(R (R Z4974 u87 87) u112 112)⟩,⟨⟨Z928,(R Z7572 u24 24),Z928,Z928⟩,Z2199,Z3811,(R (R Z5347 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6022 u123 123),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1353,(R u113 Z2556 113),(R Z4350 u112 112)⟩,⟨⟨Z392,Z6630,Z392,Z392⟩,(R Z1786 u39 39),Z3319,Z4800⟩,⟨⟨Z581,(R (R (R Z7399 u16 16) u24 24) u80 80),Z581,Z581⟩,(R u102 (R Z1974 u101 101) 102),Z3613,(R Z5037 u112 112)⟩,⟨Z999,Z2253,Z3866,(R Z5457 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5546 u87 87) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1133,(R u109 Z2324 109),(R Z4032 u112 112)⟩,⟨⟨(R Z193 u84 84),Z6194,(R Z193 u84 84),(R Z193 u84 84)⟩,(R (R Z1437 u27 27) u60 60),(R u62 Z2745 62),(R Z4531 u96 96)⟩,⟨⟨Z483,(R (R Z6886 u16 16) u80 80),Z483,Z483⟩,Z1829,Z3384,(R (R Z4854 u96 96) u112 112)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u123 123),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,(R u109 Z2115 109),Z3668,(R (R Z5230 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5639 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1250 u84 84) u87 87) u120 120),(R u49 Z2497 49),(R Z4103 u112 112)⟩,⟨⟨(R u102 Z286 102),(R (R Z6310 u16 16) u80 80),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u29 Z1555 29),(R u124 Z2975 124),(R Z4660 u120 120)⟩,⟨⟨Z525,Z7088,Z525,Z525⟩,Z1852,Z3458,(R Z4932 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7461 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2180,Z3759,(R Z5273 u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5954,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1321,(R u49 Z2528 49),(R Z4239 u120 120)⟩,⟨⟨(R Z347 u87 87),Z6414,(R Z347 u87 87),(R Z347 u87 87)⟩,(R Z1733 u38 38),(R u124 Z3094 124),(R Z4747 u120 120)⟩,⟨⟨(R u91 Z557 91),Z7224,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1869,Z3524,(R Z4986 u112 112)⟩,⟨⟨(R Z933 u84 84),(R Z7643 u24 24),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2219,Z3830,(R (R Z5398 u84 84) u112 112)⟩⟩,⟨⟨⟨Z159,Z6074,Z159,Z159⟩,Z1357,(R u49 Z2577 49),(R Z4371 u87 87)⟩,⟨⟨Z402,(R (R Z6733 u16 16) u80 80),Z402,Z402⟩,(R Z1791 u39 39),Z3324,Z4807⟩,⟨⟨Z594,(R (R Z7403 u16 16) u80 80),Z594,Z594⟩,(R u119 (R u103 Z2013 103) 119),Z3618,(R (R Z5047 u112 112) u120 120)⟩,⟨Z1009,(R Z2266 u60 60),Z3875,Z5467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5495 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u29 Z1056 29),Z2272,Z3881⟩,⟨⟨Z166,Z6114,Z166,Z166⟩,(R u91 Z1400 91),(R u49 Z2591 49),(R Z4425 u96 96)⟩,⟨⟨(R u65 Z434 65),(R (R Z6783 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1818,Z3331,(R Z4819 u87 87)⟩,⟨⟨Z607,(R (R (R Z7411 u16 16) u24 24) u80 80),Z607,Z607⟩,Z2048,Z3635,(R Z5211 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5573 u87 87) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1140,(R u45 Z2395 45),Z4070⟩,⟨⟨(R u65 Z232 65),(R (R Z6234 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1473 29),Z2852,Z4568⟩,⟨⟨Z500,(R (R Z6940 u16 16) u80 80),Z500,Z500⟩,Z1834,Z3399,(R Z4884 u112 112)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R (R Z7442 u16 16) u80 80) u123 123),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,Z2150,Z3710,Z5241⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5732 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1278 u27 27),(R u49 Z2505 49),(R Z4211 u96 96)⟩,⟨⟨Z306,(R (R Z6330 u16 16) u80 80),Z306,Z306⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z2997 u126 126),(R (R Z4694 u112 112) u120 120)⟩,⟨⟨Z542,(R (R Z7188 u16 16) u80 80),Z542,Z542⟩,Z1857,Z3488,(R Z4955 u96 96)⟩,⟨⟨Z883,(R (R (R Z7472 u16 16) u80 80) u123 123),Z883,Z883⟩,Z2186,Z3765,(R Z5299 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5974,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1335,(R u113 Z2549 113),(R Z4275 u84 84)⟩,⟨⟨Z366,Z6510,Z366,Z366⟩,(R u102 Z1749 102),(R u124 (R Z3102 u123 123) 124),Z4774⟩,⟨⟨Z568,(R (R Z7298 u16 16) u80 80),Z568,Z568⟩,(R u102 Z1963 102),Z3538,(R (R Z5007 u96 96) u112 112)⟩,⟨⟨(R Z960 u27 27),(R Z7716 u123 123),(R Z960 u27 27),(R Z960 u27 27)⟩,(R (R Z2240 u111 111) u123 123),Z3848,(R Z5424 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5517 u87 87) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1095,Z2283,Z4012⟩,⟨⟨Z180,Z6146,Z180,Z180⟩,(R (R (R u91 Z1411 91) u95 95) u123 123),(R Z2652 u60 60),(R Z4449 u112 112)⟩,⟨⟨(R u14 Z465 14),(R (R Z6787 u16 16) u80 80),(R u14 Z465 14),(R u14 Z465 14)⟩,Z1822,Z3351,Z4831⟩,⟨⟨(R Z614 u80 80),(R (R (R Z7423 u16 16) u24 24) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z2056 u38 38),Z3642,(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5602 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1146,(R (R (R Z2458 u16 16) u46 46) u64 64),Z4084⟩,⟨⟨(R u14 Z255 14),Z6270,(R u14 Z255 14),(R u14 Z255 14)⟩,(R u93 Z1485 93),(R (R Z2942 u123 123) u125 125),Z4650⟩,⟨⟨(R Z507 u78 78),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1838,Z3427,(R (R Z4894 u112 112) u120 120)⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R (R Z7447 u16 16) u80 80),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,(R Z2158 u46 46),Z3729,(R Z5261 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5739 u96 96) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u93 (R u91 Z1292 91) 93),(R u113 Z2519 113),Z4226⟩,⟨⟨(R Z322 u39 39),Z6358,(R Z322 u39 39),(R Z322 u39 39)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z3023 u27 27) u60 60),(R Z4737 u87 87)⟩,⟨⟨Z547,(R (R Z7193 u16 16) u80 80),Z547,Z547⟩,Z1861,Z3496,(R (R Z4968 u87 87) u96 96)⟩,⟨⟨Z908,(R Z7501 u24 24),Z908,Z908⟩,Z2193,Z3794,(R (R (R Z5335 u84 84) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6002,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1348,(R u113 Z2553 113),Z4343⟩,⟨⟨Z385,(R Z6562 u123 123),Z385,Z385⟩,(R u102 Z1757 102),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z4780 u120 120)⟩,⟨⟨Z575,Z7346,Z575,Z575⟩,(R u102 (R Z1971 u101 101) 102),Z3582,(R Z5016 u112 112)⟩,⟨Z993,Z2246,Z3855,(R Z5438 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5537 u87 87) u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1119 u24 24) u30 30),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z4028⟩,⟨⟨(R Z190 u84 84),Z6178,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1425,(R (R (R Z2677 u84 84) u115 115) u120 120),(R Z4516 u96 96)⟩,⟨⟨Z475,(R Z6819 u24 24),Z475,Z475⟩,Z1826,Z3359,(R Z4849 u96 96)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u102 Z2069 102),Z3649,(R Z5225 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5612 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1172 u24 24) u55 55),(R u49 Z2493 49),Z4099⟩,⟨⟨(R u102 Z277 102),(R (R Z6298 u16 16) u80 80),(R u102 Z277 102),(R u102 Z277 102)⟩,(R u93 Z1494 93),(R u62 Z2964 62),(R Z4655 u112 112)⟩,⟨⟨(R Z511 u78 78),Z7082,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1848,Z3454,Z4927⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7454 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2173,Z3741,Z5270⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5838 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1315,(R u49 Z2525 49),Z4231⟩,⟨⟨(R u103 Z335 103),Z6378,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u113 (R u65 Z1701 65) 113),(R u128 (R u124 Z3091 124) 128),Z4744⟩,⟨⟨(R u91 Z554 91),(R (R Z7199 u16 16) u80 80),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1865,Z3506,(R (R Z4975 u87 87) u120 120)⟩,⟨⟨(R Z930 u84 84),(R Z7636 u24 24),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2209,Z3823,(R (R (R Z5368 u84 84) u96 96) u112 112)⟩⟩,⟨⟨⟨Z139,Z6046,Z139,Z139⟩,Z1354,(R u113 Z2557 113),(R Z4351 u112 112)⟩,⟨⟨Z395,Z6642,Z395,Z395⟩,(R Z1787 u39 39),Z3320,(R Z4802 u96 96)⟩,⟨⟨Z585,(R (R Z7400 u16 16) u80 80),Z585,Z585⟩,(R u102 (R Z1975 u101 101) 102),Z3614,(R Z5038 u120 120)⟩,⟨Z1003,Z2255,Z3868,(R Z5458 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5566 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1134,(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),Z4055⟩,⟨⟨(R u1 Z195 1),Z6206,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u91 Z1442 91),(R u62 Z2749 62),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z488,Z6887,Z488,Z488⟩,Z1830,Z3385,(R (R Z4855 u96 96) u120 120)⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z7435 u16 16) u80 80),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,(R u109 Z2116 109),Z3689,(R (R Z5231 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5643 u112 112) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1251 u87 87) u96 96) u120 120),(R u49 Z2499 49),(R Z4104 u112 112)⟩,⟨⟨(R u102 Z289 102),(R (R Z6314 u16 16) u80 80),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u29 Z1556 29),(R u124 Z2976 124),(R Z4675 u112 112)⟩,⟨⟨Z530,Z7089,Z530,Z530⟩,Z1853,Z3460,(R Z4939 u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7462 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2182,Z3761,Z5292⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5958,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1322,(R u49 Z2529 49),(R Z4254 u84 84)⟩,⟨⟨Z353,Z6422,Z353,Z353⟩,(R Z1734 u38 38),(R u128 (R u124 Z3095 124) 128),Z4769⟩,⟨⟨(R u91 Z558 91),Z7245,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1870,Z3527,(R Z4987 u120 120)⟩,⟨⟨Z934,(R Z7646 u24 24),Z934,Z934⟩,Z2224,Z3842,(R (R Z5399 u84 84) u120 120)⟩⟩,⟨⟨⟨Z162,Z6078,Z162,Z162⟩,Z1358,(R u49 Z2578 49),(R Z4384 u87 87)⟩,⟨⟨(R Z403 u80 80),(R (R Z6779 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u103 Z1796 103),Z3325,(R Z4808 u112 112)⟩,⟨⟨Z599,(R (R Z7404 u16 16) u80 80),Z599,Z599⟩,(R u119 (R u103 Z2022 103) 119),Z3619,(R (R Z5194 u84 84) u87 87)⟩,⟨(R Z1011 u24 24),(R Z2267 u60 60),Z3876,(R Z5468 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5510 u87 87) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1065,(R u124 Z2276 124),Z3973⟩,⟨⟨Z167,(R Z6122 u24 24),Z167,Z167⟩,(R (R u91 Z1407 91) u95 95),Z2628,Z4442⟩,⟨⟨(R u65 Z441 65),(R (R Z6784 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1819,Z3335,(R Z4820 u87 87)⟩,⟨⟨Z611,(R (R Z7412 u16 16) u80 80),Z611,Z611⟩,Z2049,Z3637,Z5212⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5577 u87 87) u112 112) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1142,Z2440,Z4071⟩,⟨⟨(R Z244 u101 101),Z6238,(R Z244 u101 101),(R Z244 u101 101)⟩,(R u29 Z1474 29),(R (R (R Z2864 u24 24) u55 55) u64 64),(R Z4572 u112 112)⟩,⟨⟨Z501,(R (R (R Z6944 u16 16) u80 80) u123 123),Z501,Z501⟩,Z1835,Z3412,(R Z4885 u120 120)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z7444 u16 16) u80 80),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z2151,Z3715,(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5733 u96 96) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 (R u91 Z1281 91) 93),(R u113 Z2509 113),Z4215⟩,⟨⟨Z308,(R (R Z6338 u16 16) u80 80),Z308,Z308⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R Z3020 u60 60) u63 63),(R (R Z4695 u112 112) u120 120)⟩,⟨⟨Z543,(R (R (R Z7190 u16 16) u24 24) u80 80),Z543,Z543⟩,Z1858,Z3489,Z4959⟩,⟨⟨Z894,(R (R (R Z7477 u16 16) u80 80) u123 123),Z894,Z894⟩,Z2187,Z3773,(R (R Z5303 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5978,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1341,(R u113 Z2550 113),(R Z4286 u84 84)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6542,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u102 Z1750 102),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z4777⟩,⟨⟨Z569,(R (R Z7301 u16 16) u80 80),Z569,Z569⟩,(R u102 Z1966 102),Z3559,(R (R Z5008 u96 96) u120 120)⟩,⟨(R (R (R Z985 u84 84) u87 87) u115 115),(R (R Z2241 u111 111) u123 123),Z3850,(R (R Z5426 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5532 u87 87) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1114,(R u124 Z2284 124),Z4024⟩,⟨⟨Z185,Z6158,Z185,Z185⟩,(R (R (R u91 Z1412 91) u95 95) u123 123),(R Z2653 u60 60),(R Z4450 u112 112)⟩,⟨⟨(R u14 Z466 14),(R (R (R Z6791 u16 16) u80 80) u123 123),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1823,Z3352,Z4832⟩,⟨⟨Z615,(R (R (R Z7424 u16 16) u24 24) u80 80),Z615,Z615⟩,(R u103 (R u102 Z2057 102) 103),Z3644,(R Z5218 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5603 u96 96) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1147,(R (R (R Z2459 u16 16) u46 46) u64 64),Z4094⟩,⟨⟨(R u14 Z261 14),Z6282,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u93 Z1486 93),Z2946,Z4651⟩,⟨⟨(R Z508 u78 78),(R (R Z7073 u16 16) u80 80),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1845,Z3433,(R Z4923 u87 87)⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z7450 u16 16) u80 80),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,(R Z2159 u46 46),Z3733,(R Z5262 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5743 u96 96) u112 112) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u93 (R u91 Z1293 91) 93),(R (R (R u113 Z2521 113) u115 115) u117 117),Z4227⟩,⟨⟨(R Z323 u39 39),Z6362,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u49 (R u1 Z1678 1) 49),(R (R (R Z3024 u27 27) u60 60) u63 63),Z4738⟩,⟨⟨(R u91 Z548 91),(R (R Z7194 u16 16) u80 80),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1862,Z3498,(R Z4969 u87 87)⟩,⟨⟨Z926,Z7533,Z926,Z926⟩,Z2197,Z3799,(R Z5342 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6006,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1349,(R u113 Z2554 113),Z4345⟩,⟨⟨Z386,Z6578,Z386,Z386⟩,Z1762,Z3317,(R Z4789 u84 84)⟩,⟨⟨Z579,(R Z7351 u123 123),Z579,Z579⟩,(R u102 (R Z1972 u101 101) 102),Z3589,(R Z5017 u120 120)⟩,⟨Z997,Z2247,Z3856,(R Z5439 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5538 u87 87) u96 96) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1122,(R u109 Z2314 109),(R Z4029 u112 112)⟩,⟨⟨(R Z191 u84 84),Z6182,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1427,Z2734,(R Z4525 u96 96)⟩,⟨⟨(R u14 Z476 14),(R Z6820 u24 24),(R u14 Z476 14),(R u14 Z476 14)⟩,Z1827,Z3372,(R Z4852 u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u45 Z2084 45),Z3651,(R Z5228 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5633 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1173 u24 24) u55 55),(R u49 Z2494 49),Z4100⟩,⟨⟨(R u102 Z283 102),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u102 Z283 102),(R u102 Z283 102)⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u62 Z2965 62),(R Z4656 u112 112)⟩,⟨⟨Z512,Z7085,Z512,Z512⟩,Z1850,Z3455,Z4930⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7455 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2176,Z3756,Z5271⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5843 u112 112) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1316,(R u49 Z2526 49),Z4232⟩,⟨⟨(R u103 Z341 103),Z6406,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u113 (R u65 Z1705 65) 113),(R u124 Z3092 124),Z4745⟩,⟨⟨(R u91 Z555 91),(R (R (R Z7200 u16 16) u80 80) u123 123),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1866,Z3512,(R Z4980 u96 96)⟩,⟨⟨(R Z931 u84 84),(R Z7637 u24 24),(R Z931 u84 84),(R Z931 u84 84)⟩,Z2211,Z3827,(R Z5376 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z6054 u24 24),Z141,Z141⟩,Z1355,(R u113 Z2558 113),(R Z4352 u112 112)⟩,⟨⟨Z398,(R Z6666 u123 123),Z398,Z398⟩,(R Z1788 u39 39),Z3321,Z4803⟩,⟨⟨(R Z586 u16 16),(R (R Z7401 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u119 (R u103 Z2009 103) 119),Z3615,(R Z5042 u112 112)⟩,⟨Z1004,Z2260,Z3873,(R (R Z5459 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5567 u87 87) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1135,(R u109 (R u102 Z2360 102) 109),Z4063⟩,⟨⟨(R u1 Z200 1),Z6210,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u124 (R u91 Z1443 91) 124),(R Z2757 u38 38),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z489,(R (R Z6932 u16 16) u80 80),Z489,Z489⟩,Z1831,Z3393,Z4861⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z7436 u16 16) u80 80),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,(R u109 Z2121 109),Z3690,(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5710 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R u49 Z2500 49),(R Z4107 u120 120)⟩,⟨⟨(R u102 Z292 102),(R (R Z6318 u16 16) u80 80),(R u102 Z292 102),(R u102 Z292 102)⟩,(R u29 Z1567 29),(R u124 Z2986 124),(R Z4676 u112 112)⟩,⟨⟨(R Z536 u27 27),Z7090,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1854,Z3462,(R Z4942 u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7465 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2183,Z3762,(R Z5293 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5962,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1323,(R u49 Z2530 49),(R (R Z4258 u84 84) u87 87)⟩,⟨⟨Z354,Z6426,Z354,Z354⟩,(R Z1735 u38 38),(R u128 (R u124 Z3096 124) 128),(R Z4770 u87 87)⟩,⟨⟨Z560,Z7265,Z560,Z560⟩,(R (R Z1894 u38 38) u39 39),Z3528,(R Z5002 u96 96)⟩,⟨⟨Z936,(R Z7654 u24 24),Z936,Z936⟩,(R (R Z2236 u111 111) u123 123),Z3843,(R (R (R Z5408 u84 84) u112 112) u120 120)⟩⟩,⟨⟨⟨Z163,Z6090,Z163,Z163⟩,Z1359,(R u49 Z2579 49),(R Z4395 u87 87)⟩,⟨⟨(R Z405 u80 80),(R (R Z6780 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u103 Z1798 103),Z3326,(R Z4809 u120 120)⟩,⟨⟨Z600,(R (R Z7405 u16 16) u80 80),Z600,Z600⟩,(R (R u103 (R Z2025 u101 101) 103) u111 111),Z3620,(R Z5201 u84 84)⟩,⟨(R Z1015 u24 24),(R Z2268 u60 60),Z3877,(R Z5469 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17496 ok17496)
