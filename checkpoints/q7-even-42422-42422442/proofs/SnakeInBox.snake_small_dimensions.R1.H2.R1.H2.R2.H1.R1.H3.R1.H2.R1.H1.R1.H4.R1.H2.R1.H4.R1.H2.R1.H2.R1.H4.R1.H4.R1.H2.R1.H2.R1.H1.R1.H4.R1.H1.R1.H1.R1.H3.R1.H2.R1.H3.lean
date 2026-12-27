import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s27353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822320286348798918672) (lf 57349) (lf 57349)) (node (lf 157234323775502) (lf 139652204838996) (lf 157234323775502) (lf 157234323775502)) (node (lf 1026930679425286276) (lf 114359611883600) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139105000063164) (lf 1062958370959196230) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 22541666230281) (lf 123155772080156) (lf 22541666230281) (lf 22541666230281)) (node (lf 792726454291169416) (lf 1130533258238197772) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750363153) (lf 7674593206973476683784) (lf 53331750363153) (lf 53331750363153)) (lf 3391789)) (node (node (lf 96216999387275) (lf 9371846801737359360040) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189333009) (lf 1130494776001740822) (lf 26941189333009) (lf 26941189333009)) (node (lf 794653) (lf 129752305074196) (lf 794653) (lf 794653)) (lf 3277175)) (node (node (lf 99516339658901) (lf 117659421818926) (lf 99516339658901) (lf 99516339658901)) (node (lf 1400987) (lf 882796796832153638) (lf 1400987) (lf 1400987)) (node (lf 1621353597059760200) (lf 130855037943876) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 1135017065582231619))) (node (node (node (lf 872488965) (lf 783709903146827800) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 16845438984) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 16845275224) (lf 48933166964805) (lf 48933166964805)) (lf 3195139)) (node (node (lf 92918464454789) (lf 9297969747952281223198) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416805) (lf 792718756098211854) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327403610133) (lf 936823496263729160) (lf 64327403610133) (lf 64327403610133)) (lf 3440961)) (node (node (lf 44531361898505) (lf 98967589650476) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446778294416) (lf 137998776565782) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101313232) (lf 130851950936086) (lf 15101313232) (lf 15101313232)) (lf 878296495001272336)) (node (node (lf 30238650343447) (lf 12885426230) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 91269867946022) (lf 12685058221) (lf 12685058221)) (node (lf 59930564993069) (lf 15972810840) (lf 59930564993069) (lf 59930564993069)) (lf 6198790635077291409424))) (node (node (node (lf 13221601413) (lf 86871887822876) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 137997836943368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 138004682162286) (lf 48933703852041) (lf 48933703852041)) (lf 3326217)) (node (node (lf 9597722763) (lf 9371900839435329765406) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 85221681561614) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609976533143) (lf 882782498684698636) (lf 122609976533143) (lf 122609976533143)) (lf 3457359)) (node (node (lf 114908697043081) (lf 11543347244) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148056213) (lf 2056280) (lf 12148056213) (lf 12148056213)) (node (lf 1925315) (lf 1062931983217033238) (lf 1925315) (lf 1925315)) (lf 878296496611885096)) (node (node (lf 7895918115861830975622) (lf 1008911876090331200) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341871) (lf 138000521396272) (lf 8523341871) (lf 8523341871)) (node (lf 13503584176538450182190) (lf 891802892078989348) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 711647911062257680))) (node (node (node (lf 9597689991) (lf 810733699934355484) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128487) (lf 1130493675819008012) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747527) (lf 90169080578056) (lf 7449747527) (lf 7449747527)) (lf 3440927)) (node (node (lf 86321394720901) (lf 7379481348182792060968) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221927) (lf 1130512368053829652) (lf 131403519221927) (lf 131403519221927)) (node (lf 12691760790363645214744) (lf 747675609374965774) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3309929)) (node (node (lf 1220629) (lf 1135002771930923054) (lf 1220629) (lf 1220629)) (node (lf 1384601) (lf 891802896575283236) (lf 1384601) (lf 1384601)) (node (lf 15369543845) (lf 130853024677926) (lf 15369543845) (lf 15369543845)) (lf 963864884028997667)) (node (node (lf 84122707067016) (lf 9371954905720602493000) (lf 84122707067016) (lf 84122707067016)) (node (lf 565315) (lf 138001863573572) (lf 565315) (lf 565315)) (node (lf 13724936101522781798484) (lf 891809489148756016) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 7379481334988652527632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557896908816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 139652339056726) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5839069255) (lf 1062963871671484496) (lf 5839069255) (lf 5839069255)) (node (lf 1720444884563640382) (lf 8781713142954398154832) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 79791760533807327459983364) (lf 6346436652957855711262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 137998105477132) (lf 11745468587) (lf 11745468587)) (node (lf 14027391120) (lf 7674638242969750470664) (lf 14027391120) (lf 14027391120)) (lf 3211569)) (node (node (lf 96217938911371) (lf 117659019165736) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416605713) (lf 1130511268676403222) (lf 35737416605713) (lf 35737416605713)) (node (lf 1024077) (lf 747678907909849108) (lf 1024077) (lf 1024077)) (lf 3416479)) (node (node (lf 117110136316053) (lf 139649654702126) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 936839992360697894) (lf 1548349) (lf 1548349)) (node (lf 1621353597059530792) (lf 13288276038) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 1597516))) (node (node (node (lf 1409392645) (lf 10200989720) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 1130494775062216712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874311) (lf 138004547862632) (lf 57729796874311) (lf 57729796874311)) (lf 3318163)) (node (node (lf 92919001391241) (lf 10603642910) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307651620) (lf 891797947900542990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295908548) (lf 74774710255624) (lf 14295908548) (lf 14295908548)) (lf 3547567)) (node (node (lf 44533509398541) (lf 11543167020) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308936883) (lf 16845668388) (lf 16308936883) (lf 16308936883)) (node (lf 942187) (lf 738672808166719510) (lf 942187) (lf 942187)) (lf 13087408144)) (node (node (lf 47830836371475) (lf 117653516156982) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091053) (lf 891809493645049904) (lf 16980091053) (lf 16980091053)) (node (lf 13429720636300764741676) (lf 15972810856) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 7822104113566684741648))) (node (node (node (lf 7231862348606289805445) (lf 756690504405811228) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 1130534357481406472) (lf 96218610196615) (lf 96218610196615)) (node (lf 110514274869385) (lf 630578722541502472) (lf 110514274869385) (lf 110514274869385)) (lf 3375377)) (node (node (lf 7453250302387237781643) (lf 9298167906335885885470) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 698140415546802196) (lf 1433647) (lf 1433647)) (node (lf 118211594469526) (lf 675618017350172686) (lf 118211594469526) (lf 118211594469526)) (lf 3178841)) (node (node (lf 7674638247921714299016) (lf 8265096202707324796972) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638307581975) (lf 16846258284) (lf 34638307581975) (lf 34638307581975)) (node (lf 7315726437) (lf 114360215797796) (lf 7315726437) (lf 7315726437)) (lf 900812289283219496)) (node (node (lf 963857191810515078) (lf 117660629778496) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 1130512371275055172) (lf 12819226783) (lf 12819226783)) (node (lf 131407344877742) (lf 1062939679261524004) (lf 131407344877742) (lf 131407344877742)) (lf 7379454313390888255504))) (node (node (node (lf 10134610055) (lf 7896071240443822080028) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 1130500272888872972) (lf 57727112224777) (lf 57727112224777)) (node (lf 183625824469062) (lf 108860778528776) (lf 183625824469062) (lf 183625824469062)) (lf 3195173)) (node (node (lf 702640716170477700) (lf 7379508369780556333096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384938639) (lf 85222084116500) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827019) (lf 891790797451083790) (lf 1827019) (lf 1827019)) (lf 3309933)) (node (node (lf 46731190542357) (lf 9298023799943902789678) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 90170356203556) (lf 1564861) (lf 1564861)) (node (lf 7986815079) (lf 114361021104176) (lf 7986815079) (lf 7986815079)) (lf 900827139535339566)) (node (node (lf 1269899) (lf 963886874261880908) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 1130517868967493702) (lf 1663171) (lf 1663171)) (node (lf 13724936101521842143284) (lf 891820484265033796) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 8264925050528321617936)))) (node (node (node (node (lf 1597573) (lf 138548129792016) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 698134917183275016) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 138002668879952) (lf 127008023044231) (lf 127008023044231)) (lf 2089185)) (node (node (lf 79791760605869320014209028) (lf 92369580261406) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772016811) (lf 698140415144149006) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 882780299661443080) (lf 14430150867) (lf 14430150867)) (lf 3408183)) (node (node (lf 783705509597364358) (lf 139649252048936) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783085) (lf 85222218203158) (lf 106114751783085) (lf 106114751783085)) (node (lf 17114603743) (lf 91269531746326) (lf 17114603743) (lf 17114603743)) (lf 3441023)) (node (node (lf 117110136283269) (lf 105565196386356) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 91269867831334) (lf 8389140541) (lf 8389140541)) (node (lf 16040960235) (lf 13288521798) (lf 16040960235) (lf 16040960235)) (lf 15033720928))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 1130511267736879112) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 10402840680) (lf 57729259986953) (lf 57729259986953)) (lf 3482023)) (node (node (lf 6198790635083801870468) (lf 954849988058906654) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125901) (lf 85221681332238) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367)) (lf 3260741)) (node (node (lf 10035389090457605734408) (lf 105564659515436) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325524299813) (lf 16845766704) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990885) (lf 8707610882799672016918) (lf 1990885) (lf 1990885)) (lf 878297595318222876)) (node (node (lf 87421443301523) (lf 14227767350) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592311) (lf 96767425839152) (lf 4362592311) (lf 4362592311)) (node (lf 1135037413930598572) (lf 15972876398) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 6641530507245635469328))) (node (node (node (lf 2617319431) (lf 7895981168451274506268) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 137997837058056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 110514207752328) (lf 639585919782993928) (lf 110514207752328) (lf 110514207752328)) (lf 3178773)) (node (node (lf 42333143965709) (lf 9372080983420424912926) (lf 42333143965709) (lf 42333143965709)) (node (lf 25841409253391) (lf 1130493676355878932) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106603545) (lf 107761669537806) (lf 48934106603545) (lf 48934106603545)) (lf 3514795)) (node (node (lf 1204243) (lf 9371909854331165917228) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1269878) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7852630117) (lf 11006820388) (lf 7852630117) (lf 7852630117)) (lf 13087604776)) (node (node (lf 48929945346057) (lf 138551351017536) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 138001863344196) (lf 1581121) (lf 1581121)) (node (lf 7986913395) (lf 792724800862027814) (lf 7986913395) (lf 7986913395)) (lf 6420241635954756255760))) (node (node (node (lf 13355901063) (lf 954848888547278876) (lf 13355901063) (lf 13355901063)) (node (lf 92919941079177) (lf 1130512367516958732) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448841) (lf 129751499767816) (lf 5436448841) (lf 5436448841)) (lf 3326245)) (node (node (lf 774704907479523460) (lf 7822284270745919422504) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959783715651726) (lf 85222084214804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 2056403) (lf 78073245138958) (lf 2056403) (lf 2056403)) (lf 3539315)) (node (node (lf 83418980840616371454885892) (lf 954858784151928878) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2056381) (lf 1071946881670430756) (lf 2056381) (lf 2056381)) (node (lf 7449927719) (lf 130853695766576) (lf 7449927719) (lf 7449927719)) (lf 11677491246)) (node (node (lf 86321998758028) (lf 14362001484) (lf 86321998758028) (lf 86321998758028)) (node (lf 97926681115943860034904130) (lf 138001997692998) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 69826975031351) (lf 1062957271447437380) (lf 69826975031351) (lf 69826975031351)) (lf 98965710602256)))) (node (node (node (node (lf 1204363) (lf 9297861658262689251352) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 698139315229851656) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 138004547862616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1843393)) (node (node (lf 92919001325703) (lf 94568603549726) (lf 92919001325703) (lf 92919001325703)) (node (lf 24741897609229) (lf 738675560569667598) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929188018558074372242) (lf 891787498916200456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3473723)) (node (node (lf 1187857) (lf 7822203208151649861676) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 1130533258909286422) (lf 106114751766673) (lf 106114751766673)) (node (lf 17114587295) (lf 114359276273686) (lf 17114587295) (lf 17114587295)) (lf 1597475)) (node (node (lf 7822230218758660702340) (lf 123157382692916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107757) (lf 1071947981182058534) (lf 8389107757) (lf 8389107757)) (node (lf 16040943787) (lf 130855843250256) (lf 16040943787) (lf 16040943787)) (lf 16912449603))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1130517864806744072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 129752774901868) (lf 57730333745221) (lf 57730333745221)) (lf 3211529)) (node (node (lf 7379454317793767399558) (lf 1134993975838081054) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304007577741) (lf 1062934733740933134) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426780905495) (lf 114358605185036) (lf 65426780905495) (lf 65426780905495)) (lf 3211591)) (node (node (lf 97316511015049) (lf 109962706092076) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170917) (lf 16845946950) (lf 12148170917) (lf 12148170917)) (node (lf 1990887) (lf 882787996242837526) (lf 1990887) (lf 1990887)) (lf 13087506460)) (node (node (lf 118207768879239) (lf 16912449590) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309039) (lf 1062946279485440048) (lf 4228309039) (lf 4228309039)) (node (lf 1957999) (lf 8707610890496253411364) (lf 1957999) (lf 1957999)) (lf 6198817656675055681552))) (node (node (node (lf 4764852231) (lf 9371720694350722990108) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663461) (lf 698140415009931276) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 82472499068936) (lf 59928820162629) (lf 59928820162629)) (lf 3424537)) (node (node (lf 81000834017446539126980612) (lf 774711499985092648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 1130500273425743892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287332377) (lf 9530310670) (lf 53332287332377) (lf 53332287332377)) (lf 3178857)) (node (node (lf 14161191059) (lf 139649520484396) (lf 14161191059) (lf 14161191059)) (node (lf 1482921) (lf 792723704772952100) (lf 1482921) (lf 1482921)) (node (lf 7852564517) (lf 114360350015526) (lf 7852564517) (lf 7852564517)) (lf 900814494413422636)) (node (node (lf 84122774184073) (lf 8265096218100487585864) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702576) (lf 1130533261996294212) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 68727329415253) (lf 1071947978161979430) (lf 68727329415253) (lf 68727329415253)) (lf 7822194185559232315408))) (node (node (node (lf 13745036271623) (lf 1144000075715411996) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879653541) (lf 137998105247756) (lf 11879653541) (lf 11879653541)) (node (lf 6510223377) (lf 738665111585325064) (lf 6510223377) (lf 6510223377)) (lf 3260711)) (node (node (lf 3154255887) (lf 7822320299542938452008) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365801) (lf 16845553686) (lf 26941189365801) (lf 26941189365801)) (node (lf 1126021966727823514) (lf 8707538824106122330132) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3309941)) (node (node (lf 99516339626131) (lf 1144009971320061998) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 90170356318244) (lf 2056383) (lf 2056383)) (node (lf 16040911047) (lf 114362363281476) (lf 16040911047) (lf 16040911047)) (lf 109962102145096)) (node (node (lf 34636696838159) (lf 1144052852273938508) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111478853765) (lf 1130534361642156102) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089211) (lf 936857580050448454) (lf 2089211) (lf 2089211)) (lf 8265006115321614434320))))) (node (node (node (node (node (lf 286725) (lf 7896107262643771342864) (lf 286725) (lf 286725)) (node (lf 1288063580368977934) (lf 9372081013107238862932) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412670170696942895236) (lf 138002668650576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2089087) (lf 108859570847814) (lf 2089087) (lf 2089087))) (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 1071941932861472780) (lf 1400875) (lf 1400875)) (node (lf 12396644407632368042000) (lf 747672310840082440) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3359023)) (node (node (lf 87420906365063) (lf 1008898681950797864) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622097) (lf 792718756635082774) (lf 35737416622097) (lf 35737416622097)) (node (lf 696397) (lf 130851816718356) (lf 696397) (lf 696397)) (lf 3449251)) (node (node (lf 117108525703317) (lf 123156980039726) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056363) (lf 1130511269750145062) (lf 2056363) (lf 2056363)) (node (lf 1621353597059760168) (lf 13154287684) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 1144024264971190339))) (node (node (node (lf 1409359877) (lf 95667712540696) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 738675560167014408) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259987013) (lf 10402840664) (lf 57729259987013) (lf 57729259987013)) (lf 3219847)) (node (node (lf 110510650499205) (lf 86866519310366) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416781) (lf 1130500273023090702) (lf 59926672416781) (lf 59926672416781)) (node (lf 7852433477) (lf 74773770731528) (lf 7852433477) (lf 7852433477)) (lf 3473729)) (node (node (lf 44533509398543) (lf 9297969755648862617644) (lf 44533509398543) (lf 44533509398543)) (node (lf 3691421747) (lf 85222218448918) (lf 3691421747) (lf 3691421747)) (node (lf 843877) (lf 10067279894) (lf 843877) (lf 843877)) (lf 783715955024183312)) (node (node (lf 47830836387863) (lf 1144019866924613686) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 137999850324006) (lf 12685058205) (lf 12685058205)) (node (lf 59930162339885) (lf 950360) (lf 59930162339885) (lf 59930162339885)) (lf 6420151563962208682000))) (node (node (node (lf 11074183301) (lf 6346436651858344083484) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 1062934733338279944) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 5534653800828964536328) (lf 57729796874249) (lf 57729796874249)) (lf 3457291)) (node (node (lf 13624254603) (lf 117658348077086) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 137998239694862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122060220809414) (lf 82472901722126) (lf 122060220809414) (lf 122060220809414)) (lf 3244369)) (node (node (lf 114910844559501) (lf 1135001672419475500) (lf 114910844559501) (lf 114910844559501)) (node (lf 846776247694688404) (lf 1269864) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1925283) (lf 91270471270436) (lf 1925283) (lf 1925283)) (lf 783718705078321192)) (node (node (lf 963857191877664914) (lf 12885524544) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341855) (lf 96767426084912) (lf 8523341855) (lf 8523341855)) (node (lf 140203773485231) (lf 891802894092255268) (lf 140203773485231) (lf 140203773485231)) (lf 6346436645261274316816))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 747682759690207244) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436399631) (lf 91268592222216) (lf 5436399631) (lf 5436399631)) (lf 3473695)) (node (node (lf 95117487743109) (lf 783718699239850024) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403519221903) (lf 936833944576983060) (lf 131403519221903) (lf 131403519221903)) (node (lf 12691792317210438467608) (lf 792711605648752654) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3342697)) (node (node (lf 15944596496403) (lf 1144009971319881774) (lf 15944596496403) (lf 15944596496403)) (node (lf 105565197238424) (lf 1130512369127571492) (lf 105565197238424) (lf 105565197238424)) (node (lf 129757741613220) (lf 11141038118) (lf 129757741613220) (lf 129757741613220)) (lf 11544059948)) (node (node (lf 1286299) (lf 138551887888456) (lf 1286299) (lf 1286299)) (node (lf 581699) (lf 107762542362692) (lf 581699) (lf 581699)) (node (lf 13724936101522781798452) (lf 891809491162021936) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 783705505100316688)))) (node (node (node (node (lf 1106053) (lf 9298113855443775946768) (lf 1106053) (lf 1106053)) (node (lf 999903581552459918) (lf 138553498501216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217821732469624815622) (lf 1130533262801600592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1148555359906676926) (lf 129749620686936) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 79791760605864921497911300) (lf 7084306415907579953182) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 85221547360268) (lf 11611234443) (lf 11611234443)) (node (lf 15034097808) (lf 792708307113869320) (lf 15034097808) (lf 15034097808)) (lf 3244337)) (node (node (lf 96217938911367) (lf 123156577386536) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416572945) (lf 891797948437413910) (lf 35737416572945) (lf 35737416572945)) (node (lf 630813) (lf 747678908983590932) (lf 630813) (lf 630813)) (lf 3359103)) (node (node (lf 99516339626117) (lf 9372080992216517935150) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 1130517866820010022) (lf 4362575925) (lf 4362575925)) (node (lf 1621353596925313064) (lf 13288407110) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 963886874261880867))) (node (node (node (lf 2483134469) (lf 105563317338136) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 792718755695558664) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453641) (lf 130852286480488) (lf 44535120453641) (lf 44535120453641)) (lf 3326211)) (node (node (lf 110511187435657) (lf 1134993975837900830) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 1130512367651176462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117112082825364) (lf 1062924286098735112) (lf 117112082825364) (lf 117112082825364)) (lf 3178821)) (node (node (lf 44533509398537) (lf 1135001672419295276) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089970077883973778) (lf 11141341222) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 106994141370981130044981282) (lf 8707601875600417259542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 756694358065217564)) (node (node (lf 47832446984211) (lf 123151745384502) (lf 47832446984211) (lf 47832446984211)) (node (lf 16980091037) (lf 1130512369932877872) (lf 16980091037) (lf 16980091037)) (node (lf 139104127639725) (lf 966760) (lf 139104127639725) (lf 139104127639725)) (lf 5829873768000938803216))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (node (lf 127004935774343) (lf 85221278908424) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455614601) (lf 5460875831733246869512) (lf 114912455614601) (lf 114912455614601)) (lf 3457297)) (node (node (lf 1155085) (lf 9371954882630858309662) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 10403086356) (lf 26941189316623) (lf 26941189316623)) (node (lf 122060220711062) (lf 90169483231246) (lf 122060220711062) (lf 122060220711062)) (lf 3211609)) (node (node (lf 936845489248256140) (lf 116559775957036) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65425170161703) (lf 15973179502) (lf 65425170161703) (lf 65425170161703)) (node (lf 7852597349) (lf 11006705700) (lf 7852597349) (lf 7852597349)) (lf 92369916100648)) (node (node (lf 1253401) (lf 123158187999296) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 936856485035114564) (lf 17114325167) (lf 17114325167)) (node (lf 139654017663150) (lf 90167738957860) (lf 139654017663150) (lf 139654017663150)) (lf 756683907336044560))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 882790748511567884) (lf 57727649128457) (lf 57727649128457)) (node (lf 183623811121166) (lf 114358336749576) (lf 183623811121166) (lf 183623811121166)) (lf 3227941)) (node (node (lf 774698310208405636) (lf 864783491727278120) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 137998642249748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2056415) (lf 891790799464349710) (lf 2056415) (lf 2056415)) (lf 3162479)) (node (node (lf 46732801155093) (lf 9371810776238875213870) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548467) (lf 137999715991588) (lf 1548467) (lf 1548467)) (node (lf 7047274567) (lf 11811881008) (lf 7047274567) (lf 7047274567)) (lf 95668450983982)) (node (node (lf 1946329101) (lf 14227767372) (lf 1946329101) (lf 1946329101)) (node (lf 1728707) (lf 108862053744710) (lf 1728707) (lf 1728707)) (node (lf 69826975260759) (lf 936856480538820676) (lf 69826975260759) (lf 69826975260759)) (lf 95667175669776)))) (node (node (node (node (lf 1138823) (lf 139647641436176) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 1130480481410842632) (lf 352291) (lf 352291)) (node (lf 1035945575462789314) (lf 138002668896336) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2089153)) (node (node (lf 84122371432583) (lf 6420241643651337650206) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 1130485979371716622) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 882780300735184904) (lf 14295916691) (lf 14295916691)) (lf 3424567)) (node (node (lf 783713206245908618) (lf 7084333445201925619756) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 97318524526737) (lf 137998776336406) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101321375) (lf 96767089967126) (lf 15101321375) (lf 15101321375)) (lf 3473791)) (node (node (lf 6641530511650192507012) (lf 12080218164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074925) (lf 137999850209318) (lf 4094074925) (lf 4094074925)) (node (lf 15906726091) (lf 13959364688) (lf 15906726091) (lf 15906726091)) (lf 15033172035))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 891797947497889800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852101) (lf 16845291624) (lf 48933703852101) (lf 48933703852101)) (lf 3514795)) (node (node (lf 7379382255801213173892) (lf 963857187447865374) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 137998239465486) (lf 103915728511141) (lf 103915728511141)) (node (lf 65426915254343) (lf 96766418878476) (lf 65426915254343) (lf 65426915254343)) (lf 3293509)) (node (node (lf 79724190736521) (lf 9371810775139363586092) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 13154607172) (lf 64324987297813) (lf 64324987297813)) (node (lf 1876163) (lf 7305703369191469744150) (lf 1876163) (lf 1876163)) (lf 900827138327379996)) (node (node (lf 118207768879251) (lf 1135023662652096566) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592303) (lf 138000521166896) (lf 4362592303) (lf 4362592303)) (node (lf 130307833233580) (lf 966772) (lf 130307833233580) (lf 130307833233580)) (lf 7379400270195359711248))) (node (node (node (lf 4764803079) (lf 8264916049926136627228) (lf 4764803079) (lf 4764803079)) (node (lf 1035920284480454790) (lf 698136016963354636) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114362699792520) (lf 81372987424776) (lf 114362699792520) (lf 114362699792520)) (lf 3195157)) (node (node (lf 42334217707533) (lf 6420241649148895789096) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810471) (lf 747682760227078164) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287348761) (lf 108861181181966) (lf 53332287348761) (lf 53332287348761)) (lf 3539297)) (node (node (lf 1543675923) (lf 123156845821996) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 2056310) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315693637) (lf 96768163708966) (lf 7315693637) (lf 7315693637)) (lf 783720904101576748)) (node (node (lf 48929945329673) (lf 139650862661696) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441187619047702576) (lf 107762542248004) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1666396741098692658) (lf 882796792335859750) (lf 1666396741098692658) (lf 1666396741098692658)) (lf 7084324422609508073488))) (node (node (node (lf 13356032135) (lf 1008892084881031196) (lf 13356032135) (lf 13356032135)) (node (lf 11879653543) (lf 936833944040112140) (lf 11879653543) (lf 11879653543)) (node (lf 6510223437) (lf 130851011411976) (lf 6510223437) (lf 6510223437)) (lf 3162407)) (node (node (lf 1171471) (lf 105564391079976) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 137998642348052) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728667) (lf 8781713106670514438158) (lf 1728667) (lf 1728667)) (lf 3178869)) (node (node (lf 86321931657363) (lf 963865983540887598) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564851) (lf 1130534359360454692) (lf 1564851) (lf 1564851)) (node (lf 7986798663) (lf 11812110384) (lf 7986798663) (lf 7986798663)) (lf 13087653934)) (node (node (lf 103364630364308) (lf 15033172044) (lf 103364630364308) (lf 103364630364308)) (node (lf 97926681079912863791333380) (lf 1062958374113345606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13798732086116386390102) (lf 1071964470836396100) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 9297969740255699828752)))) (node (node (node (node (lf 1597579) (lf 7379454317788934766616) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 1130484879457419272) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 130852286480472) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139654889996480)) (node (node (lf 110511187370119) (lf 95668115193886) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 1130493675953225742) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 891787499989942280) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 9346855575561) (lf 8264925065921484406828) (lf 9346855575561) (lf 9346855575561)) (node (lf 864788446912544936) (lf 1071941933532561430) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1843297) (lf 10067050518) (lf 1843297) (lf 1843297)) (lf 878287698908119056)) (node (node (lf 7822230220957683957892) (lf 138550545711156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107741) (lf 1130534359494672422) (lf 8389107741) (lf 8389107741)) (node (lf 9224444023324234301610) (lf 13959610448) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 16913031292))) (node (node (node (lf 13221568645) (lf 6346391615862070296604) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 85221278679048) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 138004547928172) (lf 48933166948361) (lf 48933166948361)) (lf 3227913)) (node (node (lf 7379454317793767399556) (lf 1144001175227039774) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739076749) (lf 1130533258372415502) (lf 130303739076749) (lf 130303739076749)) (node (lf 1540295949653041222) (lf 129751768203276) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 3260743)) (node (node (lf 114908697059465) (lf 9371846803936382615596) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148170901) (lf 13959913552) (lf 12148170901) (lf 12148170901)) (node (lf 1892547) (lf 891795196571336726) (lf 1892547) (lf 1892547)) (lf 878296495940796446)) (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 1130533260654116912) (lf 4228309023) (lf 4228309023)) (node (lf 8523735147) (lf 747687705881919524) (lf 8523735147) (lf 8523735147)) (lf 6346391609265000529936))) (node (node (node (lf 2617434119) (lf 783712102170083356) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 10403020812) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 7674521149379438624776) (lf 44535388872717) (lf 44535388872717)) (lf 3391773)) (node (node (lf 86321394720907) (lf 7895981175048344272936) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318524510375) (lf 882790749048438804) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933972287513) (lf 129751902421006) (lf 48933972287513) (lf 48933972287513)) (lf 3211625)) (node (node (lf 12013723795) (lf 98967723868206) (lf 12013723795) (lf 12013723795)) (node (lf 1482905) (lf 1130500274499485732) (lf 1482905) (lf 1482905)) (node (lf 6778560549) (lf 11140792358) (lf 6778560549) (lf 6778560549)) (lf 900827139401121836)) (node (node (lf 10268893333) (lf 116561655005256) (lf 10268893333) (lf 10268893333)) (node (lf 175926223028272) (lf 1071964473856475204) (lf 175926223028272) (lf 175926223028272)) (node (lf 64329148440629) (lf 1062940778773151782) (lf 64329148440629) (lf 64329148440629)) (lf 8264916043329066860560))) (node (node (node (lf 22541129293831) (lf 116558702215196) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318121808009) (lf 85221547245580) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750395977) (lf 8707601867903835865096) (lf 53331750395977) (lf 53331750395977)) (lf 3309863)) (node (node (lf 3154370575) (lf 7896107275837910876200) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622125) (lf 738675561106538518) (lf 35737416622125) (lf 35737416622125)) (node (lf 794709) (lf 96766955749396) (lf 794709) (lf 794709)) (lf 3342709)) (node (node (lf 117108525670547) (lf 7896161322331974303790) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466539) (lf 137999716106276) (lf 1466539) (lf 1466539)) (node (lf 16040911015) (lf 13154058308) (lf 16040911015) (lf 16040911015)) (lf 109964249628744)) (node (node (lf 1288063580368977934) (lf 9298122900026426048596) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125908377182341) (lf 138001997791302) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056435) (lf 936857581124190278) (lf 2056435) (lf 2056435)) (lf 105562780467216))))) (node (node (node (node (node (lf 286727) (lf 109960827043856) (lf 286727) (lf 286727)) (node (lf 855771350710796430) (lf 123159664394326) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276495052932) (lf 114359612014672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 210015244697662) (lf 8781713137456840015942) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 40134926082057) (lf 139648446742556) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154485291) (lf 1130534357749841932) (lf 3154485291) (lf 3154485291)) (node (lf 123709085524113) (lf 8707610875103090622472) (lf 123709085524113) (lf 123709085524113)) (lf 3457327)) (node (node (lf 96216999387271) (lf 11274911784) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416605737) (lf 1130500273559961622) (lf 35737416605737) (lf 35737416605737)) (node (lf 1024085) (lf 9933062164) (lf 1024085) (lf 1024085)) (lf 3187075)) (node (node (lf 99516071190661) (lf 9371954891426951331886) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056347) (lf 891803996086911014) (lf 2056347) (lf 2056347)) (node (lf 13282128667113555558440) (lf 13154304068) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1335372))) (node (node (node (lf 2483101701) (lf 98966247473176) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 1130493675550572552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 16845291608) (lf 40136939708425) (lf 40136939708425)) (lf 3260675)) (node (node (lf 110511187370117) (lf 954849988058726430) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723173) (lf 882790748645785614) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135043605) (lf 1062924286098604040) (lf 64327135043605) (lf 64327135043605)) (lf 3506497)) (node (node (lf 26939175837705) (lf 900814488306368556) (lf 26939175837705) (lf 26939175837705)) (node (lf 7717953587) (lf 137998776582166) (lf 7717953587) (lf 7717953587)) (node (lf 942181) (lf 10067296278) (lf 942181) (lf 942181)) (lf 79169938022416)) (node (node (lf 47832447000599) (lf 1008916274136809526) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091061) (lf 882802294390292528) (lf 16980091061) (lf 16980091061)) (node (lf 68726792233005) (lf 966744) (lf 68726792233005) (lf 68726792233005)) (lf 6641512492847125954576))) (node (node (node (lf 13221666949) (lf 7084306414808068325404) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 1130533257969762312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 76974940848136) (lf 57730333745161) (lf 57730333745161)) (lf 3244301)) (node (node (lf 11476787339) (lf 9298122870339612098590) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 85221681577998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 999917328870719638) (lf 7305586271203111387150) (lf 999917328870719638) (lf 999917328870719638)) (lf 3424599)) (node (node (lf 114910844559497) (lf 1144008871808434220) (lf 114910844559497) (lf 114910844559497)) (node (lf 30239992635415) (lf 2056296) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 96768029491236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 92362600939555)) (node (node (lf 963853893275631750) (lf 1135012667535753280) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575599) (lf 138000521412656) (lf 12953575599) (lf 12953575599)) (node (lf 139654017663206) (lf 90166933520420) (lf 139654017663206) (lf 139654017663206)) (lf 6420223621556246741008))) (node (node (node (lf 11208302727) (lf 1134992876326273052) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 1130494775330652172) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747471) (lf 96766150443016) (lf 7449747471) (lf 7449747471)) (lf 3490079)) (node (node (lf 95118293082253) (lf 7895990182247599030312) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971407) (lf 85222083985428) (lf 131403384971407) (lf 131403384971407)) (node (lf 12691792317210304249880) (lf 882783598196326414) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195245)) (node (node (lf 29139004465171) (lf 8265006131814288850990) (lf 29139004465171) (lf 29139004465171)) (node (lf 516157) (lf 90170356072484) (lf 516157) (lf 516157)) (node (lf 1892455) (lf 107763951239216) (lf 1892455) (lf 1892455)) (lf 13087637548)) (node (node (lf 1302683) (lf 139651399532616) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 138001863589956) (lf 1614019) (lf 1614019)) (node (lf 13724936101522781667380) (lf 1071953475720118320) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 7822203192758487072784)))) (node (node (node (node (lf 1138821) (lf 9371900831738748370960) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 139653010145376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023060679) (lf 1071971070926241872) (lf 127008023060679) (lf 127008023060679)) (lf 2089213)) (node (node (lf 79791760605869319544422404) (lf 7379454321087469649950) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 137998105493516) (lf 15772000427) (lf 15772000427)) (node (lf 123159329702032) (lf 792708308187611144) (lf 123159329702032) (lf 123159329702032)) (lf 3309873)) (node (node (lf 6420178585566483398790) (lf 9298167911833444024360) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215841098488869093392) (lf 1130512368188047382) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1024029) (lf 792714905257377812) (lf 1024029) (lf 1024029)) (lf 3383707)) (node (node (lf 117108525670533) (lf 864790088797044788) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 91269867700262) (lf 4362575917) (lf 4362575917)) (node (lf 7449976939) (lf 129755660517446) (lf 7449976939) (lf 7449976939)) (lf 14362894422))) (node (node (node (lf 4630618117) (lf 10201169944) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 1130500272620437512) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745223) (lf 138004682096744) (lf 57730333745223) (lf 57730333745223)) (lf 3350935)) (node (node (lf 110512261177481) (lf 864777994974527518) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292645) (lf 936833944174329870) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295908500) (lf 74774576168968) (lf 14295908500) (lf 14295908500)) (lf 3195205)) (node (node (lf 10035389073414974177288) (lf 864785691555921964) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 16845684774) (lf 1482805) (lf 1482805)) (node (lf 1892581) (lf 738672810179985430) (lf 1892581) (lf 1892581)) (lf 878296495806578716)) (node (node (lf 47832447049751) (lf 622646) (lf 47832447049751) (lf 47832447049751)) (node (lf 9298023808193998979228) (lf 936845489918836784) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104127590573) (lf 130857722298476) (lf 139104127590573) (lf 139104127590573)) (lf 6198808649475800924176))) (node (node (node (lf 1006706695) (lf 7084324429206577840156) (lf 1006706695) (lf 1006706695)) (node (lf 783718705347707014) (lf 137997837041672) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912455598217) (lf 5534662808028219293704) (lf 114912455598217) (lf 114912455598217)) (lf 3490065)) (node (node (lf 42333143932939) (lf 138549069316126) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060967) (lf 16845537300) (lf 61026184060967) (lf 61026184060967)) (node (lf 999917328870719638) (lf 91268994875406) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277145)) (node (node (lf 936845489248256136) (lf 9371900847131911159852) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424633159703) (lf 16846274670) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047258181) (lf 129753378816036) (lf 7047258181) (lf 7047258181)) (lf 107213658619944)) (node (node (lf 13745439023113) (lf 9298167925027583557696) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 1130517868833275972) (lf 17114325151) (lf 17114325151)) (node (lf 139654017630382) (lf 7674638259462424887334) (lf 139654017630382) (lf 139654017630382)) (lf 7895963147455695224848))) (node (node (node (lf 13355835527) (lf 9298023790048298139676) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824421) (lf 1130511268005314572) (lf 97318121824421) (lf 97318121824421)) (node (lf 183625824469006) (lf 9127526408) (lf 183625824469006) (lf 183625824469006)) (lf 3260709)) (node (node (lf 774704907479523466) (lf 11274731560) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959783715651750) (lf 1062934734143586324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1826971) (lf 78072305614862) (lf 1826971) (lf 1826971)) (lf 3285391)) (node (node (lf 46732801187861) (lf 900815588086579246) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 1062939682415673380) (lf 1548459) (lf 1548459)) (node (lf 7047274535) (lf 11812012080) (lf 7047274535) (lf 7047274535)) (lf 107214061273134)) (node (node (lf 1279055281468375052) (lf 1135023662652096588) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1613893) (lf 138001997561926) (lf 1613893) (lf 1613893)) (node (lf 69826975260727) (lf 936856481612562500) (lf 69826975260727) (lf 69826975260727)) (lf 9297942718657935556624)))) (node (node (node (node (lf 1204359) (lf 9372080975723843518480) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 698136016694919176) (lf 417827) (lf 417827)) (node (lf 963880284776317062) (lf 10402725976) (lf 963880284776317062) (lf 963880284776317062)) (lf 2072801)) (node (node (lf 92918464454791) (lf 7379472335485979164702) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 10403037198) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 8707745983091911983112) (lf 16309215443) (lf 16309215443)) (lf 3359035)) (node (node (lf 783713206245908614) (lf 7379481350381815316524) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783057) (lf 85222218334230) (lf 106114751783057) (lf 106114751783057)) (node (lf 17114587351) (lf 107762206408726) (lf 17114587351) (lf 17114587351)) (lf 3506559)) (node (node (lf 7822122132367603810436) (lf 1135006070465986612) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8389107765) (lf 1062940781927301158) (lf 8389107765) (lf 8389107765)) (node (lf 15906726059) (lf 13959495760) (lf 15906726059) (lf 15906726059)) (lf 15033983072))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 1130512367248523272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 1071986464089030764) (lf 57729796874309) (lf 57729796874309)) (lf 3547567)) (node (node (lf 7379454313395251101828) (lf 1008893184392658974) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 85221681463310) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 107761535320076) (lf 48934106488855) (lf 48934106488855)) (lf 3342661)) (node (node (lf 97316511015053) (lf 900814488574951468) (lf 97316511015053) (lf 97316511015053)) (node (lf 11363464594523139899412) (lf 16845930564) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1876131) (lf 792716003695263766) (lf 1876131) (lf 1876131)) (lf 107212853313564)) (node (node (lf 87421443301511) (lf 14362001462) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592287) (lf 96767425970224) (lf 4362592287) (lf 4362592287)) (node (lf 138554371817644) (lf 6494001601647080685604) (lf 138554371817644) (lf 138554371817644)) (lf 7822122127965194256400))) (node (node (node (lf 1543626759) (lf 94568469331996) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583015338118) (lf 1130481581190922252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362699776136) (lf 6124985639985762959368) (lf 114362699776136) (lf 114362699776136)) (lf 3277077)) (node (node (lf 42334217805837) (lf 7084324435803647606824) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 1130494775867523092) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106505241) (lf 114358739402766) (lf 48934106505241) (lf 48934106505241)) (lf 3162467)) (node (node (lf 10134659219) (lf 9298167914032467279916) (lf 10134659219) (lf 10134659219)) (node (lf 12953493673) (lf 747687708499165220) (lf 12953493673) (lf 12953493673)) (node (lf 7315693605) (lf 107763280150566) (lf 7315693605) (lf 7315693605)) (lf 783720897659125804)) (node (node (lf 1261021641035644936) (lf 13422395464) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1441187619047702576) (lf 138001863475268) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16309182643) (lf 882796794349125670) (lf 16309182643) (lf 16309182643)) (lf 7379472327789397770256))) (node (node (node (lf 7305658333200028598407) (lf 10469605404) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 1130517865075179532) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436448785) (lf 9127772168) (lf 5436448785) (lf 5436448785)) (lf 3211559)) (node (node (lf 25840603766799) (lf 9371810772940340330536) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 85222084231188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056395) (lf 82473304375316) (lf 2056395) (lf 2056395)) (lf 3195253)) (node (node (lf 99516071190675) (lf 11677564974) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564843) (lf 90170356301860) (lf 1564843) (lf 1564843)) (node (lf 7986798631) (lf 11812126768) (lf 7986798631) (lf 7986798631)) (lf 900825483422752832)) (node (node (lf 103364630364300) (lf 16912449612) (lf 103364630364300) (lf 103364630364300)) (node (lf 97926681115941660810297348) (lf 1130533262130511942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13798700558169410289718) (lf 107760059088964) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 1134986279256506384)))) (node (node (node (node (lf 7158066364012550996100) (lf 92369177608216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 698140414741495816) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 138004682096728) (lf 1646665) (lf 1646665)) (lf 3162371)) (node (node (lf 110512261111943) (lf 810734799445983262) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538393350181) (lf 747682759824424974) (lf 33538393350181) (lf 33538393350181)) (node (lf 64327403610181) (lf 8707754990291166740488) (lf 64327403610181) (lf 64327403610181)) (lf 3375425)) (node (node (lf 26939175854093) (lf 95669054717996) (lf 26939175854093) (lf 26939175854093)) (node (lf 864788446912544912) (lf 1130534358420930582) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520556769360) (lf 10067181590) (lf 193520556769360) (lf 193520556769360)) (lf 774708755769425936)) (node (node (lf 7822230220957885309060) (lf 139650057355316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953559213) (lf 91269867929638) (lf 12953559213) (lf 12953559213)) (node (lf 1941613) (lf 852056) (lf 1941613) (lf 1941613)) (lf 17047249022))) (node (node (node (lf 10000375941) (lf 711654506655629340) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 137997836812296) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 138004682145902) (lf 57729259970569) (lf 57729259970569)) (lf 3260681)) (node (node (lf 1006739467) (lf 7896161313535881281566) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1071941932995690510) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1540295949653041174) (lf 130851279847436) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 3293511)) (node (node (lf 114910844559503) (lf 954857684640301100) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685058213) (lf 16846028880) (lf 12685058213) (lf 12685058213)) (node (lf 1892515) (lf 936831191771381782) (lf 1892515) (lf 1892515)) (lf 963857187447529502)) (node (node (lf 118208171532423) (lf 9371846814931498893376) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341879) (lf 1071953478740197424) (lf 8523341879) (lf 8523341879)) (node (lf 69826438324271) (lf 792723700276658212) (lf 69826438324271) (lf 69826438324271)) (lf 6420178585559972954128))) (node (node (node (lf 4764917767) (lf 7895990175650529263644) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241189) (lf 16845471756) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 675614716802023432) (lf 59928820162573) (lf 59928820162573)) (lf 3359007)) (node (node (lf 95117487743115) (lf 94569274638376) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155303) (lf 1130511268542185492) (lf 105015240155303) (lf 105015240155303)) (node (lf 53332287234073) (lf 130851414065166) (lf 53332287234073) (lf 53332287234073)) (lf 3228009)) (node (node (lf 14161207443) (lf 1008901980485500974) (lf 14161207443) (lf 14161207443)) (node (lf 1581225) (lf 882795697320525860) (lf 1581225) (lf 1581225)) (node (lf 15906676933) (lf 11140923430) (lf 15906676933) (lf 15906676933)) (lf 94568939356204)) (node (node (lf 10268893321) (lf 8265105225299742343240) (lf 10268893321) (lf 10268893321)) (node (lf 175926223011888) (lf 1130534361507938372) (lf 175926223011888) (lf 175926223011888)) (node (lf 68727329169461) (lf 91267250585638) (lf 68727329169461) (lf 68727329169461)) (lf 94567664025616))) (node (node (node (lf 40133315338247) (lf 117658213859356) (lf 40133315338247) (lf 40133315338247)) (node (lf 11342749833) (lf 137998105378828) (lf 11342749833) (lf 11342749833)) (node (lf 44535388905489) (lf 738665113464373256) (lf 44535388905489) (lf 44535388905489)) (lf 3326247)) (node (node (lf 81604190059559036492267526) (lf 109962437656616) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 1130493676490096662) (lf 26941189365777) (lf 26941189365777)) (node (lf 794701) (lf 107762072190996) (lf 794701) (lf 794701)) (lf 3162487)) (node (node (lf 117110136283283) (lf 8265096203806836424750) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 792724804284579878) (lf 1466523) (lf 1466523)) (node (lf 15503777959) (lf 13154189380) (lf 15503777959) (lf 15503777959)) (lf 13423108168)) (node (node (lf 157232243326990) (lf 123159530176596) (lf 157232243326990) (lf 157232243326990)) (node (lf 1026937276696404162) (lf 108862053990470) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2056427) (lf 108858631192646) (lf 2056427) (lf 2056427)) (lf 9298023783451228373008))))) (node (node (node (node (node (lf 548871) (lf 9664299024) (lf 548871) (lf 548871)) (node (lf 999886538786652302) (lf 138552827412566) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 138002668781648) (lf 1630279) (lf 1630279)) (node (lf 210015244632126) (lf 114356189331536) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 79790579942186610048679940) (lf 9372080982320913285148) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7181033515) (lf 85221547343884) (lf 7181033515) (lf 7181033515)) (node (lf 123159329702032) (lf 747672312719130632) (lf 123159329702032) (lf 123159329702032)) (lf 3178801)) (node (node (lf 96217938927759) (lf 116559507521576) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941055115281) (lf 882790749182656534) (lf 26941055115281) (lf 26941055115281)) (node (lf 696349) (lf 9933078548) (lf 696349) (lf 696349)) (lf 3219847)) (node (node (lf 117108257235077) (lf 138550143057966) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150015983770) (lf 1130512369261789222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 13282128667113555558440) (lf 114362497499206) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 622659))) (node (node (node (lf 4630585349) (lf 900803493190090776) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 747682759421771784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852103) (lf 129752774836328) (lf 48933703852103) (lf 48933703852103)) (lf 3285391)) (node (node (lf 110512261111941) (lf 1008893184392478750) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 1130511268139532302) (lf 59926403915789) (lf 59926403915789)) (node (lf 117112149942421) (lf 74774576037896) (lf 117112149942421) (lf 117112149942421)) (lf 3522881)) (node (node (lf 44531361882121) (lf 954857684640120876) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170899) (lf 11007123492) (lf 12148170899) (lf 12148170899)) (node (lf 843843) (lf 7305649325995941199894) (lf 843843) (lf 843843)) (lf 107212048007184)) (node (node (lf 30238650327059) (lf 116553870311478) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992669) (lf 1130511270421233712) (lf 12684992669) (lf 12684992669)) (node (lf 13429788191944845590604) (lf 15838576744) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 7379382255796850196496))) (node (node (node (lf 13221798021) (lf 7379454319987958022172) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1071941932593037320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 630578720528236552) (lf 114912455614661) (lf 114912455614661)) (lf 3162383)) (node (node (lf 13624270987) (lf 123155906297886) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 137998239711246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122060220809366) (lf 675618015336906766) (lf 122060220809366) (lf 122060220809366)) (lf 3490135)) (node (node (lf 792713258540826760) (lf 7896161321232462676012) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424633258023) (lf 15838961772) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 108862657576996) (lf 1876069) (lf 1876069)) (lf 900812295390167080)) (node (node (lf 963857191877664902) (lf 116561118134336) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953575583) (lf 891820488761327684) (lf 12953575583) (lf 12953575583)) (node (lf 1144045712696983726) (lf 90167873044516) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 7084306408210998558736))) (node (node (node (lf 13355786375) (lf 864776895462899740) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128485) (lf 792718755963994124) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449665551) (lf 107761266884616) (lf 7449665551) (lf 7449665551)) (lf 3178789)) (node (node (lf 95118293049477) (lf 95668786282536) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015105872015) (lf 137998642118676) (lf 105015105872015) (lf 105015105872015)) (node (lf 1827027) (lf 882783599270068238) (lf 1827027) (lf 1827027)) (lf 3244397)) (node (node (lf 29139004497941) (lf 105564793733166) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371881738282) (lf 137999715860516) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7449944167) (lf 108863462883376) (lf 7449944167) (lf 7449944167)) (lf 900815593925050414)) (node (node (lf 1269907) (lf 9372081006510169096264) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 936857584546742342) (lf 1630403) (lf 1630403)) (node (lf 13724904574675183108148) (lf 96764942811184) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 7895990169053459496976)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 139654889193596) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 1130534362313244752) (lf 118210990497927) (lf 118210990497927)) (lf 17114833121)) (node (node (lf 79791760605869320014209030) (lf 7822176178857304195102) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452171) (lf 698139315632504846) (lf 11745452171) (lf 11745452171)) (node (lf 123159329702032) (lf 7674728314962298044424) (lf 123159329702032) (lf 123159329702032)) (lf 3391797)) (node (node (lf 711647915559436422) (lf 138549740404776) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318524526761) (lf 936833944711200790) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101321431) (lf 936830092259754004) (lf 15101321431) (lf 15101321431)) (lf 3408255)) (node (node (lf 117110136348821) (lf 1135006070465806388) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575901) (lf 137999850078246) (lf 4362575901) (lf 4362575901)) (node (lf 7449960491) (lf 130855172161606) (lf 7449960491) (lf 7449960491)) (lf 15033172003))) (node (node (node (lf 2483200005) (lf 7896161310237346398232) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 882790748243132424) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 16845275240) (lf 48933166964745) (lf 48933166964745)) (lf 3449251)) (node (node (lf 110512261243017) (lf 105563719991326) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 1130517865209397262) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295793812) (lf 78074720927756) (lf 14295793812) (lf 14295793812)) (lf 3227973)) (node (node (lf 10035389090457605750796) (lf 8265006130714777223212) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412517) (lf 11812429872) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925349) (lf 7231871356900223533078) (lf 1925349) (lf 1925349)) (lf 783715955829489692)) (node (node (lf 84023517546404981246148614) (lf 139646433067062) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 1130517867491098672) (lf 1564735) (lf 1564735)) (node (lf 138554371817700) (lf 15838658668) (lf 138554371817700) (lf 138554371817700)) (lf 6346382602065745772560))) (node (node (node (lf 1543577607) (lf 774704902915325980) (lf 1543577607) (lf 1543577607)) (node (lf 1035923583082487970) (lf 85221278924808) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 114362699792580) (lf 78074452492296) (lf 114362699792580) (lf 114362699792580)) (lf 3522833)) (node (node (lf 24740957921293) (lf 139648580960286) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060943) (lf 738675560972320788) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106603593) (lf 96766553096206) (lf 48934106603593) (lf 48934106603593)) (lf 3318163)) (node (node (lf 936845489248239752) (lf 117659287601196) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437260579116744491030) (lf 2056308) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7047258149) (lf 130852890460196) (lf 7047258149) (lf 7047258149)) (lf 11274838056)) (node (node (lf 48929945346069) (lf 9371954901322555981888) (lf 48929945346069) (lf 48929945346069)) (node (lf 1144019871287591070) (lf 107762542116932) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144045712696983726) (lf 792724799788285990) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 109961632350236) (lf 11208417415) (lf 11208417415)) (node (lf 11342766245) (lf 891797947766325260) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 9127657480) (lf 1712209) (lf 1712209)) (lf 3309861)) (node (node (lf 774704907278172292) (lf 864783492532666408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781442908838841073806) (lf 1130534358286712852) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728715) (lf 1071934784022446094) (lf 1728715) (lf 1728715)) (lf 3482023)) (node (node (lf 83418980840614172431630340) (lf 109962840309806) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548443) (lf 1130533259848810532) (lf 1548443) (lf 1548443)) (node (lf 7449927751) (lf 129754184122416) (lf 7449927751) (lf 7449927751)) (lf 11677319203)) (node (node (lf 103914386137229) (lf 1144030862041055308) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 108862053875782) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826975162423) (lf 107759119564868) (lf 69826975162423) (lf 69826975162423)) (lf 7822230214356251344912)))) (node (node (node (node (lf 1597575) (lf 85772107743256) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 1130481580922486792) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 16845176920) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2072769)) (node (node (lf 110510650499207) (lf 774706002426953758) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131685) (lf 16845488142) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 7674737322161552801800) (lf 14430134419) (lf 14430134419)) (lf 3391803)) (node (node (lf 783713206178758790) (lf 783720898263105580) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318390276241) (lf 137998776467478) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967038111) (lf 108861718052886) (lf 14967038111) (lf 14967038111)) (lf 3539327)) (node (node (lf 7822230220957885309074) (lf 9298122882434240004148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094009373) (lf 1130533259983028262) (lf 4094009373) (lf 4094009373)) (node (lf 16040943819) (lf 129756331606096) (lf 16040943819) (lf 16040943819)) (lf 16912769148))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 936833943771676680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 1130534364192292972) (lf 44535120437257) (lf 44535120437257)) (lf 3178761)) (node (node (lf 7379454317793297612932) (lf 10603823134) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 137998239596558) (lf 130304007577765) (lf 130304007577765)) (node (lf 65426915254295) (lf 108861046964236) (lf 65426915254295) (lf 65426915254295)) (lf 3162439)) (node (node (lf 114908697059469) (lf 7896107278036934131756) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716799950764785684) (lf 13288824902) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1925351) (lf 792716005708529686) (lf 1925351) (lf 1925351)) (lf 963856087935901724)) (node (node (lf 118208171548823) (lf 15033172022) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523358271) (lf 138000521297968) (lf 8523358271) (lf 8523358271)) (node (lf 138554371768492) (lf 747687704002871332) (lf 138554371768492) (lf 138554371768492)) (lf 85771570872336))) (node (node (node (lf 2617368583) (lf 9297933718055750565916) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 698139315498287116) (lf 1384489) (lf 1384489)) (node (lf 128656485138570) (lf 7674512142180183867400) (lf 128656485138570) (lf 128656485138570)) (lf 3277079)) (node (node (lf 80999653353768227677749252) (lf 7379472340983537303592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049777679) (lf 792718756500865044) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287332425) (lf 9530179598) (lf 53332287332425) (lf 53332287332425)) (lf 3195235)) (node (node (lf 12013707411) (lf 138550008840236) (lf 12013707411) (lf 12013707411)) (node (lf 1581237) (lf 1130494776941264932) (lf 1581237) (lf 1581237)) (node (lf 7852564549) (lf 108862791794726) (lf 7852564549) (lf 7852564549)) (lf 878297596391964716)) (node (node (lf 1261056275853246472) (lf 7896161336625625464904) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028284) (lf 1062957274601717828) (lf 175926223028284) (lf 175926223028284)) (node (lf 137455262646450) (lf 91266445148198) (lf 137455262646450) (lf 137455262646450)) (lf 774698305845559312))) (node (node (node (lf 1122313) (lf 1134992876326453276) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 85221547114508) (lf 11342766217) (lf 11342766217)) (node (lf 6510223433) (lf 6493992579054663139336) (lf 6510223433) (lf 6510223433)) (lf 3227943)) (node (node (lf 2080514063) (lf 900812289551695912) (lf 2080514063) (lf 2080514063)) (node (lf 1450033) (lf 10403102742) (lf 1450033) (lf 1450033)) (node (lf 1663131) (lf 7674521155976508391444) (lf 1663131) (lf 1663131)) (lf 3277173)) (node (node (lf 117108257235091) (lf 1135002771931103278) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564827) (lf 137999716089892) (lf 1564827) (lf 1564827)) (node (lf 6912794663) (lf 108864805060676) (lf 6912794663) (lf 6912794663)) (lf 13087801408)) (node (node (lf 846763051944411276) (lf 17046683724) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115943859833552900) (lf 1071965573368102982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2072827) (lf 1062957271447568452) (lf 2072827) (lf 2072827)) (lf 7822284257551779889168)))) (node (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 10402988040) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 10402824280) (lf 44535120453701) (lf 44535120453701)) (lf 3187075)) (node (node (lf 84122371432581) (lf 7822230222052832739358) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 1130494775464869902) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 936823495189987336) (lf 48933972254741) (lf 48933972254741)) (lf 3408193)) (node (node (lf 26939175854089) (lf 810742496027377708) (lf 26939175854089) (lf 26939175854089)) (node (lf 864788446912512144) (lf 85222218432534) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101321425) (lf 129752439291926) (lf 15101321425) (lf 15101321425)) (lf 774698305241579536)) (node (node (lf 1237015) (lf 9372080995515052818484) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 137999850307622) (lf 12953559197) (lf 12953559197)) (node (lf 68726792478797) (lf 15838576728) (lf 68726792478797) (lf 68726792478797)) (lf 5756068777307456864272))) (node (node (node (lf 11074117765) (lf 711654508132024348) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199943) (lf 85221278810120) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333810761) (lf 130852286546030) (lf 57730333810761) (lf 57730333810761)) (lf 3293449)) (node (node (lf 1197980591564357643) (lf 116558836432926) (lf 1197980591564357643) (lf 1197980591564357643)) (node (lf 8707709976289488486564) (lf 1130534357884059662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118211661586583) (lf 9396207628) (lf 118211661586583) (lf 118211661586583)) (lf 3359055)) (node (node (lf 97316510998665) (lf 1008900880974053420) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058197) (lf 1269848) (lf 12685058197) (lf 12685058197)) (node (lf 1990891) (lf 82471291781142) (lf 1990891) (lf 1990891)) (lf 774711505823563816)) (node (node (lf 711652314142883974) (lf 954868679756578880) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228243487) (lf 1130534360165761072) (lf 4228243487) (lf 4228243487)) (node (lf 8523735087) (lf 792723701350400036) (lf 8523735087) (lf 8523735087)) (lf 7379409277394614468624))) (node (node (node (lf 4765048839) (lf 95667980976156) (lf 4765048839) (lf 4765048839)) (node (lf 26940786663433) (lf 738675560435449868) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 8707538817509052563464) (lf 59928551661581) (lf 59928551661581)) (lf 3408159)) (node (node (lf 95118293049483) (lf 7084333443002902364200) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524477583) (lf 891797948303196180) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691792317210438565960) (lf 9530425358) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260777)) (node (node (lf 7748434236364146507923) (lf 11677384750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581209) (lf 1130511269615927332) (lf 1581209) (lf 1581209)) (node (lf 15906676901) (lf 129753513033766) (lf 15906676901) (lf 15906676901)) (lf 107213927055404)) (node (node (lf 10268876937) (lf 123158724870216) (lf 10268876937) (lf 10268876937)) (node (lf 1581233) (lf 107762542346308) (lf 1581233) (lf 1581233)) (node (lf 64328208916533) (lf 882802289893998640) (lf 64328208916533) (lf 64328208916533)) (lf 7084333429808762830864))) (node (node (node (lf 13745036271621) (lf 9298122869240100470812) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879653513) (lf 1062934733606715404) (lf 11879653513) (lf 11879653513)) (node (lf 53331750395921) (lf 6494001586253917896712) (lf 53331750395921) (lf 53331750395921)) (lf 3375405)) (node (node (lf 87420906365067) (lf 9298059825442386935848) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622121) (lf 747682760361295894) (lf 35737416622121) (lf 35737416622121)) (node (lf 1024097) (lf 9932832788) (lf 1024097) (lf 1024097)) (lf 3252619)) (node (node (lf 86321931657349) (lf 116559910174766) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056371) (lf 1130500274633703462) (lf 2056371) (lf 2056371)) (node (lf 130857387475110) (lf 129755526299716) (lf 130857387475110) (lf 130857387475110)) (lf 13423370312)) (node (node (lf 157234323775510) (lf 138552693194836) (lf 157234323775510) (lf 157234323775510)) (node (lf 954873085387358340) (lf 138001997807686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2072701) (lf 1062958370959065158) (lf 2072701) (lf 2072701)) (lf 900799095412162576))))))
set_option maxRecDepth 524288 in
private def p27353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ea789c6bd1e1f3c3c2c04f11857203aa787c6cf0dc13c3675386d89e170b341224ead87c2155c24e83f489970f9c2248eac8993132427384ca9cd301cc7344f098922131a783c49f07e93bf61a68efc8dc71a6c37185829e0b15cc25c840a9e073bac0298f018dc2023431fc6cf0c7d3bfe01a81331db53bf610886789df7003c00581be9df3002c0e046798ada016c123441387ce104a32bc6790dda195a77bc06d082d3bd628785208da301cc3684ef3836e145c2634ef1830612b20e3c39107160e3449141c3838e00540e14eef842e00fc11845b782aa064a2dac5b70a5e16d2776c1f102aa1a9a775c56b0b0d3ba614282d89dcf129c27c420b86de0da4289820a84ab0f2412a4ee582aa0702771c5f90229388671082d890e7034c43943558d361b8a112c20f00560a9c112420983ca0f1c1aa82091dc305540cc462d8b0e083c153802b0c593b7e06081109dbb03040864edb818203aa715c1e51c5613e276cc17b07b506761e2819c8e070d4c38886938e061a4a76bc3e50ac23a340bd840483eb078c0fa4ed58a261482769c0c101d13b460f481e301d11bd638386f49d9f03040874ecd84360a2c00e4ecb87c6017c2054ec98cda1bde37686f69d8f0dbc1c082bc9d8b08642bd85449d87172c31b4ec1811619a63348ebf8e0e18e275ec6dd0d171bfc3454ebb8b0a3ae61228eb78b961b62343c7050d0d3ad604586b70e0a18da759c0150032043a758c443085228d2757c28905d53ab601d84029d570d9c34e870d0d293aa61d983d487e70f841f94ea78e0a1ada752cea51d4e357412c8d4a9d4f099c1308d429d4b35146b6825d1aa53a8e10782249d430bac2e44e9f87c2153421a83f29d3b19143354e9b8a9a10e42c34caf995e04a408e8cd4995f32bc0918cb89d3305540ca40f18c020f341e4811481db03b400680f09d2f0eec0d081fe9d2b0efc07d82008c4f0ecc313460183ca08220cec28906220bc20cbc5f70c0102ee0cb800f033902e605d800b01713a4e03180b88c4701141ff46218012188c31045978b2e115a748c0c301d5196638186589cf3001c0008e789cfb0f2c03c463d9cea18f273dc54f044939ae10c827304a5390e2b385888d9b001c0008e7a8ce301140cc462787220f62305c7050db1106e31386cd09c101f614a831c80f705540e240798bf2182a002c079024a01ec03e805100a6013402580050002334c6b38d5705be086412a824d0a5a14dc2b2826d1b16351c2a785870db6188c3348225052a0a9c2d98d8c80f30494093807b00f201f408c8051009a012c1f38e911ab233346a98e430222003420d8d55088e39cc29684008837012c6ad8d5d07ce04643388d610af2106c73e85691ac5390e7488051024e35640268ccd1ab604946a9807b00f201f408c82e31ac219c47358447091119c60258d5d0ace0f9c08c8e7d083614b429b8d631c86117c3388d5f1a860adc2d94e7d9aba15342588e7c9d230494093804d009639547488d6905be3352748c04b1caa15f40928051009a3a4473584471ce53a4602582190afa094c72a807b00fa013474882e105be09b466e8cd90ce2332a748c57d07ce049403d807900fa0464026804b199e0ba420d8d711ada12c42a685671ad639f673e85869d1f146c2454e8d87ca085c023801c9d17126c27046f99d0e161a329c7070ca51bae38286ea8c5318a437c4e89957e2af427c4e879d021b6a742c561008e1002741c6cf0d653a0638386689cff12c42704e7d8dbe189c24586cd0a36138a728c157070d19c62b3854d000a0004728858701a618b6371822505bb18b433840c983d2032216dc2dd05b60e1a73dc54d0b0e38fc1fa4e7989c239141fa4e7781a2034c42a4e758dda1b3220ac3e7082939ce1f384169ce315e4737c57d05d939a61f38e689c4738f4550466388d618c433146c19c461b02736c5910b89390e2b48e429cd733446b282df1aa939a62be84169ccf086412a4e6582b606fa731c155037d3986144830f05e1397e1d381f29cbb06340bd801c9cb705dc0c3801c9cb30f9c20d4e5787ce15f420d4e55843215f412a4e538d5e191637f86449ca3159c7214e4b83c6392a35fc70d0d7d393e35886558dda1952373c6ff0dcd393638386ac8da315f412946c7800e00042a985a907e61b9c37f86ae8c6318c436046818e121a02362c6d10d8d18be31786c49c77078c71d4e4b873e07d2724c6b30d9e19ba723c39d1c5d391635687070d95390e00380010a9a0fcc720c5871c7f1ab438386da9c7b07940f4810e9c770eac0fa4e3985120bb271bc5390a7e171271ac52d0a5e1712719c37b05e938c610d821d070d38be14482c28cb7018405a800d021d1936384865a8c6718cc3264e2d8216082a715c15d04111a3e384868e9c530fa41f584f89c4f0a241d083869c4b0e8c0c083da8dab03ec3df46a783ea07c41d181988b9b199c2e5c7050ce504562e585370b99044e0898013022918d631a86a68c3f187c36a852a9c4338843034e238dde1c4a710c7130d0b1bbc34246838e1a1a0a70fc155003938760f2820a9c3712442564e198d3a1976386865c8ccb1c5436886648e171c343854e1787420afa70ac52b0db21c1436a4e1387b23846385870d0d390f761d381f483e7078c0c181f287b7078c0f9436587ba0d941ed4e0f876a07fa706c3b107b5) (q (ReplayFast.packedGroup 6 0x2da807c2611f4a3adc74d500d8afa3de2805c4e70a41402624f83f4a00f15b47f25005896a109c20550038ab63a8c72483f4a0031be435e4fff8ac208da3dfc8030f4e068c3df4ffd86ea0b0a7fdc03b089a02d27fcc56104693fde15a82349feb073c7f9cf53096a106e20d86ba9ec7054c05e80291ec53fc603181dd01613d8e1f18f631ea53fbe01c82309fdb153c37c4feb80620f840a980091e753fa674086db0b053f9e74082269fcb00cc2a785850db63a047518fe3852a3bfa7f0c54f0b0d3e362b68f8c9fbf15b413182449fbb189434883529fb701441318f549fb33f547ebc01903893f562bb805f0b963cbc1224fd385d23dfe2bd8e669e0705547bf8ee49a5b0ba47814d299a5212d46964fd18db6393423a8e9e9ea701747a94fcf8ba23ab42fa86970d610a4614885449f9b057c00e4dc38a6e16ba693cdc31a4d394e2a980bd005a0a8c06c8e5307e53ece1308fb29f97116474f4fc9865a0d8a7e3c3df063d3d467a88cca9f3f3c642598f9e9f8b15247894fc386da07d27e0c5490b013d467a88ccb00ce35242328e590af2353a356c6ad0d353efe2bc8e58835f0d3425b81ae9f1b3e347c44fb39f663e227dece4d1f771b6c2c44fb9879a146470e4fb78db23baa7dac6e10b113ece2e5858a9f63393436d8e9a82fb05f40af4faf8a96161a7bbc02d1eed3eb62ab83f49f5706942054fa9903623ec0d1888c9f4f15347164fa5859609127d1c39f07b53e861e382049b8f3c342c44d2d8972371a694cd29096634b27cfc6bb1cea138a7cec32702bd3e6e27485209f3309d40328f049b8712d425b8dc28c87190c3574f97895a0ffa2c5c6d90b13162c29185889f2b144c1034f938db216027a8cf511a913e4603384149f1f2d845b184f89f1b3adc7c34f8b9f0e153401886db1c9a0fd27c4c057059615b41224f878a9a16127c0c57908313dde22d8e9e9ea3118c6a34f458aba100278ec0db00393c562898e1c9e1f0e8c0fa4e4188b600b42a68e411d3d3c161708f038af60942776c5490b05002632a80089daf15f420c4ebb80de3e1a73dc4311e05390e0f18eec8d4f078c3534e2d8ada3aea384c56d1c851c162b68f0e8e03011c76b46ff80d63e0233cc0610cf11bc62168f448ddf01347a846ed80a23c72367c05f1e291b0e1f18f048d7b083c73d4223841e088a114c20f0451089e107822687e30f841f843f787c20fda120c2110481102e1f1840a848b084412242438422090a354c3c91c591a6e21c8f768c9f1aa4327462b8d3618aa320c69b0c811a6636786bc817f1bbc05f464b8dde192a312c7090c491a5e37687008c871bfc361461d8e0a18722e9c6f10ba50d9e34c83668c4b1a5c1b340bf8c8602fa004c6250011187630e80088c5718ac0044f1f80be3c7a36bc42f0dad3bde1f38ef684ab086412a42258aaa08922cbc3e90b2d188e1f2862287bb078c1ee415f83ce057a2ebc5fb0bad0a4e10d829284a30864128424f8432093a22bc3e908ad07c60f181f083ef078c0fb4239842e08e211bc217046d08ce10b8232846b085c11a424d843209321ffc3e507fd10161f284048b3717f42cd441987ce1062195c21d065512661f584988463085c118420783ca081a106c1e5041908160f2820488030f9420043fd87ca0ff272ac0731ca93a161f28e849f0f08640e1810704993e1624884c29d2709d409c8e929f0706c400e4f8184ea04e405a4f7f81fe007271fc4391c7d3df60ee827f1d25091e2b682111ed2091a7bdc54d0d663dda163c065043209d416f825085830b041b682c69ef31124739467984fe04e4058465780ce39620d7c05b042206bc32b86789e0f10e47834f7780623c1a75dc2611d753dd60338f738af239ca35bc5910b5d182e2b586b70c163baa7b8c55d1e653dbe13b8f6d80ca094e10c857b04a53ae62bd85c48d6f0f8c35b840b09620712721c2610422390c1668eb89e1f09842c44ebb84220b3475d46b39e1e1aca7b5c54b0b0139f628a8e7c9c7f00c474d8e3f1e0d3da675b85869ecf02c47b2c00d02213d8e31086b89e0f0f842a68f069ec309cc3684f5f80a2161c3868f549ea70f8c7a94f5d80e6395a1fac3e107e93d6e10882469eb30b247944f578236022a7aac02303a602327a9c4b508153c2e1088f0a9ea315b478e4f4f818613e27a6c06d1cb13d2e2a68f498ace16127a3c12501153d162a58eea9e87164c27c43558c820d542c2470d86aa19020d7c153039e06ba383c1df0e19105e1f38067082d1b9638386e49e83155c25285e68c8f1c143234f3f8546154c22f8f309e7b19cc186470d806e02da34ac70d0d2a0d9a79dc153039e127c018816e9e73074c25084e09e3b084412f8f1c9e6f14fc2e446d184321b4279ac1d9016d1a1e31485e688070f9420146738d0e19ca799c3e500821002356c6ad093e1c1c36584e49e6316342d4453d8a7614f400e4f2f8592044278ac3e3069a3c1478f8f150d791b5e0298f188a571c1c36b852a9e5b086412946298c521aca37ec7050df93cae75f80889e53030409a8110812316442d9408f811e00040484f2787c2009c1fa4f258b22172203dc1db00f53c8e14883869d7f3afc3564f21804e3ab278fc2110aee091a78ec2cb04893c6e16481169e330f8c2b984b308153c5e36c85848dc70f3428c86008cfb1b8c33e4f158d9e) (ReplayFast.packedGroup 6 0x79c0f490db043200741f2873aa1bf1d5c0f481e515060b3c08b8a52a1ab437c86a8a7ea1bf0a7c1518b6ca1b7436c16782cb1731436e27b84ed09e62a745dcc2cd1d1128ae0f481e5022d1d7e1b7838105862ee43af8a668e5b0dbc1c082c30e5a2ee453386410ebf2d6415381e703d2436c22e845f175a2e941f2801d043214d45be8401089a28ac140825b0e7d19065338bb906de0e0416181e703c607a410b8e8d15da00745d2825707ce117c2a9802d17521d7c39a80cf0e4e43943bd83f3015a1ad4515864121bd43962118bb49d432e041658aa495db079c0f490e48e5b2bb41b7838105861cb40f381e90ec60a841518a5f042e3a3400e8533046a095c75090310f113a8615183e714de07a40f382a114be3a345358a631d42017c2bb8c091422009c21290249d43150429d838106ee3a82812c1e903ca045c71e82c902324092873cec30115439611a82170a6600723b1c36f07020b0c0f381e90ec6438e3b2801ca1c30ed41eb50db83ce07a43ae875f003940c6818845d08b229aa818ca7308be2f2a39dc1e50ebe1cec07d8aa508be294a78dcf1b04ce09845aa4f1b96d209645c84c09827638f2576c1e703d229fc576801d042e2db414f836f07020b0c3b14aed86de0e04161872d172a29fc0f481e507ca0f9c5eb8bf3005a15dc02f8aed16da0a7c2ad82591d4630243334aed8a6608d411c8aed184d30262e58fa5048a3c6c55c4aed84ae2e541f38bf307ca2f5c01684230a9a2bb46048e832061302602f857703d2079433d86e11f12091480f8ab90592302461cc13b02192bb61f28bd707ce2fcc2118257172a017c0168a43024a0d040458aed187218e47268fac8e5b079c0f48219003a0f941f3853321b629fc5eb8bf3005a1cb45b6823504ae09c45218c27024a10f4029856b20ad1cb61f28bd7005a078c14f875f0e5a03443adcc270e420f9c5f983e517ae108c13386bd0eb61d0433780ad0c7e290c86fc0530115436e86d90d6a1bb099c80050db85421d9286cc2671fd21af286bc53321ae0a8c3b250d794be09bc11a475783ce07a43ab8753003943561508a5ea1a7046471e50d183d2079c7468a6b0072010c5088a57087a433e7c584a5150d43360f481e5011e06ac08c810f14a5106e259841b1e31432e2ae84a88437086c10c82eaa193031c06084f906e207d26e4ce3b007a1c520dec1bb037a00722d1c28f05e116862d185a11b91430614280f92181431e28b81b7040d431628b81b70c01430617e83c10b7e388270ac4ef09d2131a6e4ce150b0936e61c682fb218131ee63d8dc904c636e2179c06d09990bbe179837505dd430e0c181f0a1830a1415550bf830612aa0c0c1810e2b0eac1ed46059c221812141c2830e2942f6178827305e9080e1e185f1040542ee1e18606a173157c11a50b780de398a101c1ad0c12199410146958d2a19fc15450b580de0932859c3ab03e542c61db8604a15f1b1425e50ad880e130a855c0e301ba0072854c1890959429e1ee83db007a037c0b9801ca0f70e9c83d50a58a221482851c49302bd374612d8dd0a1430af484fc55f046d427624884c4a137039471d509981ca07da839c53120e5425e0388e62a0ff0f2483f50958cca0802849c5bf0c0d42268448468a123181c360846ca11f0d0c1bd82bea11b1244254508b86ea0afa844c6c10c11421e0c783daa10b16fc42f50838b4a220a840c5f10c0941fe0838f148e2b08ec17646c58d8a1c5283ec45709f141ee07281f4a0f30af414685aea0ef12a483ac0451e8941ce29f85ae9e3f010c118436780e210521a4c55b20310d1624f84e51cea00c43589008853b07647724297807208d20d5c04d023e021a05fc20f07c618e431b8e810b963a9c7518f1f08160a7414b8349068a06ac1b380bf0c41387e0348e1ea0e315dc122506fa0320494760415782ae0caa836c63f0dc23eba7e9c06b1fa541ae2a780250c7218dc74085cb0d7a089c7ef8393050a0b62342c025024a3b048294005811a001404742d98ada01447ef8f5b06460ee416c868506cd41a6045863f0dc23baa833c06d1ee541960118f551d7e3c1a7d6c4a51f5934b60358d2c85ab15b42c342d18a9e00942b6804d0c7218dc74085cb0d7a089c3778fdf1eb60c8c1c982d105aa418e34a867f05553cde29c8f36a0c3008c21d9008a0831584820505f84ca156419980870cd2089a82ec5171c39416e0378f2ca0b301041ff5057811618fc3708f86a0ab153c77544c189823962829c54f203141462b080470809165e0618596a09f3ed4047504d81163ed631f8fb4a09715ac21880252093153c81e45998b320a4a823c02701191be62a785670df240627a4c54f1e910d561aa8f57804201347ab504582aa0d040cc504384de1b42820c047080540fe0108567024e40f61aa808aa0770b7c794503587be40d281cc2d71fbd40de2238f32a06b09cc19050338a9a40c61fa850307e540be14f830c9e1715c4785502d868208da815c5710dd9409e2b880210236409a801c49f200540a62b88244a04f0b5c812c08b1cd73b0c12242b3856639ac296823720470ce416d824c85670acc19e8230a04315f412842ad855a0e1a80fc4290b09407622d88f6a037018409980c11fa94066015829f1d453af61868ebd0b11405e2968e72a02b0e8471750138366057a808c06303ba))) (q (q (ReplayFast.packedGroup 6 0x79400281cb03a21cc2024c049165d2ae661f857b1741292e029840a8093292c1358fb5149609ac7de826b004e0fb434d8ead150e0494045804900a22e72024ca87024a022c029800503a2072c0f381e904322b8c1378b6d15be012455c4b6d83ca2db2571c1e5024a001404581cb03a2014c5718b6da16e2c7a571c6d115bd292e2a68a11005a292c52785690d65292e7568a4a95730f9c00e4a7f84ba2d623ebc1e703c613cc25481948f5f14dc2d947638a9a153c5d2804716b11cb62b485868d1b41b4045453d83ce07a429e456f8ade2ea2316cba908c22eb22b7cbad08c62a82066c0cd165d0fde094845b0fad03360668b4686ab013c0e68086819b15bc1b78381058613cc1fb80cd06aa0a8c346803b006e12ac39680a30ec61d6c5e7862d179640c409487d68c5b112c5e9862d178d1d8e151845f127a1f5c3d7811d02522a3c6048ae28e5b13cc01d803709560d54151876308be24f43d78ae50e5a3dcc56f47af893e2cfa3b1c03b166518b62aa82670ad610b4316472d884224d2346c0cd143d1a2659b842316850d5600f8a11007600e401b8a6b21aa297c52b8a7b04ce1af43378e831e0e29da06bc4231dd5033652d83f70ade007c1b7838105860494066868900a6035c0b18ab514560b241748b9104be15dc12290250cea10947408bd3044a1a320b1c0530a9209ac218906881af014c1f181250546007c05e83550e5a2f4c023804516d22ba41078265044a199c335866f0c3a191431f80d702c6021a396c125084a19021aac54904d610c42b583548d13007c396812505462fbc13587630cea1a2418682c914562aa47c48f7f17091d8e2a484f703ce13b427981e91c9a3a041128f8f1d1a2f1c3afc45f087a0fca396c2a303d207942bc8e73083a111c3af87af022e0ba43b18bd3170209ac39647af85462a943b1c45f12811d7e092864117a609ac38fcfb51ead033609282a300ee15bc00f836f07020b0c38f845d20623014023826b1a92083c82986670cd619bc345863f061a0b245158149155a013406681aa8e3f0494151807706de0e04161871e8e5b01442b690248e3f053c3eb40cd803e078c3eb87af0e3e117481880cd008a18740b18ae28dd307a40f282e9022d190622f8e5287ef19041fb826b16851b1e3748e8307e51a360238b6887ef19042b7868d07ee0fb43af875a87ef1a3450882a306de0e04161856f1696007c0f18a2f0aa63cfc22f86e9109e3a0c28383f68d1b0dbc1c082c30ade0ddc39682f1007600e486a868d027640c44a0468d83d207941c083770e5a043c178464187020ddc39682f1059215bc1b782c303d20794320868d003e1b1c3b18a11007600e453590d514be154c1868ea3122f3a04344476385460c3434486e51d023cfc112875b8eb6011c01d8a228eb728bc01c8b5c8d8f2a0c52382a300762f6c22f88d901421f5a320c38106ee1cb417682f1059215bc00f864121aa1d6c2aa8ea30cd61a2c186838106ee434c178464187020ddc39682ed05e215bc0f481e50c821a3608c810e8c83010c0f481e71d1a0b2400f81e50d8e1d8c320891705460c34344868d0dca18fc79f808715b6072c0e68a439df62c1a48bca6b084a290a320c1e903ce3a34320808a8ec70b245418bdb054630ac21e8ebc8d8f07a40f38e8d0ec61b1c04786418c7218ec726868b061a0a8c5358a570aa61902363c04f03d2079c74681e50396245c0df858d14b22c1c151845f0d8d245e029904317ed1d8e029841d1486245c3b18bf6948710743b18a6e922f0a8c18686890dca3cfc5e387638afa3bda3adc01f09ee13b427990d514be2dc4092875b061a1a2434686e50c7e3cfc5ae8045159e1db40028087083a014c3b1476d83ce07940e581cd0e6306fc57d472d8e5a1cc459347639dee3e3a3adc5650afa2d845b480530a9210c481e47318e621d6c132875f84ce28fa3adc75b0e5a2d2c86a82250cd61a2c3ab81e903ca045c54a475b8e6215bc3968b4b21aa284452f8555003e09947518e810db629ec2b38585088a29da398c73114b51cee0f481e518711cc62b7803b06de0e04161872d1696163486a81e903ca1cc439d8555044a19ac373868b1e7e16a4818875718722a923abc2cf023a0c3239dc03b03d207945ae845f122e236416780a1021a2a62398c03b0e621d6c5ae47318076099c3ab845f17a51cb65a581e903ce3a342b7804300720dbc1c082c30e621cec5358a1114ae154c3968a6304a2159453d826b21a11cb612f872c8e770a8c39d875b88be1d5e48b84ed06ee01e42df89448e770a8c5178bd304d62372398c043007207a40f38e8d003e095c116873105461cec517812504de2e04166857100a20c3433982448e770a8c0f1845f0aa63cfc427891f0dd23a0c1f983f702da286421e8ae88e63095c53d856721a11cb6166857100a2091433a8e4d0c83418453b456f86de0e0416181e706ee07a4396873b042e087c7468aed0c8200743b1856f0546435c5418a6305da0b343b9456f87ce0e040f1837714fe30d45eb8bf30ade0bb45ca82cd0eda0354398456f8ade00b412b82711486309c092842500a6415a39dc72d06de0e0416181e706ee07a43af90d50e760bb410c90e28e7743540f381e903ca1d5c86f873b186a2db416682cf00562e5455c8219021a007408c875a8e771d5c0f481e5022e) (ReplayFast.packedGroup 6 0x68c588471d956a1c9c602471ba05e2cba339c67316fa09ac5c8467384be098c5da416f8092245c18640cd859a3cf47854009801205ba053c5791e4902860028b2f14b604740928a9500c2287a002c0a1000a0fdc5978a5b023a19ca050c0cd000a0fdc39f872b014202b40538b2f0702079c1b781e90e36007410b82bd0f5a1c7238dc3f7000a0284066873f0e5602b420e8257165e0e041b781e30e36296c13e82bd0eae03543904757964e2ccc3a8c0330ab61f2c1a4467398122a52050c0cd000a19cc1fb873f0e560284244467383ce07a4339874b8a6614d400e467383d2079c3a5801d0a82033433985b28e772dc42338a988ce7296c0f481e70e9600741f3853d019a00141fb873f0e56095c597838106de0ddc14a82bd04e21d443398bc70faa0bb45ed873b17291d461c083770ea20f9c5f7838106ee0bb4615873b08ce2ad2339c3e707020ddc47182ed0e76436c3b48423170a2aa45fb8f890ce61d5a471c53d0fab0e041bb875198120bac792474b819a0e041b782170a8639ba39fc55d00761134200472b87ee0014597838106de1d4410b8219057a3c6c39f872b053e302410c8a6306ee086c52982cb0e851cae0f1872b042e297c06a874a8ea300143a88037003e2d0c59787d514b62ccc56580490cde3a0c7838b3e8fab00e4593475196862cbc0f481e7003a1d44130853d1e5a2caa391c68916650fde002872304ee0fda3e5ce4907e51dee7f6804887ef1c8c12983f68e4f118c5f743f7800a1c8c13b8b3b000a1c8c10c81e703d20fdc01c801d07ce1c9a1fbcb2f000a1c8c3e582190f6603341c0836f057a1dec01b87d50afa408416488e302522bb41fb80a31ce52bb65e98b5d15da394c48b804891c729ec535843511c52bb65e9826716b91f567dd87d508b60fdc0518935083e10d45f747d59efe2f1a3bdc1e703d21dec00e47cb852a2bb43ea87ca95db00e45764a7394f60a7c5b447d58faa1b4439748e394be29ec5418a5704ce159c86747d5880e3eec14f846116e11f2e539829f1a911d363a68a6a8e4f2cec59b846116951c8e3918727184d1eb68298a5a8e4f1c8c3ea80050e4e2cdc3a0c44920cd1c9e597800516761c9c1b78381057a1f547de8a5b16662d0c21a87ca8e5f13dc27684f314de0a7c7c7472386de0e0439382bd1676001459780cd0e461cbc78d8753053e1dac024866f1d061d047bb8ea08e8304a42ae803b0f661c743a080ad08011dae55a82cb17211d4e5aa82cb15311cbe391837707020bac1b78727057a078c3d687530e5e03543b547ff96aa3c6c7c48b688f5b2cec597872302520ddc1c082eb0faa0dbc39382bd000a079c0f487b30f5a3ef400e8f1b0ffe0a7c5ae843516d11ffe3e880a111a51ece0f381e907ca00ec00e47ad96762cbc391812906ee0e0417587d506de1c9c15e800503ce078c0f48fbd003a3c6c3d687b301422382391c37707020bac3ea8727167600145978a6f14c6294c52f825902460b2c1f381e703d21ffc29e801d1ce61d0c05687228fff1ffc3f187c508e2029c3f047ff81460284470847111c51f56818836f07021c9c15e8b3b000a2cbc52d904b0f9610a420f8bd28f973c6c09481e320d21eb43d980a1203a2cca3d9c7ff0f6603543ea47ad814e028c3d687cb01aa1f0a834cf1b0252079c0f490690039412e78d812903ce07a401d801d209641a68348b27053e1d04056871ca0d31d64829c29f164d412e21484271829309e1c08377184d40c61b783810e4e0af4066877b8a6615042d9474d853e2d72393cb3b03d2079c10b8005007200747de8b2f14b607a40f38217007200747468b330252116c20f87270ef602b43a6902f965609845a14fbd87ce2cda3a0c1e703d21cfc3a0801c9f7729bc2308a829eff11845ed4eb58882305274ec2bd0b6939be15e85b29ca740bc5ae4c3f83a62e3261cc43b182930d65cc8b8508ce2a72613c2ed1455306e24f841a8ff71fac3fd8bf385f61f725ebcfad1e422b925d0ce9d01b1291e17682cd123928de012802114bd00160028b42945f014c75a86d6810f12c45254005819a0e040f3836f03d200140438a2f1d1a0af40484a2f883a3dcc5178a33888a10f45e74a2f9466108c51747718ee210f42218bca8ee328dc21a8a2e845b11142218c00810f001420e8b2f010e08b4222843114ee1dbc60d816504d62d94558829f20a6245c3ab476f84d613dc27684f31f1e2fdc2a790530ace3fa2116c087165e28445238a230ace153c1338fe920a5021e00281e703d23a340438a2f087228ea043c1e903ce3a3410b841d165e09ac21e843114d62f1c1f3801d010e05961c0837703d2079408b8e6f1ded021e0218adb024a00845ed838103c60ddc1788aa5017a0134167877111ce217c3b7822d12b605940b386210c72021a5cac467154900160028b3e96db013455840918aba0242571cbc716ba2b7e029904a8093099c8294005965e079c0f48049000a28445178e8d1446099c8298e810db607a40f38e8d14461cc61338588800b2cbc135800514d61624092802104d61b6c3708e810c7e414c0458b5d00a601445e3904317010016597826b03ce078c0f48e8d000a297c2a780250b121b6c3708e810c7e089c866832d039607440e98a5914ae01142db400584d600148298e811f7500160f481e71d1a09ac7da802103ce)) (q (ReplayFast.packedGroup 6 0x2b7a125cbef17521cbc35e8b608427001410980770502092c05080170c5618f456f873a8c7b3c945a3462b800a01dc140806f0142012c00b8a37168e05241be808b0c6e3a9c58a86298d8630c21becec70f5a087c5f78a6f087a2f1c048876e843f10c42178c148427005c0508077028e1f3a0a4c0a1000a01dc00b807300da084c140821f02921f3a10fc077000a01cc109828106ee01b41c082eb0096002c00b8b47014e149c10f8b9116aa2df4531837d1701149e2238f44843f0014025821f177a30ac5b88a8317b60df621e8684843f28dc7638005009602841be867b0c7e022c10f82d711a6149c3a6843d14e5149e5da843d17490df62b88f0b048a0b5c550421386ee0014036838100e60bac0258017168e084c053839706fa2ef45d28b7d15422ed4533843d204d0df600b837d0a4e2af455a8a9d1f4e2a92293c2150c6e18fc2e586e107ee1bbc8158c2a87ef2e445cc8f4b17010e5e2238e8486fb10747428a33045b30e45e9421f956a10f45524213800a0284109821f045a3ad4602421f80da01c4039804b002e087c53d8b15156a2e443b58526843f01b403880730096005c10f8a9d1522294c010808b0c6e172c77e8ac4843f01cc00b82150c6e172c7c48b2a842b3d5c52d4213800a01b40398071002e2df45508bb514ce2c0c5d684431eae18dc2e58efd178502265c482cb1559005e5a3825701121f5c3398213034e001403982570fae084c0d380050ce601ac00b821f04d62ad45f7855f06fa13cc23382151855087e3eb867304ae084c0d3800500d6157c00b837d09e62ea45508467177a08562c885d71d89084e1098bb504d22d62109c26b04ca2da20fcc35b0385069e01f871a81132d1c1fb825703ce0794393821f0abe40c415b80430016007c119832d0112069c3ad8a3f147628642a684392012127c35886551cea3cec50e81bf0392072c73f41a79686098c5954089968e1c9c2af8257056e08cc1969031008e010c257801f007e087c17b83f709da13cc57b88e3098e19440fc8089156a2ac45478ac1154a28cc0d38f2083f32c545838ac916222c8c58f854d20c2127c2e88686811301340448c15179e29dc5728c1f1466046c0e68f2b17ad022604484b718622f8c57a854d20c2069e7278f3a8113078c0f28089042608543b087370e7a0e5c0fc86948113069c57a80891515069e02684af03ca18a45748af115b6295c51985691e4212747e783e1017a1ad445e81a70c5518a60448a7b150e29ac5198f210ba218a2044c1d1009a046c05e8feb17a62f7c5198f390c7a0222328c4ed09e6131c00f875b147628645088a1d142a293c1f08f3b093e054c05e8055096e19443c5861c8e4f0fdc3938a1e8faf0fdc50f472787ee20bc41887d700e62fbc03587268faf095c1fb882f15ee289c4188b69004a30540e8804f09da13cc61884c70fae2b2c31b8089083a10bc76b8bee95973a9c36b8e5717dd1f5e1fb882f1062078c08c87d71596046c53d82b901d92bde0f384ed09e6079403786d10986072253fc55d07ca2d94222821909ee079c27684f303d201147bf801d1f1e01bc2b58afb03a212d47a986bb1cea3a2c202483184d22c9a417c831105e28fa314c6291e811c9e53f872708ce2b2e55a8269153129fe2bd82e11e49289e58a826915f5288e2bd8f24906320c45c8825b16d120c6131826916a920be513825d14451f5e0f481e505be04323d9c1d901611c6e2af82bb0469133622780b487ef095c27684f307ee072c0ef81dd0e36133410c87b3098e1f5c76b872315ee2cdc59f8acb16662d4402e8c1a8faf029429e8f2c8e3b04cc09c80048e370194266c2570e36133438e8b2687ef0fdc0f381e515ee1d2e03181be8e3b00e4818454389da14821fbc3f7006e00ec2a1456f88c62a522a1cacb166613cc2558b3f093e073c41843f784ae20bc1fb871d0162150c3a585b30626095c29e82510add1d2e0f381e90e95150e0f381e90a82150c00e471d80ca20bc2b7cb27099b2cac12e8b4287ef20bc78d882f0fae095c05883f7026629fc0cf81e709da13cc0f48219003a0f9c2668f510ade099c38e4f1b80ca29fe78d8bb514fe2df2417c2570abe40c44178234a05f13cc7b1c4ad20a120be15d882e8faf1f5c0a08145105f0014032871a8faf1cfc0cf825709da13cc05c80b1083a112c025806100ca13143eb84ab205e40fc2af9031046a0aec7b18bd315d22fbc4178c149ec708442b682611542299c5d88ba91ec62b5a81fc4f3095613b40cf84c5207e412c829882f16ca097460a505397de09745b0504b96ba09745e9503f95d209745675031856e42e2817c4f3095613b40cf84c5171a2e145c08ad3105f12d424f81cf105d408609e8e3c8a4f00847ab80bd0a4e18da80ec5cd1d453fb60208ed09f7b0e041b781e303d203a4076803f057d3eee0a0803501693dfe0f381e9043201cc00e4f3d8ab600cc760cec11d453c1e17181129d4301b422948e385be238a737c25b0115394e2b8843504ba3902293c2110c8e172c122824101fa149c0d3861c984f096c221856d209130262318b36945701b45154b958016045a576c54904c61612471c1e903ca01ac08b47718ee2415c5e547d59d2a1f2e70c83d68f5b2ed42188ba88ed301cc81047578d3e0f4a395c4430a9e09a481f472796e209a4615472189aa) (ReplayFast.packedGroup 6 0x13de07e80e307ce3dfc01f803d0a9a005c31684f70e5a2bd227bc01701c603f410a84f70c7239347d6869b183d13de1f38f7f007a00fc2a6862d00e6022c047804d03a62db4374837d9e96087e27b84ed09e63a240d48c0c842b03f400b821f042a002c020803d007e0df4291862b0dd20d542a685890c5b002c0f286db0dc23934740863f07ea022c047804f0396187477d8ac88c3b18743b6435583ca2d7456d854f17b6159c2c286e10c7e023c1aa81cb148518ae00580410a4600fc01e80170c562d7456d8aa50a9e013404586391d0218b2315c00b0a4600fc2378077002e078c0a680ed052a18ac31c863f1d021b8435e8f870ad22de2315c08b009a2a5230ec16b044d148e0f28119025604847678aa086fb0854005837d023204ac0908e2286fb03f410a803d043e005c1be808b011e014461f8ad286fb03f410a803f007a010410f80170c7e1b841be852300a2309a291c6391c9a2e045698fad17390df65ae8b550a9a0b5210ac0e307ce3dfc10f80fd002e078c0f480ef1da20a5408c82150d7a19bc31f808b00a22caa10aced102322d1c0f481e301de0aec1f38f7f002e2d645aa8051011618dc2e586ef042a3f7a10fc0e307ce03f400b8b4703c607a400f8025043e3dfc09580ef052a0aec5aa8fb31d7a08561be82c9145505265ae8adb0abe0aec1a0823881c703f403b8b4702920854071801f004e0094011861d0c5611bc0f181e901de0aec2918b5c8c57005c5a381e303d218ac07782bb16ba2b3c5b28a7f16ea1ffc75b86f081c7078c0f480e30c760464074463b8c76038c00b8b4703c607a431e8053011618e474080ef0c8e0a5435e862a8c8f005c029808b0c6e172c31c8e811c9a2d1c0f184f303d203bc14a82bb0d7a40cc3ff8b5d0aba101453f84ac8c7b005c5a381e303d22f9c768813701de2aa414a82bb009a2d8404586690d7918ee00b812b0c7618e40458053166d18ee726863b20662cca31dc46f00ee2d1c291c4531ee1038e291803f007a002c00b829501c618ec74086bd164d18ee31d81e703ca18e435c808b011a047c0e58b370ad6102c2588e3d03822a3c0e68a908c7707a40f2805300a201345c28aa905d20432291c03f007a010400b81e303ca03b408c85230c72022c0478053009e072c77d8b0a8a47005c740852315b62d742a7862d844e0ccc5ef4215802e2d1c0f181e91752014c10a821f011618e431f8e810dc218b407787631dd518b600b8b47052a0aec35e8b58843f078c0f4821e842b078c0f48119042a007c07442158232078c0f480e9023218b20a4c0fd0292046410a8ed1003e18b600b81e3008200fc5d28b5901da0a5435e866f1d0640ca10ac11909ee13b4279811f042a18b47448ed1001638f2316c56b002e078c3168ed101da007c020803f052a2d742a790008c5b005c0138f4b0db6148e7269032842b005c0f18bf71da23fb4076801f007e2f1c14a8b611e963a1c35e414981fa005c0f381e50292086410a852317ee159c3168f4b0dc218fc045808f0096013c0e581bf161518b600b8b4703ce07a45e383e50082007430e804b2091148e00b8b4703c607a4029808b0c7218fc7268e810dc218b431d85230d7a0a54077463b808240cc5ed462d802e2d1c23384611e962b7c3158041007e2b8a315c1e303d20df407480ef026e18a615d8d48842b086400b8b4703ce078c0f4801f004e0094291861d08ce0df4035801d07ca0854571461d89ee078c27684f303d208547c7452383c607a410a8b7086fb078c0f482151531087e00f821e835304dc71e414981fa0e041bb82ed02922ea45de846703522a8210fc02516b2085615d80ee835307943168137022505260a480fd1696014400b81e303d23c2c066867b052a18fc045801f01dd052607e8017168e078c0f48b8515be2d5415d803f01dd03f60a48b4701fa0df410f852317dd03f607e800500d201ac0a4804b0142005c0d4821514de2e145858021011618dc2e58efd17f9085600b80a1000a012c0a480fd00d601a40d48a5b002e008404586371d4e08545918a2f162108562b5861c83532fbc5c88b150d9e30c207ec14901fa06a45f78a6f15520854291c41d087a3a145e34215802e1c7a0d4c0fd0292001402580a1002e06a4218856b0a4601bc10a8021011618dc31d8ea70d1618a45488f53156118a6002806f168e157c00580a1002e119c3148b03163616442bd85c90592092411a8295061918a62b5804b0c3b1b0c7a98c22842b15ac218801714a6296410a86371d4e3d4c53b45238ad610c4002804b0a4600845338a5314c61bbc33d8699081629dc2598a8a8a4710c405080170a462b145178ab08a4710c4002804b0142005c04586370b960ddc1c082eb08ce148c5e18a2f1761148e00b8431168e3e2461a85910b922ae45178b8c849715341f941a9800a012c0508017176a29ec55a8021043e022c31b85cb03522c540378b91042715dc37641a994f60014050821f0096008400b808b0c6e3a9c31440fd8292001402580a1002e2d1c1c0837703ca3b1c51b837d011618e431b8e811d4e092c1f1821305920bac037824901fa2ed45b48a7b156a2c54107906f053e02f43108523111206a420540fd87c60284002804b002e28dc04586370c8e3a9c2b5840b0c562a6452f8afb017a03f40d481ad0e8a1872315c0a1002e)))) (q (q (q (ReplayFast.packedGroup 6 0x3043eb4a2b82f2062c00e4a279c32080250fc1bd0c0128761bd836d07020a4250cc109003928560ba801c86530ca42eb46a5864e0072319c6330d492226176888905e128466668ccb04ba3362472c04108a920c61ed883103e90a467188291070d238e1818309123522f60368450911301ac7964831807a03aa417c1f507b600f476d4803824e32ca3ffc0f504011dae3b583428fcf1f2c74b47d78c02387403481108f9b38641e942ad87420ce415647bf808210122e6c5cd044d1ee62688d1a8caf115432b844e8f63019412647ad8a1227ca3d2c0f704011e8e184895280f314641e680788f430c2c48546278606189a3cfc0d3025d1e2e31a83d68ee300fc7fb476f8746421a3b6c1ad03fd1dae1bd82c48bb31764295476787460f6a3b1c26520dd1d862b6900e856709bc15944f7884613da1bec44506f9086e2b68aec82cb086c0b2475b83c64322342c2670d091d4e2b5901e8e9b10d47204745886a3e32356c4390d591d0e2b38fc08e7b152c39641a98ab206a239dc30317e51cde24890be8c830474320472f888a3f6a37cc2670df1017602e90048e4f09a456f472180a240e238fc0312011056e0ad81c48e3b0104788471b80ae3e92377c3bd21011bb6035903a86ef019c1bb46e980be41c236ac43b1e411b0e0188fac898315e426046b583b642da14ec06305391ac61308f888d5301743614695878e3c52344c1e50d511a1e1cf81f28473157c11c467b808e3fe2339c0731dad19561e1865d0ca9198e1e390c48cab07fc0cf84c68ca33a147b882bc8c8f0f6c0fa80c11cb918f60c681f68c770e3418483d28c6f0e9c853462d94f229dc27c4009817a00a4004462b834607fa314ccc90adf12cc663453d87620f4a291c03904f640c211cc03f057608e227bc0270a9a39ec2b5854d1dd6009c36d86d91c9a3a9c1fa84d1149507f633181fc89db00942a78e7a87ef01447ef437d8a9a1acc790437788963eea168c0330ab60fd210fc06302aa07640e2421b80da408210ac5790b8906a61998226829315b402b809d9ed2091204cc069039102260348116803f153421c8e2c802f007c50f8099002e018438e4017968e02740a480670d122d1c04e814900ce005c5f58ab1179e1cfc2318c00802f2d1c04c809d0292019404a806300ce005c39f8722802f13b427984c506ee0e04175801703522f9c0448b0f096a23920d4c427087e2fba0a4c41d043e001429e81a91ee239cc0a48beb17ce10cc5e3414982922f3c2138bca8293108420f8c00813b026410f801703ce07a404e80050352052454a8b3b042a00741f38c08842b2cbc54a83770432086c3b382cb1655052610f81e703d202b40a4801d07ce08520a4c3770432086c3a18b2b152a0b2c597409d870213b41bb84f303ca019c04b806500c6025404982eb098a23847d482d08133087c04c8ed10009026604c821f002e13b4279806700ca027404d806100c613140a4837707020bac0f287c50f421ee43e681a305a313dc5814099802e2d1c1c084ed06ee13cc16880050142019c032806100c60bac262837d01322ed45d48b0317620fdc25a88028133005c168800501420ddc032838100c20bac1be806709da13cc03184c5168e07943b583f709ee1f2404c87be89ef2bfc1658a9087ef1c8c39f8089085210fc5f5437d80ce13b42798063098a07943f087c50fce1ef404c87210f450d561b080b281fb156c07e42d1843e3b42116c6d50fc1087e0058035000903f601980fc811302245d64215967615bc59b41a982823b420b4c0330ab63a8a0a4ced1014103f61f98e491d45038e07187a502d21ec2071c16d02d61e7a00fcb4701fa007c20e8f711466007c07e8b47083a3dc4116401f968603f45a381e303d2038c10a81a9003e009c0128023029203bc1fb86288353085407180fd168e087c168835503520b441f38f7f0dd2010401e803f154a2e9456d8b5d009a047c5e781d320be2f7a1aac0fd01c6085410f82d107ce005c1be8f7f008200f401f8ba506aa046408f8e3d15490df607e80e3042a087c1688017168e079c0f4837d1d1a0fdc6a48c0d175a2e242a7852286fb2e0427b8051174a2a9408f837d01150fde2ae903686fb2e9486d83f685a32d1c065801703c607a4005804b00e601b40778ed10c560aec08c852716ba022c5c082d11549087e07180fd002e2d1c1c081e306ee07a41f6837d043e002c025806d05d6029c76880ef02320a5415d808b1e7a2d643a983f68c572eb43168b88843f0df410a80e301fa2d1c10f81a983522e24028862a83530e041bb80a703520baa315c56d0c5518b6556811f21ce1bba315c017168e0e041bb80a7204a0baa10fc37d0a9a0fb410a80e307ce03f400b821f16fa0144315803d0c5a2b5a315c01703ce078c0f48ed1003a03bc08c8217052a3cf45ac421f89ee436c10f804d07ee187608f808a87ef18dc31f85cb0dc23f7c1fb421f953a087c291c0511c5913de03b80f31c7a087c08c81370ace2e24028877086fb085407183e701fa01cc7bf803d09ee0464597811f06fa38f4547437d8a4604641f38f7f007e01cc2a68017023e087c1be85670db61b847c58e810c7e127c30e808d1c7a2db2291c3e71efe00fc01e80730dd2148c08c801703c603b414a862b009a047c316d065176118ae54c90031561148e56b811f151d) (ReplayFast.packedGroup 6 0x432c2d785fd1e851db6191876c8da71e2c3694bf3879214647dc860103622862276c26909d9059683381648e8b09843a24a3f82ee28fa5f7c3c1212506a601781a8898301c426040bf80be02fa16cc26305b12f5e131906a8c17017c3054bd380d23f6247ac0691e0505f61fc817d003923ae5e98bd6911723d44758aa11115258e1db83b30762258a5c8cc91086a328a400c80119c233bc1668ce2900320045c88dce979f004c00580ee82eb05d45e74bc39912096c6e64201876a18aa07ac0f5040113662be854489af135c26c43a5874a2f0c627812b19a91dae3b583fe883314b420c493385fa24ca5f5c019001e03aa5f3c45f19712f8e12c8265190128ce1d082bf14660b0a0bec49302f92f7e6328d6d04c6354a3d3c43d1bd5136626c87a697b728ac1ed4adb89fa13ec4b844dd87222b6a26bc4dd09ae1ea25e7c497179d21c628084fd09f621c23b5c0470ed5200e5cc880297af36f46e7825b19152f4e5e98c8304b231e25e9c26504be36da41dc0d1107505f6193817c852f157c14b4bcf864e404a5e5c1c302bd2f1e1da83d8938b0d044e24bc3874a047c0918c6a90ef13fc28084fd10ed2ef633d84a8976b37e47038431193d2b2e17f8aca97630e848474bad8aba0ff23dfc55d0f7d285601b8a15016d2ea60ef81dd1f992e96033803901690e9666783a51ad120fe06980cf107d289e1da8a26973b2e745d2825d04d2320a5d2cc7904c636da5cecdc51946096c6eb476b87420104022876a97332e6465c812518d52e66094812b188922e61bd836d0685200e6b4880318c91f0e27f84fd11710be63e182f8938b3a1425748df89fe13f44e246a58746078c71886a5070d1f7e033814c8fa70b3c1658d6085f31f7c3e982f911a91f7e48988df060e1f7a400c2cf059637623e1c8010f852e4616b8de48f7b1ef444983030f751ef617d83090f7927b6060803501d51f1e13086e885f30be417e87c68f8b13fc27e84fb13d91f0e3e187d1060a1f12400c30906060c2c46944d989b2200253fc0131fad1f0e17d82ff0f851f4e18082f90fa5232e00a800b033519a61db83b511950d463498350821b02343348ea28133043404c422b845629fa5c6c0e702fe07da439c00d10e52e260ee8600970b0034005810e970300e4058410d80320054086485381f2214a5bece130ddd2de60d686fa943f145c50f463d874e039c31e4afb877a2bea5bac68f06691ffe1e087fe96e3242c110895283ab07540ff4b6d87160cda5b4c28507261892429c5bf10a52d9608a857e85531a04312832f05512c465058b1112a52d861d4838696bb0af42c88b598abe16ba5aac03d032517562ea849706552d2e1e18a56965f0f0c3f34b0b876e2c2a595c44b01652ba600c800f01d1214e23a846c8f4b28342df89828f4700d4074476d834a1bea381c2e306390b961c380c585ca031237dc3bd0be21c0c37746f387861e92373c037032517a61dd876c8bcb124477945e3808e3ffa2ccc00f002a02c216eca870b3238ec0c086e702320d5c3d1835905b916661ab85e50dce04643d185990bc5179608c86e701d9178e659835906410e960908c6485bb0e942ff832d032e069c1908d451ae615646b68d6b1aea17442f186f30df63a9c16e885318ca009457445258bd214942f2419580160652593c2f105da01ac7674b238026002c0754b1f878607fa58dc3a5032d162e2e5841d0b152c5673183da962316944f947a38f46272a587c06f05dd2c2e5338606960f42ec1e19094960701847674aff8abe16c257dc5f10c112bde2fe8f2295eb094c03782ea95e30eec3d2425385e2094c1754aed98de318c12e8c60927f0f34517487380160442429c0b91552107402580671e32359a2ccc87310a6034449f40c5818a1662439c0cf10e52ba6134822695cb16d46b7492f80e20712471c8e3125e25923cfc4750f3d2b8e0c78e1a83ab198432c81d495bf00dc0ca492f86060bf44974adb876e0f6256bc069037d2b4e03080b0959f0f1c70e4ac989e212aa373c3590dcd1e86144830f057d1b9e54387a114e60e8437347a186ae2a1c2ff83a1065a29cc3b78e3b0f42065c6b985ad15911e863d089ca95930a5415882bb159235146b28559006608a433686f70bd212746b54acb959636fc6e88c8c95972b2c13182691b691b9e71d82b9032d1b7637386dc8673122c6b442af87420ce41574acb98ee097463f4ac9880a414402082bc952b0e841178a948b8f15ec2e34ac589d2037c0644329892a0ca2527c3c3149e42ea157c2af070d2b0612c8c60957b03e466f4ab98c0201a470e4ab581622aa401b81f695631c2c3774aad9aa6333c16b8d70955300d405846298c523312552c03501652a861e186ef035a293a54ec0611ecd2a6603181c4952b00d415e4a9185e23db41754a8f80ca3cb2545c41d0b0d2a1e3d68a0a83af136c0eb4a838792389a53fc0e7057912f626884bc8bdf17b42f78a7b8c3e3e4a126ce55049a01bc2644a7787620f5a539ca7311010aae2ce82aa94e7142c4f94a6f86ea0b12535c0410955299e3c5871694c71b442644a5f8372103c2644a5987b2295e34e865d0f49294e1da87a4949f19940ff421d843a1a92525c1b51f05290e03080b4947f06c48514a3b89223bc2100c3bf040128de0f383271c4d28660858a18946708bc7694a2f9c3a)) (q (ReplayFast.packedGroup 6 0x137c768851b012e122a547cbe5170617441a68c2a883715cc2b584f10952128c032841b1da212742508add151e14b453d4ed1896a13ac20384f1098600e426584a31fe639e44eb441b89d6101c2b984f10952320426180650072132c251838306f23b2c5928b09096612744eb841b1cf3072c0588231828a08c220dc4b31cf2106a118c0390bee17e424281410c360d5c1184ecb80ca3fc409d814504a61ec22b9c57318493b2635986c291d323fc47c85dd11d13b1e01c834103be3ae62cc81989b7f003c00581c48bc3132c2c0459f8a9a17442c086db1c9a1bd46df83f507e217842cf8a449cff1b6c3a145eb8bda14aa2b9cc170bd615cc60e45c78bfa17e417085c68ae715cc26585fd0bf204542e282c90af63ae436c8e7f170615342c04e7f8ae6132c38285810a9a152473f4eb989963a9c35485cb09462e3c3e383f7147a00e45898bb3028a3fc253dc043205917ae60b85b9080e17ac2bf8573099613ac2788bd1098615342c086db0db2393475386a9162601bc03d8ae70d8630823c6c14501711c661318b9e8bd715cc20383e30996128c27584f1182e2f44261854d0bd6157c60c8c210b1a17442c086db0db214ac75382110d522e3c82d8b128bd7153426585fd0bf617dc2fc82170a8a17ac2d78c188bd7163438c879d0f1a17ac53d4eb18b7e279250ac38306e23ae2265ca1509962ce4510842f168137e66fc8a349ae710c46b94e8d9d6228e42188be8942b132c2518a150bc63a346718bf09d7305040a282c29d1b132c2518a150bc63a3475bc42316893a366718bd4942b132c746841d14293ad6555846517f12afe2308abe9d1b132c20e84a307060dc41ad80b90282051459c8b4508462cd433d873f05853a2e7dd813b0191395e21f842717e128567428a151cae2fb420f8c029caf10cc2108be8942b2f245e6842717a1132e20e84a3142a395c5d28b45099605147428cee8997107450a8e57094600e403380b7174a0f9c1c184f5042e132c1bb813b0192007411881751f2108c6251838306e208c411b855f0585132e5a28cef083a285472b84a30072019c05b84f10ac2178c85484ca9d130b344734e87975e331e21f8bb2942b3a1c50a8cc717a93a1e50a841d088a3a145e84e7f97b236f45d34e57942a331c5184a15942a10f472b841d087210d451e82170bf617f41f385450af213642518039174a08d414a81191806307409d814515662ecc5c78e6f84c2015c0664e57942a10e421e841d202e019c51e4db587ce128c1c184f506e2085c5d28377016e051406482c3003a05d41184a15883a36d45208067202e2852575c2cf123928562518db5148210740338039174a0f9c10b84d9046e2e4c0048c070866305a004c211065a02dc0e583e1070613d409d8141156e29f40648057003a28540a88aeb0012127c60b4e4f8afa01cc22a8e729c93009c7e544d98bfa17ec1f384d88bb3393436a8c188b4f1b942ec85a69c8312a471ec49d13b5389e75c8a488b3f167c001852a9c471184524857b0bfa17e423185cf05d2285a6fcc42d1479128e13784a29bd7010c8224de5971e2e8c21e854d004e1cb436d8e4d1d5a2e7a251c4a31659376611c814e894709f42518a2095df10fc51e44a38946172c36c8b4504ae33846408aee9b7f153421e8f2699c31624663c41d1d092bbe2b68582894701445a2827904ae128c222843d08622bba58ecbaf0d623c2c6078be920ce2aba577cbb31e1636fa251cb4515de2c7466384a3169d331e028825704f22d145778b310dc218fc60a86d91d4e3c2c35883f705922f745538a6d01822f9477e8b0900d22d945e48c051faa12c408c807b0116008c56e4b658bfa17e467044a3968a2bbc58e86db1c9a32042518f26963b320412b82d495df09e45988051168a15b412b8f0b16ca3764607812b163a0d0461e8aef0a96008c386c5850e1a302258ec0511e1631040288f0b0d622afc6638efd0afe2c740368de5150a3ed460a4de580a208e40608c371d1a086c0aa86e115de18fc011808a9bb32d141fb82c91dc52d965a28cc71bb215e45b24dd9998e0e5c2bf4b65998e0fdc16485f916c9375e01f82b51ba304d476d475f8ada3eba010c0210a921d7a6e7c45f07e536f62fe85f71b7937362fe8dc58bf208526dfcbed17a230742bc8cc69b7b0adc57f4db7887a411a6dac43b182d35ce2228bec9aa7305c2188a3c9a87015c3b04cef99de2f4421a8c0299df10e421f8bcc99c7338c211842d17a1338e5f68439179133862bc85ce998f17f42fd821707ca15842a245518aa2127422c83f099230b242e74c8d8ad615b45c34c89965a2cc43588a9699072e3c5d986b1156532062a6854b17c131fe130805f013931de1508ea2988b19f43584c3f80ae0984165809c987320442d2880681af153406b4c35873e07da618c49d0aae179a615c4b30ae617d2613c3411ddd02762b6809c98472bb413482631a85307e28983c70c01043615082650219306e03180371e6916a608c84888a53179c29485a8982b008412f8f46981b00947374c0980a2097c0454c058aee3b2a363c45f005a1b1c79f4c019d92089a114c033045118161db860509b92dc65b8899897fb13bc2544481929616944f5447f8a1e427223dc47f100a11ec403447f890211fc4ea4bf780ca09420cac0150329287e1e38a1e8f17) (ReplayFast.packedGroup 6 0x169c0018fca8bc313c45d38bc108b217845d946dd8d8600e400485b909460de42fc821709b208d436e82b5174e38e422c89f70b7e25d236ec039094608d414a85490012132c3d98a6d08ba1d0c36e8f308f6700e42518235052a159c2a480090996116479886e50e9f1b6c7e046c3985e00245ea845909e2305c2f0c4a9083312744f54009968a008420c8009179237345ee400988322cf42f080088837018c3d940098012106c6e68a488837112c7ba8b4c801300242a48021099628d420d8e4d0db616042b48bfe8bc3008426580770bc22fec2788bed08a239022f0c4190946373461e86d1173615b41be8c1c8a4b098c028809c88332cf420c8a550a4a159c00485490996128c2f086db0db239342e58b3116121d3c5188a4d0bb21b0c5098a1514351d3e72680090a92132c251874f0e422e0c5cf85d90d86299456a8a15856a309a3a7c0090b72393456185490996128c50a8b590422098c3a783f696b32e0c54f85d900da3ca45324ac38a92132c1c1837905920bd41fb8b830bb2375c5324a158a922e7c50a82c907ed28565f08ac30bb201b47948a888e9f0b242b3858d1c9a152450a85d10e9e14aa50acbe5158e17640368f291519178600485490bc1149600485490042132c25184f1142a2f245d58bed0e861b6c72686f50bb229c415a8eef177a2fec196849d0a4a0fc42d2894a95ff393473f4a1589461aec5984419967a00242ce84a314aa2bfc01c806708962e9409d8a151b6a106411a4aff967a29542b380090a92132c57f8a3104d6161436c85cb16422c245c14b21859a0fda584c4a30da12bfe59e8a550ace00242a484cb15fe293435984cb094628f475680011c5a2c063688a2895ff159c5a7837d16812a3e16482cd0ed228a252ac0211671106e0108bc9099613c45fd86c315c212a420d4009804200242cf8bf489ef3afc60440098996128c2fe85fb042e0f9c27b8bd51852069c2af8dbd14fa13642a28bb7005a2e4c2b28579185a0b343848a410072019c2258ba5001208da384c25f024a01447358c0889ef17f42fc8215094613dc6de8bd9186e159c35d8a45004e1c245ec84cb183230ec474cfb11d591c266de84a30d76291413186d1172d1aee2258145174913de10b84f70e1213642af8e6908961aea384cb310d2f098459644f789ee132c251838306f2085c5ec8bdd174e157c26c8b8305da0b3438488e100a2112c51844f7899613dc7a58c410e7a30f227bc6db1c9a132c25184f7186e069c542802d183a3ab461e44f78996128c2b388fd0896167c34b8c1889bf17f42fb8afe84631acc2ec40218462008459e44cd88ce2aba118c8e90946295422c845b046230a40d38a7c8463137c54788e914aa116c25184cd09ee069c11844f7951e137c4748a5508b613da26fc8e914aa116422d8dbd1502375c26f4a5580422952549c5fd07060de42fc85c5022a15ec17544f789ee1334231856b0996128c55d8add0af6416c5638a931f8a1aa2266c4f70042101c2518d2d160200fc5848b7f04d613345144b09807e13dc01084070946098c1308a2d099b018409984cc960329a41308a6495bb2adc5518261153d2a3e47484610042167c61b845914ab101c265844f13a923a65ea8021179a13dc25184eb06f211842318bdd154e34b45c1826304c228c45d380390cf204e45c48f068ec3173c5ee44f78996128c27b88fc8e3330640d3862c8d97128c61d81a715111b2625183710682077c76380bb027e07d22ecc02d1b9d167e2fe85f716b115ce04585d90c7113de0108407089d137e2318aba8463118c52a4021968a15ac0108573080e132c25185f709e212a4640823117c2161c36c85cb1d4e3d4c58484f709422b7426f8451068223a227bc4f10952132c25188f908a200e41c183791d963fc409d8145191108c65a280210ae613dc27884a90ad6132c118849d093e293457984df1d362c8436c8ea71ea508c627884a90042128c483402180422f541188a410ae630bc36a86ab1d4e1b5c6194021846215cc26580211462098c1358b83174e171c6de8bdd17b21d0c36c8ea70dae2f92010c573046215ac2a684cb094600842af8dbd14f6167c5268ec91435167e135837d178100862b982310ad60f8c26580210b3e29341358bc08b3f12741be859f14a11aee522826b177500862b9856b0462008434bcc3b06fa2912010c57309e212a4118840708a2008434b871914991a5e2658e3c804315cc27884a9080e114426585c7004238f4526402189961a5c61e87430db63934010846715121bb456146978ad60df2118c2311689137e031803909460dc40ec8b811d3205040fa42318ae613c425480390996128c1c183790ad632041188be109be3d4c5908ecb1fe22e7c0a282611781137e26586b91c9a1c7c579841b894629ec1a08ec70abe285478f4231883615cc27884a90d2e08c424e84a116122b740ee8dea8463106c34b84eb080e15cc27884c3095200e426584a30ec212cc4eb84df161208c47f844df8966132c26f86cb0d9239347538ead00023c6226fc4eb080e13c426184cb09be1aea3b0cb2517463fc4130814517891aee01c84cb0946275c73c84e089bf17dc2fc804b00c2018c5498b2516021d842598b0509be146c1ef861a8d2f13ac203857309e2130c2b584a9099612d47a986bb1cea1a5c547849d13ae))) (q (q (ReplayFast.packedGroup 6 0x16fc07c90908f3b128c5b38b5f093a2dda3cdc4a31a920a845d7476187061d823cacd4917c62f0a3bfc4a30579000e00187948eef1f3410040fd854203f2008c10700211dce22d845919751d966bc8be71b2d1d8625182be87cf0c441f3474f820e3ee239cc2010e6b38648704733881211a2172c32b05c91ca624f8cfe8e470eac0fb46a3879a4312212c42518dd192e1c88a768a87067c26440038c2a000c3cd45418622391a29dce091c0a118c67945338a1e130a26ec74f1bc10fae28784c487d30f1c82e43e7878a3aba1f2c55518ed006e28a84f880230f2470e40038006006c008412f88c236c200dc3e707ca113a001c00300230fac3bf40038f1217fc28683eb0022150429985af0036121423787b30a760f9c1f2845f0b4a1d943948739074e1d843ce85c507d20e0c0018b39169a0afc23385bf05ee1dcc09783110c961ddc35184dc80372d241f440118a8214cc00883e50036078c59987330a86121407487350b5e296c22f8b4687d70f9c1f2882111ca1c8c1f548e587ce3adc59c43eb87d20f9c27b43e987d20fac28f84f890431ecc1f383e51aee109c6bd47258ba21c923d9c7b307ca147c59a8b331c511ece1f28d788f5f11746bf47618bf214447144751806a2392086c55502191d3e6f384b91a691ace7bb84350d651d0e2b484391ef51bd60a08aa88dcb14b43d745298db61b9437a85288e4b15640198c0118611c6603287068e1b0134090844301151b762e58ea71f563d6a365c053004a3b02364cca318f2099c64546c39ad631b408f8cd68d1b0e7c32345e188b61d422ecc2c11271169e2a985d889ef13dc6ce8d93085236222cfc59f1a2e12dc6c8459f896a12cc692449f893e33f424e8d04893f128424f8d828ae7118c66f44f789ee36542168d8689ef10fc2138d8a87eb00cc1fa44a38946000c2b08a7b09e23d8a26fca51147a12cc51a44d988923e42265c5210c3510665fc8c41096630721f9c4491d0900c62318abe804312cc484400997e211846164003801211bc001807714aa393c0108a5500060024265803107e6152420c8ba7170601442928e2d05922d945ee441980120084265800300620fcc7248e4d0db6086c5bf826b1bc90fce5ea8bb71726009c2a98459025613dc1f940318042295400180090996085c0188bd51726009c2a9845904220fcc3558c2f09be30b426c85710831137e1f385fd0bf617e42bc8e350a89136655b8465185910665ea855307c21064616858d0c3e1744619441985c62d92018c0210006002426584a30bfa17e42a480311706098c10d85250db20b242e5841908ba29b43b88dd70a5a2a9c39087608833000c03b800908de132c251845511ed00c600480210006132c22c8e491c9a1b6c10d85e08043000c00484cb0062167c5ec8c29004e116c2a68a81187600845cb856d04c601441be8bbb1bae2aec090868c86fb098c2b6812b0e1900862cf8a5506fa30dc61d800317b2009c00484cb094601cc7828d2d00422eec55d812b009a15ca1bec59f17b230a4001856718760df460c4031800601dc004846f08aa295400184cb094623dc0108dbd1852098c7348b968043008452a8003042e2edc5dd82630abe13645bf4021800609ac2cf8c288007008459c8003006210642cf8a44883310642cf85fd1b8a30da20cc0090996128c10b841917b2069c2af8dbd09be29b426c8ba7052a2e0c1308129059a3af220cc5670012132c2a685810db639347bb85a708321b2a2d3c4a309ea13ac27887188833132c2b380090a9a160436d8e4d1eee019c01c83e70946085c75680010832069c2af8dbd09b229a400f8a6488330dc454085a70587119455d403180060f9c00484cb094617f41c185fb06f213c410b8c2917aa29040d3855f1b7a29f426c8545176e116c5c98579025230b417682cd12da1f8c20680ab182e25cc41084d1095225c2001c00305862d1459a90430012116426584a309e200c436186c908322e7a364c56d0d9209845e08bb30aa31ecc2a846c98ada15e42a485fd0bf2161436d8e4d1f960004648809c8d872e6c5df8261120900c600484590a9200c42f0cb9f09e210662548419171d00c62b68009099600c43598e9e8063132c018802d0d66132c25183f10936178424e8a8915e604fc76345e18d922b9a161c0090996128c5208a31149a0b0c7e086db1c9a154451e42c3948215b458040038012132c0018a411462159c1618a2d0bc2284c3d98f768bc300246eb8465142d0b0e0048003146211642dc84a307060de417b8a8f12ea410c176400380120f9c26584a306e2085c01c80670d86152400182c308b21b1c2f085a714f2285454445e1920a0bdc2dc838306f20bc43b48975059e2b72161c2f70a92019c2dc83e707060dc41bc82c30b4e0bc45538769187e2e0a2d3c13301823b4c058801d09c705cc1ed42c385ee16741c18371058629b422e82a31281000e36185670a92019c01c80090b1a132c25186dd0a5a17840018bd117c21d0c36d86df1cea1d3c05881cb08ca2a9c1638dd7170629b4108845d1cb212c427084e30b4e11e4392474f827211945534003899600242f086c30ace1d3c26580090006285427884a91c9a1a6c3648af2942b2bfc2a84003801211642b385490996308400183f10f6739343a7400388b20f842b385490b1a132c3a186db1c9a) (ReplayFast.packedGroup 6 0xfd42a985dd012908b6024856d1fd104962518b29169a2d1437c8a5c812b0fd4092803b0a6a0254161822d04ee1c6436542c3807613ac1bc8b8901663874001803b05ee154c2fe84eb06f217e4083813301fe1d0c30084010eb224ec48a852d037a16fc49285cf126e17c4620422d8a6a0fd457f82f70aa60e0c1bc85f9045a0b2417682eb0b7203cc83382c3054230a45fa8b970a9e31fa161c93b160e2252116c3f5024a2bfc04a853500760bdc2a98731045a1764161866b0596118c48a82a117e919ae2318b86858717e47398579058625bc5cd422d953e19ac11647318c3e1d0c49a8b49167a117452e422d8e6217e455b8a9f15762aac2a782a100be027449d86651129025629a812515fe0bdc1c184eb06f217e4032806300c208341758731111a025454b85d9024608b2398c26704b22e4a2eccc071716153c61f453587ea049457f82f70aa60e0c27583790bb20194033806300c21d1c10682eb0e621d7416587610a6a0a842318bf48ec31f4407b88928ebb1d7455b473195fe019c032874704b20e0c17b837900c20bac27580630aa613c404a8731098a234c46d82cb155517661fa85d902491d76557842915551d1e5c98b8708522e2a2ecc5d909ed1cc617b85350542395c60c46cb89e23e5a2eccaff00760bdc2a9838309d60de427886cb20222d1433987310bb20bac16184c71f0119ce27584f1098e19ca365caff05ee154c1c1837904ee1b2c6148b9305421d1c8338a4718591d1e61482a117260bdc1c18379156e0bac165891c8d9709dc3658731971610fc5c746cb95fe09dc01d82f70aa60e0c1bc85d905d619ae7b982c38cd61b2c48e8add05420b0a365c4f509d613c41658bb88cd70bdc29a8c0f15d62aba2ecc2f707060de483382ed0bb2187e275837902661de22ecc743128224741668c37181e1174542412585ee0fd42a984a3024a176430f866b1a922dac3ae8a248cd70bdc251866b1d1a099c46b82810e621b6c74086bd004a28e47118a348cd7301c6148a4117e204ac2aa826508561b2a004c009180d176617b85530bfa17dc2ee82f7094614d4335812b0bb22dbc614872717e91766001866b02561d0c02082f709460a845b58b63088609ac2a487530ad6014c0b186d90dc21184011863f15ba118c568808f153603042ec828116ae1d1c36e8e1f15f917662fe85f90af60ba42e7412587ea128c30f81250cd617645b582a1185119ae2518a25054229122ecc3f50c3e049417b8535088609ac2518e69050223f229ac79b1815049625181250a6a352451c82670a9e009435e8e810db6160c2b48c128a6b049425182f70aa61d74512826711ba39a41404125824a187c2518b6b180e30a45208555025609940128ea30cd61a2c186800300820bdc2a9837108020ffc29a852d0bb22adc03680c10c8e03ba2ecc2c905962e4c0398e66824b187c17b85530e8604946038c2914fa11744a041258c3e04943a182f7094617642218aee8e87128c3a18a6116dd1d0e150829f1501049620382f70946352451c8a7504ce0494024816f0cce0b242e587431caa2e2a3a1c0511639187e17b85530bfa17dc2eec55d0b61154e251838306e20af47b8876087eb2d142a982f709460fd46a48bcd0066099c2ee8c0f0ace33bc60888e9180517765e685f70bba28e430f86cd852a16d230fc4a31a9200cc35e866f1d06304436a8c028bbb187c2fe85f70bba14d42d7461f89460e0c1b885f71d390fd62a982f709460e0c1b885f7166a10d449c83f50efa3a742eec5dd1526000c01a837f09e204cc0608ba9016517760308a9287eb2d3425183f50bba095c1308b570e322b445bd874316cd17762b384350a9a128c278879d095223e436682771c5a2d5a1fac567086a15341338fe10db61b645a780331d02089c72683f5041e0f842fb85f90bba176c4f385bb0c3d24e659a84350bfa17e449c8ae71c4e128c51282670066159c52688e914792b9e59a8ae715ff128c5944ae7825624e43938e69167124e621a82f709460a0449c8b5704ce23f249cc43504c223f23bcc0b317123b723aec4431271154e2a98bd519de128c5af8bd905420e0c17b8371057e24e22a9c2f709462b9c2a985630eba1de457f8d490f3600cc86c4aff8ef2128c21a8af316ee15445b3477989460e0c17b8371057e2dac60382a108b225023aec00309460e0c17b8371057e17f42fd85650a8a1de45b58c07054211643ae4779843215b46778b8b08b21de2579c55300660a8486e4ae78946302c5b78c2904ce10d40018c29094617f42fd856318762b9c2b2856d0a8a08645cb4ae789462dbc01988e9183129861518a60941326042df8a0892df3ac44b74add89462dcc1508c3691b7235c20488da8bbb00cc7268e8107ea17741134ad584fe1e32561c14115492afe08e816e911b2404470866511192a9e01b806303b202ca544c6db05a929e60ac8e2b0fff0da41ed46278c4e38643ff4a5b808e19ec80a8ffe82df099c14f816e94ab000c0708f1c942b003c77c447788ee275212fcbdf142a31bc12f8d5c942b09ac1308c628ccb2fbc3328e9492e712e46c449718e162fba4b6c38b07ad150e32e85431c1d1e2628b801080071e2400147d381e61f4a3c4c4fd0f11241618882bc91cb0f141888e389043358c6d882d719bd1f4e3e98aac8d8f154c36347b38782)) (q (ReplayFast.packedGroup 6 0x1a5c25182c301320a1c0a48a8d174608b45bd41499b9a0b0c17b838306f20bb434b84a30ad2160c36d81491d0206bc5ab41498ad20e0c17b837109460af403382c31b9a1b6c36c8e810b961ac477e82430e86052416b80491d462a140008f0a85af08442518b7316ee0b342c685d10eaa14aa121c38305ee0dc425182bd0bfa17dc39f82430b6240642968ef715350a1e033837706c22b0a121c4f509d613c4316843914d905262518b1916de07740248ac31501026617b838306f20bb434b84a30502292454788e6806301f402c82f7000e00c404c82c31bf2338c6468697094600ec0a48b63170e160c36d86d91d02172c02486b114e22aac0a08eda8293338c01d8c8d0d2e0bdc25184f509d613c42168b67171e160c36d86d91d02172c02487c7190618b416480610c3d02662a98ce2806301f402c8007191a1a5c25184eb06f213c416184c300621b6c36c8e810b963a9c0a48a5117462dec6128bff0d621f1c0248f53158e0b245468b25027628bc04c414989e213ac2618697029213c427584c3094600c436d86d91d02172c1218b63170e01243588efd14e22aac5868141006a01840ee80b284873a9c2e582f70d52090c5c78c83162604ec0ee8bd28487128c2598f1911f63014025836116ae2b0c0d7c04914c9052617b84a3050206bc51a8a3d096623ea02cc07d000e11bc2518149035e39a41218a2514a228d4107854f0ad20f8c6fc8eeb149a28f436d86d90ba212cc75386fd0a5617d42f9840b077a01642dd9090848739a46b9807d000e05240d784a316522d4c59c8b410a9e1b5c786872c835f128c133826b1449052625182770e3205245948b5316822b3459a82670ad238fa03ec07d1661052600182770e32019410c838309ea0de41bf84f100763fec7658e8b1f9901f60038aff05860f7c0a4825d00fa0a1c1218ad503ba077c5a98b4115f206bc566428784ba15b42228431004a2fb46e68c1d050e1c84559813d09110a1e2fb86750b963a0436c8ea31dda0a542da8c18848709742b685fd0bee29345288a3d0ba210b421c8a351462373452482431d021b6c7768a450aba16ba121c25d0ada083c2fb81a9143601142938a450b1a3bb436d852b047f1e1c284879880fb09742b685870db61b643708e810b9618fc03e8b5314423bf456a81dd15f101f612e8051004a0fdc60686bd0592046403e414987be17dc2fc80070c36146c57f82c302922cb45a0827311fa09a451080650e322b540a28acd03963fec1a28b34829305245c7823f1aa63d845f64149885a10e42228149047e3d8451a423f84e6019456a814503ba3fec3398ce282932e1c5c18a2900ce00ec04ac145001309fc05a4007968a0b0c003800907ea2d141128149165a0144251809505aa1b6c36c86e11d02172c31f83f707722dec01282270d7a02341918b690d220d4c0e88c24812b2d1400483f5000e08945968a89012a090c5a28009165a15b41088e81047e14aa04ac09500120fd45a28007044a0524596834b0ada0b5c25185f70bf21d243c1878105020f7c2c387750db20e441ea85cb0d3a25c41fb4243812a002426583f5168a001c1128149165a0d1c1a5856d0bee17e42e885ed0b0e279c48086d906ba172c61e89bd07ee0b4c1c88eab07a908fe04a800909960fd45a28007044a2cb42fc89e50ada128c2c386d90dc2172c31f83f70b7a0a1c6078b73004a089c35e870d07260b62112c4a304c609a45ab4149800e2d141fa80950012132c251814916e62e6c2a78051048d05260038b4507ea128c11f8051044a05245bd423f80122cb2112c567094601447ad85cb0db21cf45bb81498a9e091a003c2d7168a0fd404a80090996128c5168a391452292451283df0ada153c12e8fe108c21b6c36c8a351d02172c3758149142e089406581350a6a000411386bd052a2944003824305920c72003c393000e084411f834b0646163c2f585c08b1f163c2c690628a6b128c512825d0ada3f8436d8e81044a01b42a78f59013908962518a250bee284c01582250d7a1b3452242d7968a0fd404a80090996128c1c184eb06f217e429a82f505ae09fc5968b291c3a097444642d789462dfc5ad8bbf1546153c12e814985ae052229ac4a30a6a171c59883df04fe2be45968b2900b60c7c2a7825d0592027229ac0610a6a171e09c8b308a6b07742518f7d01662dfc5d78b5b177e00ec01a8ba71ca629a21fac0950a6a0fd45db4535812a0fd474344cd96d21a7a265c3f5176e2ebc66383f5175e2edc2518b5b0a9e2dfc12e856d0b7213ac1bc858717822f1436d86d91d02172c0d48efd15b22c140aa81db0996018c30581bf1756419c70e44cb8dc218fc36c85cb0db63a045db84a316b6153c5bf825d0bee28b4140802507ee23fc38686bd044e0a141cc82d88587128c2a7854b16ed00c616a85870ad22e8a004c0950012171c59840099cd2002404a8b311cd209cc16184a3006235245f48c0f0a6a09a451c84cb099914d62fc89010b7e119c47082df155d00c604a8b311cd209cc16185350b9e176437680308bb3128c2308b7314922a1409387268b9f128c27a84eb0bf213c451a8f8f17f209a448085bf08ca238416f8aaa8a6b132c0188eb48997019437f813905be3d92161c3f51cd20b0a1fac4eb0bee17e41ef84ca85872edc5d78429175502562fe85f705ee) (ReplayFast.packedGroup 6 0x4746cd8dab0076287412cc43f1b49048e02f8c750056364400f8d851b5604746cd844904b20b2c3588abf024619dc65f868b1ee20c341508dae823b36ac2b6854f04b204746228cde823b017c63a802b1b22007c6c2803b0892019c1a2813b06a9007e02f8c75003e337c14f8d9b0276047214fc01f19be017c63a802b1b22096414f8db120ce10742f08dab200e32fa14fc01f19be017c63a82590ae20a7c2f08cbf1fca36aa14fc4351b55047600f8cdf0066017c63a802b1b2209644928dab1b62047435e8e810db63d2c109c4391b49047614a829f13da32fa00fc02b1b22017c63a8057023a048c6cd89251b6236ac00f8da4823b04746cd87451b55047602f8c75023a32fc02b82cb01e60fb40158d9100ce096417b823b0896249456181411b620bbc78587e10cea3a040b482950fc603b41f787e50e6e3e4208ec0570ab6017c63a802b1b22096414f8349023a02f433388930b96116c7858d9b014f24946d8405f9b56084c6c2855b00a200ac6c8856d087a2bcc02f8e2d1b5e0b240538db084270094028802b1b2209646d5854f0ada084c78586b11b62337c833841d088e0df46cd4213804a19d42e58e81145201241f2841d017f32fc7b88dae80bf09642b6843d07ee172c514402b80be36ac2a782130aee31d4012837d005602fc6cd45779b56084c2bb8a1f1b361dec36e4213842636aa36ecdab017e084e2168da4817f32fc2a7857700be09645138c75004a28a42e5821307ee337c1648137018204440348d250dba02fc0464a298a9e3c5a513c54f04b23edc512c5cb20361ac466f4a1f8aee09642318cdf1b56153c3a9877b0db2406c65f48fb8992167c47d4a1d80ce11246d580b30a9e38b40ee805b1a4928662b382190256110c81e8585009e1b84692863f0c8e023c6838a1783a6369230fc25704f609c415d8d751ac63bfc30f8cde858f369412b841d1b0a0b1c6c8844f028a284c6b18f991b62119c66f82df0f61284e2b5825704ba354401c85231fe236bc6d98d25093a3d4c7f986b9039e393468385a7068232fc15a8fee858f10742258d9b058e358c2b6825d1aa2148c6d785511b650b1e7cc857d1b620b1c4f3c46519bd279609c89bd84fe26e62b580d71c7e1b646838ea708363d4c692497183a6074468386471a4925be1d581968ef7099c3bd493b9c6a102a49cc38b0e7111de2398476926f0794541477580a2305220dc03708351b3628b86cc8c5b1dd4316471984ee1c6249ac1db1bd508a62ad82288b630dd42d8416580da0592492c44b1ee924562518b629203128c5af48ff89462b4247cc4a3144923d62518b668ed7128c5bd40bf84b202fa154c39305511d8e5d6876a8bb30e8c2ec42af89460aba156c4a3055900ae01587628567128c15945b1870616c2470ca2f218512ae24984aa91b713fc48748d78bee2d8244ac3cb070d224e0158ba11d4522362428ed48fa70c8c5bc47cd8fa62ab466e82cd199917a61da87cd0bd11f761918b6c8f0b13f43c2476181ee1d823e8c3a105891f2e12e8a288eb31d6465d87558eaa32c41508cb28f8f0e8c0fb42038b7e03ec101479d890a14823cdce9109f11e5e6118aed1aba096c6a547838c2a1e0c3cb4799872243823c1c5090f09075e04181d68f03167c6c48da50972346a3becd291a4e37023bcc5151e111dd60f185f7075638c23b0ca2706c91d762308cd28eb31d546a6829f1add1d5615382a31a891d1e61c87dc8e87004c00580e883ff1f2c0ff46f98026002c37c40f5876a0c0c3e680f48e7b0f2478a47358792041c102473182aa0f6a396c38d076a0c2452c46ed8dda1b2a393c3c90d211c8632a869c8dff0e4439a46fd85f63aa2376c6150dd91be628985c10206081a34ac39f03ea1a541ed46ed937214244d646eb9c3a2ae42c746cd892e06ec2634695983e191c34a46cb936e1aee27e89ac8d53144c34446a592e21a7234bc4a316622ca41338b448d23144c78a80030c011a36012825b00a240747ad467d8a220452339c0a501360072335c56b0a9a108c2c04647818200f400146379c3a0da40fa462d8a260eac1ed81f51b923c5430080c10005187e02b8f0a8c3b00bc2c28f8b0db605ac7f3404d809a18722edc06d082906ae3588ec3035504866cd8cdf024231d22abc50f1f090b862ab83e102d2089c2ed85a0849f15ec170824e8beb04dc76d45f38b26030e06184568007000c70f45ed80061a322f5c00317e517760018a1e82fb000c0be45d980062f6a10ec0030439173e00186a48b8f000c51545c18006292a2dec00314310a4600182908b63000c50e458f8006191a2c6c0030c6d06f600181bc8a8b000c72d453580063972295c0032155149e00188f48997000c766440b80063b121fac0030a890076001801c87c70ae46e8434b9ce614dc22b434780a22f5c01843458276290a16bc0671ef109b613686d0850f04ac827424384f61aea116c5771fa23f820d7c03b07fd05262b485671881049625184b316f5026631a8a7680fb266c49085a51325001e0038b4480b3014c2178f9e800f016403e80070d2e0b0c04c84451ae630945c78dcd0ad2307433e8b208133016403e82f70946001c03b82810d2e23f2018c0511819001e02c807d000e00c46e6814901320a1c6e6812482930bdc1c1837905da1a5c2518a2905023a2452440999b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x36c42e58e750c7e1ac43ba8cdf197e419c32389710b3e1382027c0951ac6017c13b8c75004a09cc6ba8091004636940938d25009e0744342810d017d049e0aa86b503b601bc0e285170c46129c73484c2812b024402f80551b66152c2b6801f1aea09fc63a802500a2369416a82470db61b643708e810b9618fc35e8227048a0234197833107720a140e88fdc8123017c0488d63003e35d413f829b18e9024613b8c75086206aa02fc0951ac6017c63a812700aa008c0228da50122349436886b520b601bc296807b0806145c25384c2824f072c27686d11b21025602f8c75004a01546d9854b00a202540e58da5088a3c0416a4095803e35d402f8c75004a01546d9854b1b4a111416a86db1d020f7c7e48226812311140e8881a80bf008c38c870703be358c0308067003e337c6c88d750f1a017a02ac02304ae01246a8826904ba31d438c8d628093158453d402f8ad601246c84029849e049a011c0291aea36ac6838da5005e31d422280231b22012402a8d5104da36cc6b1854b04c63d7a02acdab005235d40118d91009236940178c75088a341c2a7826900aa3d7c6b14055805235d40118f611b2101262b685671ac636c4039804784e63c12011cdab0ad6341c6d2802f18ea074c2228023005235d45a880491aa2011c6d9854b094239ec7fa82631a4a358c03782b28093074c276402f9b4a01246a8802f1b2236ac2b580910a9e00a46ba827f1e2636ac2b5803b005235d47a98d2520223fc422681390ae6366a017c0291aea09fc6d280491aa2341c6d580291aea00ec048844900ce02d409f8cbf0272337c05e854f005e083c8088d2502a6015404a825d024739a46b140958e92188436886db05aa358a048c03b005235d46d5841d085a10fc6c88d9b00ce0252024cda5005235d46d58049085a10fc6c882431b3501266d2804907e63642024c0291aea148c6d7856104f61dc465f8049007608dc1968235052a36ac2a48d070ad636cc25085291ed5012622e8258805336ac0488cdf0092354409181631b2200a42588da5035211346cd817102a2358c696812e82a310b4130815082e310b412b82711ac605466e38c048053058c09180491aa2011c0488cdf035211346cd802904fa36ac6c88da5085a15ac68381511a4a017434c86e11ed636ca0a8cdab1fe236940558ebb1b66358c2508261120d00a66d58123035211346cd81631b223694216856b0122337c03080491aa215840238d07093609f411b8db3065a152c2c086db0db2194c753805d1a4a3fc40ee8133197e00a475d8d6304c2182c0a881eb02e106a60248e851aa1058e091804907e63542091c0491aa2024466f8dab1a0e31d40118123053e364414d8d6318ea36ac15281a902c615e46d842a598ea358c0288dab04d60a9214fc29f18e90a966cd812b20990a7e6d584311b56341c0918d631b4a1cbc31f86e10e09058e2b68051008e0b3471687090a9232fc6d782bb0be9048e6d5826b1a0e058c6d78549053e36c42b381231b2210c402985850dc218fc7aa8da482470a7c6d880491aa2024466f857d0352048c6cd429f809235440488cdf04de34b20d4c4471ded058e0488cdf02c636c41748a2282c736ac13580491aa2058c31f86e119c1058e6d5826b0092354468381231b360e5c7428d91083a36940298f54824711848218d908093024466f8dab1a0e00bc1338049053e36bc09181a90db5048e63a8dab04ce058c0918d9082c7007c6b18dab04ce15f40b182a50afa0ba4792429f98ea007c6b18dab04ce00bc1f28e810db6048c6c8857d02c63f842b38fd31b61058e20e8ef6824710c482a4049803e358c6d5826700923a0436d8123053e3642091c06b2019012613380490d7a3f8c65f409182c6024463a8449089a048a048c163083a02446a88dab04ce341c017804d0c7206a674081a91b650a967a48db082c702446a8801f1ac636ac1338d07005e058c6d783e51d021b6c6d581ab053f153c2b58582853711146d241638122354400f8d631b56341c0178163059e36c42bd82c90aba10040058e6682c7007c6b18abf197e058c0d5ce691b21058e2b582670a9e3dc46d78fe907c902460798d070ac202440148023197e31d40b18d63059606ac6c884631b3611347994091812231d414d816384e2019436881631e590a6e0488c7501e6358c16581ab1b22118c12ccd9b089a3a120d5cdab1ac6098417b82d70af20bbc13e88e6812336ac6838a170121058e6c8857b024d02461358e85083a024409acd91088e0a1c6cd409184d606ac6b1811f00ee158407982f702c6119c2318daf1b62366c04885910af60aec2e285af028e183c245412788ce36c2091cd9100bf118c6cd402b80be32fc0918c7504b2018400f8d75026a010412e856d0a9e161436c901b00563642091c05f197e007c6ba813501821c746d7825d0a9e03cc01284430436149436d86d905923a042e586bd044e0a9414d82d908c236440368ede80bf03cc00f805f18ea014422181270e560d1a02fc01f1aea018409c803b00be36442308db105c6048c33c801f1aea02bc7e341238076007c0048d74823b0764683405f8076007c6ba813900c200ae2248008803f00ac6c8805f18ea007c6c28dab0246337c3a08db1059a047408c813302de32fa08ec01f1b0a017c63a802b1b22048c66f87411b62) (q (ReplayFast.packedGroup 6 0x35d412b8dab16a22d4c0188f991aa209a463a40299b5609ac1308c751ede358a013c2571b56008c6c280271aea09ac1308c751ac600a465f86410d8e337c6968db0805336cc03280091b56008c6c28f6f1b62159c0148d910896015a014cdab0ace008c6c284611b361bd46d281cb03ba12747f98d24804f00240118dab004e358c1318028804f00240118dab004e35441348029858e31d2013c257004636146d5854d16a2009c7828db10ace0acc01f8231197d009e12b806b00e6337c0148d908013008c6c28dab0a9a2d445a9800918ea011c12b826b04c609a46ba8d631aa200bc0138d9b006236bc2c086db1c9a169c65f803f056a050c59182b28063157c15b90310466002c19e9022804f00c46c88dab04d635d401780231b0a009c2a686b30cd632fc36d807b1c9a3f2c6d740319b5609ac6ba82630061011e043804f1b22008c6c2800918ea009c6d5854d0db61b84726863f00a632fc0268d9b1f961c346d78cdf20ce36c42b380471aea0df450c8d62808f008c6c28dab0a9a011c6eb83e31b6e354401e861d1a0d01360298cbf009a35d40a18488809b1b8431f86d90b96013c6c880231b0a002463a80271b56013466f90671dee36c42be8b211ac5014e6d580231b0a002463a80270db63934370863f009e36447bb8f571b36337c77b857d1ac601442d4808a809f008c6c2800918ea009c6d5805301ae1b8431f808b02323f440274087804636146d5854d1dd6161c6c88dab0ada048a03dcdab04ae09a40d38d50808f0144018cf611ac500be0178daa801300246b182771b4a011c6d580311b2215ac0118d8511f6306c71f8d06808f36940048d631b56011c6a887191a0e099c6ba8f991b6200c46c8856b0046361434d86ab1d4e3d4c2338d2519be0774749404784ae00c40048d63004600e46d290110e32167c257849f0992275a018c123001336ac0118d850ada00246a8803104c235d42918db31b5e011c6c8824300af366c2a88da4808f008c6c280091aa236ac01882611aea148c6d78047197e169c3558ea704ae00e48088d250ada3d4c6d24047801235446d5803104c235d412b80231b0a011c09f8d9114263692018c0091aa2008c6c28dab006236bc2918d7500ae3e3466f4057806236bc0048d510a4635d402b8d9100f6366c09d848880f736ac2b680231b0a15343a986d90e9a289465f4057801235440188daf0a4635d401c8dab0ada008c6c2805719be01ec0238345197e1d346cd4057804636146d5854d0e8a015c6cd8e2d014d01ee03380091aa200c46d785231aea00e46d5856d004636142a690671b6238b47a5805b0db61b646928e4d0b96187c65f874d1b36369409d871f023a02ca018c0091aa236ac2b680231b0a15342c286db1c9a169c65f80311b2209f4023cdab004636145d28377027e04cc6cd8d750e8a337a018c0231b0a36ac2b6854d0b0a1b6c72685a7197e1b642e580091aa21ba480d8a2519be35d407c827b027e1f22004cdab04ba002436d80908013011c6c88067003e35d40118d85006636ac12e8e4d1d021af414a807b0db2172c0438daf0dca00c46cd8f77197e00d409f8008806308ec4928ef719be015c01840879b5609740118d850a9a00cc74082270d7a3934168824b003e35d42b6821100ee0f847e585a108be0b846cd83250ba605143278131100901ee0488daa80bf14fc2d94047803e35d413f8046809f12246cd4047803e35d40238d9b028a1222023c01f1aea008c6c280331b56097411687c9027215ca018cd631b622084814402b9f3236c2011cdab009e011c6c8805f1aa2008c34c86e10a9e10742b58580804700ac02f8d51006231d4027844d1b36369420e80471b2215ac0118f5308c6349466f841b027204cc043402b80be35440188c75009e11346cd8da5083a011c6c8856b004601ec36c8ea71ea6118c6928cdf0056358c10c82750c8e021e6ba877b197d01ee12b805f1aa2153c027841d008e3bac6c8405f9b66013c20e80471b2215ac6d2805f1a4a3d4c34c86e11ed5017e0188c75009e11346cd80471b22018c02f8d6304e23cb42bd812e80bf00c463a804f004605540ec8db30a96018c20e80471b22182c12b8048808f00c463a8449009e36aa018cdab0046013c20e80311ac6011c6c8856b1b66369402f8d5104d213b437881d10db23494753806f010e01ea02fc03100be358a018c0310c7e1b84131804f083a02463af8db280630144131804f083a01dc01180911aa2153c0128031011a072c04a84471b4a36440e88d2502aa36cc37886d90c16172c0348abd07ed02566cd802b02410246027841d0046158453d82791aea1dd465f821700460d0411c8daf0a92013c20e856114f609e46ba8c3f19be191c692821b0db23a9c131856d1b4a25c47a98134808f01cc023405f804615841378a7a80ab119c66f4047809e10742238d9b008e36c42b380551aea09b46a88269004a3f84370863f0e1a337c16f82730ed1015602784471b36011c6d2857d083a0bdc13582870432008c02281d11a4a055435a801d04aa399c2de85a2808f011c12b826b1e0a35d2023c04f088e366c6d2857d083a008c0238d75050e074469286b5098209547e98e1c809f01540118db30a96013c6a882172082012424d827904fa09bc6d28d7518ea358c222805105aa38b436c86df0dc2) (ReplayFast.packedGroup 6 0x14c619585391e5914ae1c583b70da5029e264840f014e0f72294c4c900da149e15c83dc8a4b13fc27d880a8a47178c228451d85120c3c15e40e781be039a24ac495098d039e073808689c314144e3422b85120c3c11544c19cd2419c71c44a192de16b42d584030099119e01b872288bf0b5c4b74403892a175a1cbc019092e41f2115c3a704550d561c58a7685bf06e41aa42b981be0b7a035c06b056313f44fb406b872e01ac1d383c307e6022c248876f1db218f41ee83db02e2100c0cb82b1057212a4328840f0a861a7427e896d1325100e1e184ff09fa26545a5896c87eb0e9c24b83dd07b6039c0cc43f389fa270a1f8c06716550e5e1d381f3011713ec27e89ea80d70e5c1be851b00d6372430d406b8116145c1f183ed0e2a38ec06f8087040e0454088832f00da01ac1948b1b0b5a16ac2bf804c87db146c30d43e586ea2ae426543e38a2e0f2470e8601037602421f0c4fb09fa22c21cbc33d06fb13f445b437794be00721aac1b3003909ee1e0827a8693198c28b83c70c0206ec1f483c715720e9c0888a2f001a05c461a408b874e0f7404583da868f037c1ee40a781be029a19ec2c7218e06dc26486cd00da007406083dc86630e1c02fc15712de14c402f432f802a002c0cc4325806e3ae2171c2af0c2a0b62170c3c90c590b7e073801c85b3281427e89f085af16b42d5804c85ab38dc195424387920a241d382c709c6090c0488095158a3872168c31105120e742a082bd0abe29ec2f184ae859f1d0c76742cd86d228ba163c3a717190aee18785e2856f172403c42af855e281a159c15f003907fe0ff85ee855f14244f8402b80561d92152d0590c4607c214fc8530d822fba14dc4790f650a1e27f8a0684fb0f2439e86010362024213dc5bf08e642420f7c3b7071a2fbc17d8e1283b3124428c84c6811707bc0c6827302a2022c03681d883ff07fc3c984fd0f0d09d613a8714848f07cc861836b06d2038406d824684db09b4863817f02e603fa13cc5bf161509d628b849102f60634139875b010e007420781d884e7145c24881e3040e387431b808706f23d3a023c0f3050a011a138c3a7213109b63ff90c4849f145c07f8207049e18da12cc51707d20f1c71d871502a21802127c0db010d092e24b81bb02f23e72123ca3f01fe025410240ff820603fc00e424387920244102423f88f2147211cc05703e108d61cf83c7024508c63718e3b0e2a05447dc422d8a1e3c2210ec00709f1086e20984150a5a002c200421988024232097c3a707ba037c1ed80e7025d085e2448ed4842700ec03380b284230e9c1ee815107b5083e13f845483ff185411f41eb876a07fa0ecc517213903e607c80f7113506f61a6868c805f04747e180c8805700ac01741ab82e604720d4c1e314f213e20bec28f019105c600e819301be07d20b1c3731c65054e2b0827914f500a60998aa8804700a4011401f8052007a0a8c0290c8d04d601486f8826300a4339412f80521c9a093c0290d21048e01486ea824300a434a411d80522952001c0290005043601485ec81fb00a42f540d78052177205fc02902f9029e01485d8813b00a42e3409580521702048c0290b79022e014858e810f00a40de407b8052151202bc0290a690156014852a80a700a42c6404f8052149a026c02907e90076014801c808f0f04710403998f600e46ed825b195500e6134825d190900ce74b8e191c1900c61c585e8805f1dcc65a402b8eca1dcc3d740298f0a1e0c3c840278792235a011c5451cc5007e29a8e1a801308bc10e40019b56008c6c28213000231d40118d8500121b6c7268da50daa36ca004c0270b1236aa000c027001236ac0008d9b089636946c8801f0de236ca00fc0090002366c2258d911b5600ac6b1856d005235d401380231b0a1b640178a25005a32fa000c0011b5e00a46ba802b1ac6007c6a88dab0ada009c0118d850e9a1d1465f8cdf05763bfa000cdab0056358c2b680291aea009c00480231b0a15342c28c3f0db61b6466f8e4d00c2169c65f901b026603046c8844b1b363f2c0008f2f013900ae0148d75004e00246d580231b0a019401585650ad636442258d9b006236bc22c80fd1aa209c479640319b560024015856b1b22112c6cd8da5004e008c6c285890db639347bb8cbf006235440198ead1b6500c613881a68057008c6c280271b5600ac018402f8046361401c8daa8057009c0048dab004636140168033197e354413881a71b5e00ac22c8d9b089605046d289b91b2100ae01380231b0a36ac2a680468053009c0118d851b5615340178daf0052366c22c802b008f161436d8e4d07e236cc24e8da4805736ac2b685670056358a014c027001236ac01180291b0900be2918d51005e36c47cc8d631b5615b40118d85006600e601380319b6623a46d2402f804636142918d51004e36ac2b3802f1b361d3465f8fe513cd00be01380091b56008c6c2844b1b4a36444f28054805305142258da5137a3642013c0271b5e00bc0148c74805f00bc6b182571b562d445a9826b04d235d40188d50805300246d580230052354413382c71ae900a60138daf005e358c03280291b62095c5a8855f00720a5c11b8f2d0afa364415784670f620b9c66f402f9b56098c12e826118ea35442918d74805336ac0148d75005e358c131825d18ea148c6a8402f8052))) (q (q (ReplayFast.packedGroup 6 0xe5c0df41058202041400e447781e609ea236c5a5141d09d62df8d9880d709d427e806b0c2627da13ac4fd12ea13f403583c10b7e181c38986310cca11dc1f480f304ea11b223bc6170f8509d627f850108ee22dc045887504ea27d22a6c509141d150628488108a53034c41d45258b7e233a23dc509119911e674b86ec88e7142441b4467871a0e444a142fd8996161216ac2fd02320b521f3c3a707cd0e7623c854c869303e417142138892084a014c0610051028608c80a085af10e447440cd84c203320d4c3b3076a226a035c2d700d606a445b89750cca18344fb41a983520b5e03582b189fe27d2146c5bf071e2c2a035c47300d613f44ba41fd8a0213f442d406b83fa01ac158866506f907f630683490c1a0a3428a87c509221de40cf84c3080e03ec0fe428d80d60df2145c28b051a115a035c1a907e613f416b834900d613fc4a181ef13f101ae035907b10ed0b5e0d4834909fa06a41f982d709fe145c4a183390d3a01e43e286bf0b7212441ce42d78352154443b41a9835218341f9851709fa25d416b8501109e07bc43c42d78766140443c8bef0e2e21c431a896d05ae21821ced0ad08d106a628b85f703510ce61c686fc84e7145c24882730eb6040c09b823884e7145c13980e10c6d092e28b824b0672038406d80ff010e081a19cc51704960e74127c0ff0c6d06a671d8dc90672093c0d485f312dd0e761d1818b03ed0ce62a1847906710bf64b382fd12610ce607c847b0a4a0ce4233839d05fa259a292c47b0c1a237a23dc0f905aa0ce607c851b063a0ce2233c93312d50e7614d891285ab1cec184891c85a300d423340f980d60d7c07c401b8b0e006a07cc06b06ae15dc292806b0c2615041e28311051203e41ce851b0916153459e8b3b06ba0e1c16a82d108f63acc29482ce8aef14940358541078a0c441ce851b07c60fa41ae857705a2122c3a8452580d603e430b85248a8301ac1af85408af700ec202454180d6184c2d080f90f9e16b41268541153a097a2a0c0f9022a1f343f544f39d0a194415f448f8b5641f223dc0691cc9028600b80a10b3a3ef200dc5f900350f9e76c82b885d30a2c064419d9b3a356c1308d6a82e30a6c4bf40f980d603e41ab8171033a0d745c282e91d9e01b403484c885d30c44144839d214215020cec3e7033a15ec1ae847a82e3123c07c806b05d20a24188810b0212146c24584790cc60e741ae80d71ad21d445cc8b81057903e607c811301f21684035866310e62b4c07c887302e216b428d848b1da6200a07cc06b06be13cc2d08599049a123c3a580f91702163e03384c889e701ac2d685a10c2e093412f88da891f0fa403540f980d6185c2d083e911b603e4508448d8a5a370a1a6c4f30b0d0ba6035835f00d60d341e2831106ae0a242d08617073a146c05c848f0aee123440188db04be0ba459345778512079428b85870982130a247c19d07ce15ec23dd05b14c50d3603585770b1e11ec28d848f0b5a168405c8171049a365412f834d18d611142d345898e52368c2528d7a8aef146c246806b0b12198c2bb45898b42146c05c85890b5b0f7c03545a7908e142c47b45a186ba01aa2c7c663022516360f38e508b1312341d2440ba0f20b020b8c06b0c2e05c216ac3c5073a06741f382d51c6e38d457b840a85ab0f141448253033a005416a45239a1e327c0e68d3c82e305c41ab806a87eb114429187bf057d0ca624883f482e3078c0358613073a146c0b8832905120c441e2835d08f2122c59e83870f8a3b64168832b1c6e2c9a2c3c4f10baa0e1a194c1710a3611e41944585803a0ae4064434989fe13f44bb417180d60e7428b83c70cc6180455c80e7037630d40b8804306920a244824349869201aa2c1c4450872323a2b9c491098601c4784456d86060c2c47343298226122c2b942d78652124458d856d05ae103426145758a0215c2035c50100d615c627e88748adb12441d48e1b20ee065a2afd0410581009e14480268ab70fe4228442580763d120dec1bd0ab6108c212455b9b1610f463441bd9aee35f42188c6681c700ec02281e0814f038c3da87a902ce1fba035c3a700d6029c0de863d030607dc06f82df0ef115362398806856b17e41448894837b01ac0de860d0a49029e03582b5014d135e2968404814f15340de806b0a2a029c26b454d837a1534114851b091615b426bc4d70699152e0348e62869b146c247847b1b2506f603583a7037a18f43bc82b503060b7c06f81f6856b1de428a8491098601c4571863d074e08a40bd817084530e9c1ed41bd874e08a40de81b90a9506f6035822909920d3403680670016157c734851b052a123c00083dd074a11e41ff82b51a3235646358d791a9215d42ad81bc8abf01ac1d38a5f069a152e0d982b903ee05fc243c34705bd0d3628a84c7092e149a114c06b074e146c2af857108f2121c1a683db0a2a2a9c3118d79212e31ac6c98001052a130c6c383f50dae0f7419686b902a23a041d282290a950d366c980010a2a131c2648d1907ba125c7349059057235646bc8067069a31ac0e8843b104d15c603583a71d1e15c41ed457788f215ce07c8cd48ae31454053856d9cc6103c0318452814f131c05383f48abf01ac2a8c6e30a9b039c1ee4535837206cc29a454b856a35222a2c0c708ad01ae035854389fa201a29ac2b91c75) (ReplayFast.packedGroup 6 0x1bbc5b4870e836b0b2c008819f8592007c26681b480230aac37787170c6a00441aa819f06be259a0cfc01106461bbc38886930be20ef40cf87348023183c00f801110c6142c4c942ab855613f44bc42cb89fa2512155c011110a142c4fb428f90da198c43f417187160c12017c871005e08c43e2402f805e0a3c27d8171140100be14784fb005e20343f28bef0e2e18d43ec835f06721fda147c871005e183c13d87c4850b431c8628369105d09ee1e481e50bee1c546e48e3b075603ac1478330836b0d7c4e9402f805e13ec31c402f90e2004400f826d0716258c27d802f129a24644a3893d124e2fbc2f8827b06460c1438882cb06a100be008826d036a25ec4f4802f0a1227ea0dac011003e25fc01781b5134e14244d941b585f60e2c1828a030a1227ba017c011003e38ec065828505f60e2c19c869f0d020aac4b7401180221cd408384e9036a06c408e802f0bba007231ec6ef1c220d5231cc35f138d18c619186fa86a7213c1a9885085cb3cdc172462da10621d2310c8ab11a21bbc462447b88f622da294c529107e225a30fc6d108a517360348b0e8483014412d85cd048118767388f4c885710ac6fe45e19952317425c8c988b630f2457a82048a730c2446e406580ca02c2271cd6904ce365217fcf5d05fe0bba23bcdf5097234e217fc2eb1c6e38d42bc85b08537027c2f041eb8e8e2b920d6c1ad03d5007e00f82ff05350e1e4c9850913350d4e23b90c682af14641e685f903ca0b1c1d384e3127e0f940fb838700f23cdc0ab401f85fe007c1af8990833f067c1a942ff86b6007c2d983571055007e00f862c853716cc412401f803e0d6c2d98822830b2624377895e809f0bfc425401f853606141ad801f009e16cc2808816830b0a6c0c2853906b6187229cc61f06b6426c29c85b3102d14e61c785b3003e20a4419853906b2207230fc35b0c3a0a342d9801f102e25bc71d859d0196207c6dc88330dda2ac433f461d8b6620e20c2c3d107d905d60ba818502ea06dc04f81e08a7f21cc76d453985fe0c1215bc0c709f2126429c853f056d0a6e30586210c3a182c30f835b053518b627e89928c430d6c3f8461f86b6256a30ec60f09fe266a307c35b0c1716cc035429b853618344ce45eb876a1dda159c09f03be0aca131c5eb18fa372c1318dba8c0f142448145f5808e2a1a2a8c4330aa117be007800b039117b609e8fb88bd717ac12e8269190d17ae6ee825b1959160e66d84631b1910ce21985830b8510ce219843f0882324a2f4cd9f18e2074c68045c799fe33d40e88c528b4732845da842d192d15465c88c9e897b011420041c180e20702239c00d172911c6051809700390cde2a886c515f50aa65d685c685170a2c27c4047808e29ca0bad0c702ea03fa023d09b008d0a9e2df847081df2f3c077429988e639ca077c0ef00f629aa0f6c1010b45011e0238617139506067778fef028d011e02389f2810f0ec41c683d30d3e059c191868f0c9a07b419a8337054e0a6415440478bd626dc2f688c7046228341e88181008e28142f8876d034a1bbc4cc87110ede18bc25e89fc808f38ec06d8dc912a61e2428b80871306081c2df85e9008d17b64a9838d07a206043068a0d165e26da2f4c2fb12a511c657d86c108e106060c089f28bbb05fc0f841818bba180c30d89cb0bba03142f48181213617aa0c0c3b7030217ae2858880860b0edc5be41819216254c182838d0e2a06040b0899916e226dc19183350d1e1d5a2eec5dd0a12282a2f4c36101891786049801c8bbb183450645d98182045a02bc4910a261a2439e810907c6015c535823888e311c4399405580aa0b022ebc36d051e20c22dec5bd082517561d1876702f2174e08e81f4899b0ecc19184cd0671173e53390b0818b20d430a80c48b8f414416245c39bda381c21d8ca08b8339cc77b87de8b7b176c239c5791cd20bba1bdc37b0685048e1d38122818b11cc416404f8bf20f3428c804f0dc62ae47dc8a7f1b7e173c06280788b671684158c60d09fa0ac22d6c1a50346228a2d3cbeb164607022d0c4fd13ee13f400f89f1135a134c0c6c6ef034a06322a8c1a50be212f216ac3031021039616a87fa809f0e9c072804e890312044ff404f8dc63ee46df804f03ed11e6285888488d30e84144877f126d06362f890ae81f30b8c00fc01f00d713f4416401f89fa01ac2d3855101f2007c28a860d1cfa16e41ce86ed07621f140c684912159063623383d70d3a1afc234401f8aa203e42d3857509fa007c04583ab0bee078c2488ae31c36065c0c684a9219616cc2c98ee70a2e16f42e0401f8f8a13f42d3855101f211e400f83b7076226ba00fc4fd003e13fc4fc401f8b4e13f42ba855101f2119c1eb869d0e16168403586070b72007a2a8c57500d61e242d6860d1cfa170c3e285150bf2078c2a845ad8b5a01ac3c485a709fa171c4a2838d0b81171e27e85750b4e16b42e3838d031a2b8c2e4c4fb1279171e27e85a700d61e242dec6ed165e22da23cc5bd08ce0f5c34e865d08f222da2e0c5bd11761f9c4d745bd876e0ed445d45ad8aea13f484d82b0831b0e341c5891e81230ed43f3401f8a2e0f245718e1b0d9a15cc0c6801f01220a3c85e83628b4f13f44e185a189fa13fc30b89f48b0f034c65c45859132169446645778e8e365a06ac7ab01aa1eea2a8c7790ae6)) (q (ReplayFast.packedGroup 6 0x58c250408b9c6e117a018c35b00620e1c30a80f480630d7c045836105ba175c1908031030607cc86184af06d22c8c0208edb04a500c607a808b05ba175c1b08321042e1854308803106060b3416a82b6860703d430a8352806300c44e94217811612c428983c90e7a180413e8217171218740ed8451008207c2018ca0f10261bb4018830b122100c601880fc85bb03d430a808b025e397c16e82cd0dda1f4c1de42dd81ea397c30a8611141e141450042d58dda1f4c2b8817084fb144c13e42cd8dda1f4c46642b78a0a202207ac01101ea2662121c0110c0d03d61af80f500221eb20d8c01112a506b60088509116903d60d686030c3603e40d6808b036209ec008827501ea15c40b888a6836300440458243118e03d407c41ad8022282c30681fc81eb00441c581ad136d022e71280f512b60d7c0d88e2501ea0b3404582b70fe24304490408b859a022c71280f505aa0b7414f889c85bb189c101898c85ab389407a87f0859b06c43088e2501ea2672045c2cd0362184471280f50116185415b899f2182248a045c1b10c22389407a84b10c2a022c45042cd8362389407a86150fe508c60088a0a8363004407a81b105ba09d20d8c0111331055e00882dc81eb055c07a8121096206c416a8303046203941668183140205c44d8430381ea055c0908231059a060c4e342318a0a08c2166c51303e20b341ed42d581ea055c19682b682af004411882d50fd20d7c4b2895d02ae26140b883091236397c282897c82af004416a832d046203d47dc81570a0a25f429f90c285ab08c42ff80f506560f4430d801107663ee4079827506061bb428283390d3a1a0c03c85b91dd227f472f8952846303d4196823105aa048430a8611056e25844b4898b01ca05c216ac011130608c616a80f5065a08c409086150c22274418182b7141e05c4860892a856f3b540908513074e014c1ee8e5f058e037c2448015091e04c41f2806d06c20c7c1fa41b18dc606c41e68fb90bf2144c0f18a2f0fae430c15b423185aa03d4182823100220c0c0fe8171053e26aa118c0f5002208c4505430586a200441af89cf00220c121a8c01106be08c44e64305853e2702046c41d01190b5600882d50fda18543f442d5860a09d430a86110fea0b540b88814860b03d413a81210c2a1ff207ac30506a203d41ce8e5f0f7a18444678171115103d607a8305077b141445f439d8022231a182c0f5072a0c141a8c35f01ea0d2628489c286570d7c07c42758022203a07ac32b130e09d4195838b069203d4466434990220cae1958615066300444c1432b8c2a004413a88c700220e2c07a880e84eb0d7c13a42b1802227f213ac0f9047f18544e841fd8022283207cc011139501ae1b4860080130a241d0846900120af2008c60f0a0201ac008886280d7140403584ff0022220a035c61707e615dc035834901f20d2426983bc80d70efc280806b09fe07f4008832b103107f6280835f03fa09d400884ff10da18f443241fd80220ac427f888680d7185c28085770a8601ac295823e80d721ac008c2b1066201ac1a8839d07c207f4008824309fa0d6c44e43e187c20d261a4827487c307f4008824309fa0f8434388ac873b0ac41a881fd0022090c467435184ea15dc55086ba869318f437641fd85620cc40fe427580220d441a441fd873a09d40fe439d84ea0e742ba8822873b2b6c13ac3bf056204542bb851b09160e7413a45878be226b22bbc4fd056227da2bace5f002115c618488988a7b2024184894a8a4b05ac43d44fb95e2294c4d144e99cee21d40678940899b3bbc78f81f0840b10541b3806d0409123e04a820687db3e4420a83c380da051a1dfc3510c150ef631e88288773149444d43ad92fe2fbc50043518a020d421cbc5bf12cd0df60db81e086ab051c16080a9013e08da1a9c9c70a0a27421a8c57120f60042120c02504810aa682c82a886730e2c29e402f876a00ba013c1e5004d0cc60e585a08657072c2d942ab8bee123a0f3c1e7072d0a46195829080230d7c00842878a0e27fa045c98f132e2a844cf401189fa270c27e808b002213fc4a1408b89fa15d485985c9002300442ba8a3b01150046155860d050e0e340088305835a1bb2008c01106f90b960d5871485570aac04542cb954226b2155c57521660fb2147c3611221042e55086ec81fb1414460402f87860efc4b5401f8a0e22fa008c01f0c26007c1e68519002200bc07e88e1055621da07ec01f005e042c0c180fd21860104257410b80220e7428d848b051e0aac085802f021201ec00f82cb01fa00ec25742cb803e004403c87030b6a03b440185768557183400f428f9f72007e017801f0bca0b8a00fc02f0a36007c85986870c3506d62d289d0803f0d7c00f419f8a12220a00fc50100220e7428d848b0f6e067c43586ed0c7a007a0cfc0ed10b2161c43c401f8c1e218a008c0110e9e00bc123860f0dc606c41e68fb90bf207941af860d075a0b9403c4011802217fc28d835f0c3500463768011003e067c280802f048e21443c483530369067e2808011005e091c0cf828f0c2e1794434419f8022007c017819f03de06d20cfc247033d06d612385e510b9067e3c4887c803f0044017801f0bca254200fc19f05550046017824700220b2400f81b50596140442b86170c7a2132165c01107720b2400f8323036a) (ReplayFast.packedGroup 6 0x13c18982dd067a06ac1c581a9040622fc3ea897e84070c5c18982f7031a013c20a907b05ba06ac10184071dea06a419e838b08de0f5434e86bf0a0e210442f80fb08d5080e16e8203037a4104126861504e309c414385050f2e241a138c8830a0a21ea101c9db0a0e21ba0e4c967115e080c4e4404f809e061c0bb8189082a076c116818306260c640e482dd12ce272445786110407274c10189a0845b03fc7ca41c9809e076c1168414809f013c20a828d0f39013e18c8271001e002c20a818d03c20c4c0278e1b0391013e2f28ed50bda05c4027896713762724149c9d3054e2682145c381051509c620a8271051b139c2564271895a0d6c0c681e10a42050c09e84ef05d20254248827106320b7413cc61104030cf445789d313421f4c4e4418d828a105483d831901560d6c77a82dd1f2213dc4dd417180ae270c30c835080af080419e817110ea0d5c4fb80570ede27aa02bc353018a015c4f884d103190806100897506a20e2c308827913ed08061ab89f703de09d40b8887506a20a3445b82e113ea015c4f8812f12820c24100428d86ae27dc02b82cb13e1015e02b835713ed015e146817110ea0d441db8293116e1dbc02b833d12ea1a944b64293851a12441a8850f0c2a27d43908798851b27ac146850513e90a3630a83508403161c30241ef86a20d5c4fb8201116e41fc4ba828d10ea41ec0f78940851b0d5c4fb8351040222dc83f828d12e9080610089eb0526141c43a429386a20d4c062907b0c2a119c04889ac84030d5c4fb8351040227c4248850f076e185432a89f50d3a14344b6829310e908061a980c506a2080437f834686af18441a8435386a20d1c1af83510c22270c1ad833d072a27dc1db83d70d3a14144f5817110ea28ec4f889ad0e160d4430886ef13ed0d1e30a89f482e30d4430a8170862b389406243118a4a0cf215bc04704610a4e3b7833c84f70edc2e7427584ea09ec40842758bfe0ada127c491092e0662123c24701f2185c11842478c3208fa068c5f101a106ae863813d1da9013e12385e506b6013a09ac1350a2606ac0bf824e84b32eb42af42359252096444c894f036208d442a80d70c2a24c43088957086e256204cc6ef01321c5a12cc1b1129e18440858958831b0634376424390aa08d60d886150a1a255a104c61303f9046e6388cbb0236336a0ddc91d0b4a25d20c0c8f10a0e2112090c95908da27da086c585116d041e31688548207068c0d288a881af040c1e385170c0206ec55c839f0ba6041c08c83c70206145c11a8ab907d2198c1cf810d156a060406b80c1041207da086c10304b2048408683f30b6a046424584871b2d043608c8103078e145c300812101ce04342458802821b043409083110661060601b803518690436164811902060f1c28b839f145e07d2083c12104e9040e1ab810305c600c4090861306ce07f419e876d0dd9040e725810d1f423e8c08181ab020d043672580db01c241ec0908047012a041c7dc8fa302aa087c49781c500de04340a1835d06ae06041f985b50072090c1a9410d808e053418a811500220fcc2da853a820f031472580db01c241ec0908107020604dc0868eff01fe123c149852f080a184c22a821700220ddc1a383bd066e0e1a247c3c7091e2b3c30080031f45123e1e3839f09d616347d1448788ea0d42241cd8b08c6336223dc2dd06c5117e022840485670774159427788c6363a032c27700c910de3778e110c9510ce09080d2802300443d24415802217d2023c011008d031600880c480b3004402c43f580222dc21f9c01116210f8600886ac87b300443c743cd8022120a1dfc01109c90ef600889a4870f00444ec4377802227721b3c01110690d4e008890c86a300444f943498022277a1a3c01113c10cf600889990c2a0e1a19ccb17182e12d45f8432b80c222f2182c0c102661e8a181c28916ba38ba069ce250359034630487110c5e12ea067c0cf1086034c42440cf819e034446c42fd86d23ff216ec011009e0b744f942fb8022220216ec50b00222204027c611009d0b561b384151f22232c0f0404f8c2a013c28581718a1a27d2027c2d510fa41fc44288630dda217c0b88361009d0b5643e884110c622143e986ec859b01b47df42c78b3e25cc00042b78a82201a13dc61504e906b613d81ad050b0d244e8427b835a185407c41f380620a1417141ad80620b8c0dc8285037206b430a827b03e611ea13dc03114760b8a0f9c1c7076a1cb44ab8a5707b2141429e41ad83e606e401882e304f61a8c51d81ad076a0b1a13dc61b03e7183400881b900620b8c15b827b0a2e06dc0f980f1063a1e946b842b783720ada163c011058d0ade0088669118e295c15b42c794a6197434e863b12aa14144a442b7802218ec4a941ad802206b446442178aa210cc10b85c3086e37ba10bc4430f4d07ce0f9801111c507ce00887f90fb60bec3f441b986be014a07ac17303660782045c3a709960ae415e405380620b8c163805300620b8c07a81f30c3614d438a8e3b099205cc15c81b9011507ce01882e301ea0a2416383a70a2a0f2c1a68487098d014e77a8053002600541bb848881eb00c4171833d022600c417182c7074e0d1c16f84c91c2a0f6c07a8a5f00ce00c4171836109120c7c77a83a504e906e60dc806d099103d60bf817305f9022e20880730116)))) (q (q (q (ReplayFast.packedGroup 6 0x10e40c242d388fa0612168c43503090b2e26a8184858f133c0c242bb8862061215bc42f03090ace2168184856310a40c242ad884e0612155c42303090aa62108184854f107c0c24293888a0612148c43f03090a2e37984fa84b30e0c1454219886a08620b9d05904b104d60b98134851b0464219428783e200dc35342839f2207ba13dc31b005a0c7a13bcea5045d09ce26d818484e301a4179424789ba12d42598d36847734cc26e84b71bc5033e11780cf1975020e041818484630044039c57d00e6143c72c420f8616083a10bc21711b20c244774217860e0c2c496420f8602259a0aec10505dd05660ac815d041106560ca80f88413078407c41ff8be6115c063814683ef148c0fb81cf03a6316a0fec3b9034628220fbcd0f19ee074462b41ef842e11540c240478c2a011a0f3c409030902160428184805f114c0178184837b06f40c241d987de06120ebcae916a906c630c8010835b12443c54185830a14244ea4197863e04bc190418593c605ae30a801082c73b54008415784e63bd206ac52901aa1f02091cc49096e310a07cc16d0189034e08c80d280a741ec712805281cf3bd40084087a016004203cc5210021017e287801080af41fc008401b8c2200460ab805703621b2c0d6836700360e741dd832300222da432f8e968023055c02b81b107261b2c0d6836700360e740d083bb00220c8c19883df078a184c0fe8a4f163e16e432f86610d260d3c141862480af004410481ad0d960d9c00d839d03420eec00883d102ae0c8c5278b1f0b72197c33082470d260e541a7862504760b4c4728330804f142c0b8401b8022035c17d83d10a1a091a008c157035a0d9c36580110662006c13a802700ae07f43b6878905b1015e0088331003609d43a7802782ae03e41c586cb035a0d9c048839c8037055c07c86cb076225b434e865d03de06b41b386cb02ae03e400d81b10612021c17d827107560ec44b686a10cb21a7c347811900220cc41c58323065a0f6430681fd0eda0b64585827b0b76009c158816b0fba075c19a85df069207fc1fa896f0d9a015c0fb8d0d09161efc1074057833219c4168848b08a9009e1d585f7079207940cb8e1b09221b94865805f02f6100c148401b80220cc41e481ad06ce055c365801b05b21db40fe85190c1a08c4286850505f6048c158401b80220cc414483c903ca055c1968517004e015c118850d0a0a01e417d82b103b20e9c24880e70606006c5fe878b0309015e306802781f2055c008833107160cb40fe861b161616e402b82fb12de0a241e483a9069a009c2fb851703ca16ac15581e7002604240b18e610a6100460ab80f907160b2413b81fd00222c2a13bc60d04e309341184157867a055c20a8274849b14240b841ad86be06b20f7ca53073906b60f781ad04e907be1af81ef01f106b60ab811901f206b417d80578a16015a0f7c2b70a1207ba0c2c2bb0589054e30e82fe81b3024c159402f805e054c06c8185193106360c685ad135108861108b74845f05c446e85a5121d086622d8f770c860f32108c219211a011470d4167867a059c1884203842220c20eac3a1005a08bc1bd82bc832702ac242814e830b054c2148ca282a700bc06c843f084e326a06cc443088210aa017c5a3176a11142178dfa805b10543088171005a00bc189831904ba0bdc1b2869d0e16185483d80d9141211e418985bf0309036606c908d075a141c84240d9941e143444240bd805605c2027c45902e100b6308824d017a143c289802d0626045402781c3041500b606c8313022a0a540a2802d1b3104e613b8cdc81b30c4c08a802f1b0100b608c813f027200b205ec31306320c5c027824d005e054c29081151b0205146398485216a0d8c6d081d30876340c1a0879711f900b665e8cdd005a116c05e80d90c8a1abc7bb8da882a70c4c08a824d0a420514105402f83261484101824d06260c6417b85110a1e19f40a981d504160ee4504802f0c56197434e836504bb0e5c4e9420b9b4231cc0e88d2083ab013c0e141538272064c287820b02a63d4426c8203053a01dc189867d0a220584126831706321ec400084f704ba0ee4504802f058e075212ecd211b1e36a46b0825d0d9d082e18b820b009e09c2105c20b027e064c7cd813905d2080c18983190c220f3c143902f05590a1e1d0803b11720d0c16283270aba11c4200420b8326080c126804f062e0c640b683631dea07e20c9c4851d0a050c0a2824d20f6013c105816d008a188c83a84a7080214bc28f800705160b141b783a109f2064c00c8456841712140a1820320f6013c77d83ff1e8a3a1428f80070416386c0e1420b894e16dc14587d08407013c0f285131daa050c09e84851e2a081c1058e8506ea080c1548f45001a36fc24882ab0f1509c618c8362849b013c062423d9b3a08f470184b71a7508f625984b51a7d080e1b48a6e839b41441a1855d08bd06ae1c885ea831b16b40d088b282db171c0b681cd03a6346a0b6cc6d039e3162027c16d082a41ec027818d062e0c4c1ad84850c2a114c22a87690bc609c20d4c76908a505b6189818d009e05c418c81a9138e26ec1f7907b10d6259c18b88f3035609344d0823d02da0cf43b18d5482db05b41018d0918aa111468542038c4635520d5c313082a0c640d48967139226ec0b88611052506a61ad841520f6) (ReplayFast.packedGroup 6 0x4ac3cb822e825704ac0a982b3057632920a9cc9d052637fa096c0c500220d8406781b106b611ec13c412b9956382c15b8e00824717bc07181ee821f043c6528c9505b232aa087c10f1be20a4c6fb410f85c2061470540cf804e033a078c9a104ba271c4e4833713a503b60088ef50469033e06780e982e2004430a819e819f00440788ed4819714bc22b40a1836200b4045c931036a05c2041c38f071a2152034cc6d056631a2014cc6f040a31b200ec01d005235f41538d8a80530b441588d76803b361c6bc82ab1b29002600880ed02620a2417b801d0012144c10640098052032c00e800901da04c41448253018a11bc17b828d03ba020c0458069189604b46288649039e197462681fb075e2bd2034c08b00d2094c06280810ece083a045c06904a605ac17b800908de031407681310512007401480cb051a077404183a101420d0419d803d1c2e332c15a8c4f0d86123413281d11cda083c66185cd02f2022a041c077152204b41e586490cba0a2a034c25306c500a609883dd04a1007607681310512094c17b83630742007415e83410f8e094200ec08305ee046412980c5026203b414483630052007406083a102da0d0419d803d1c2e03a404e876f00da0734228401d818205ac1d0828900d2080c0878a3300360f242468e6d11110026008825302320bdc00e80cf01622aa40068123153a2e1400481308247094c00e8119019e2aa46574111831a044425b84b919d104462b78cc4819f0074033806104a604642cc80cf15320b8c09880ed02460a2412f81dd051a068c31440cf803a094c08c82f706c604c40768289152a02c47f8858e803b020c08c82f704fa0074287900b100609c43a88110803b09f4129811905ee0b8c1b180ed02620a240ad8153025604a4067801d02472074185882a819f1784623861d00da033a00ec1290256094c09184d1003a06ba0a9c2f7010609f412980ed0c3e0d8c08c815302b60c2c3ca882b068207da0a9c2e30c220bdc076828903be0f240a9802e82b7070c034815b025e11a457481c4831b33ac67884b519910076237827d0182020c08c8363003a063c0c88ed2803b12b4257849307f23a8400e40cf87923b3a041c0cf05a6020a067c18d042e033c18582c70a0e2122067c9bf0a0e219a041c0cf053616a4062808318d50b1e10b81ae831b033c1b18011053616a413e80c505ee3b54041880318d61d9c77a82d302a2063462c42178022033c1b1832d093616a44e282171dea0b8a10bc5a9019e0314041829b05960b3c64f82d3058e0a5410b42cf85960bdc36442c7994e31e42ac82230cda1bdc2f385d1195108361e48af50419002600483628537046406780b8851b22bc185889084fb0bdc1d2425f85ee16c2129c35f01a60946107830b004e21aa107c1710303142c42540cf841e16a40c080cf0232196c657420f830216a45cc420585b2319a0c0c35f01a6033c08c82cf0301077e48888ed154222420c0c35f01a604640c080350e8602d20c0c18106be033c0eec1dd01ee22ba0eec30b01ee22420c0c35f01a6313c08c82f7026203b40c081dd19ca0b8467641dd830a0a4c6734181851213cc3a1836904a500c601882e282130d8404d40cf819e0d7c1b080ed823215b410740cf80220d8439e81090792431413e86a9051a1854067820501d904c6098830b060e24c2098c53911e503b61af81190126122401740cf82320bdc171800f0262060472c86d10c3a123412f828901da033a0c0c00f02620d7c2ad861106b60604185886b0a1a27420c0c18112220cf431e88ec835f271c1858906833b11cc200411181823b3c1f18110815f02bc04d417da14a00420afc49d0daa39141744145890a004207ecf910bb60532078c0110a26050c09e863681a30b1c0f380d08193142c44140ab87360e6442a40a58b961b64545409b86be024e00881dd03be026c0498f9502be0bec52140938136024c01d83ff03ba077c70d8f91013f1e04171409383be12bc04981df117e127c2c4409b83ba004417f82e301360c0430a87810896112404f8f95060a396424680bc813f00440ef81dd05fe0b8c3c08449095e1b44000861101260d6c04f82f7014a33fc6d18d7b033a129444740a5893e12dc452889f0c62230204fc1df03ba004404982ff01560b8c052809f06ca1a7438586150f0222a431084490dde12bc07e409f915e144c371827d01e209ec107825d1ae1024e189831903be0044049900b0621024e189848906260c6401d83450e7e027c18081df012605040a281af08023a141608759095a14b42778493053605f4064825111723a9416e88d48633027c1898f9105530c646c58d9d055235f204fc1dd0022132436880670c2a0d6c1898ef51ee6105c7dd852d0912123404f814502760d5411b82ef0f9a3a943ac88d28637079c6c4431986320acc16c8d76863336241558d7a862f367425b8d1c862702ac13a8301004e21ac425830b0ec10c4601d8f9682fb04140be430388ee37a2180c011060203660ef83db06d607c40a080db20160362180c01103be07c401a805303ba00c459182e3016a0bfe264844b1de9083e479820f04e90bee0ef81dd0022057c2898601079221cc7ca415f8a2618041b98f95013e04ec07f900b02bd0bce20e858085d310741df408f883a023a0c2c43b03090b8621e818485b3)) (q (ReplayFast.packedGroup 6 0x87425180d5088e1b445ce82630286057c1128bd481ab13ac27884c305c6036c26f826901aa2452070c4eb070a13d4278821d015e072c26384eb070a13d4278821d05c61e042238b4114422cd40af8b4e81b7305c5f884b31865035609288f481270044275838509ea13c410e80d5089a024c24284a306fe0d642cc834309522b7a06ac093014f0cb4275838509ea13c410e8b4114422bfc5a780a704d22d12053caff0ab20094113866f1d023a0c36d86d5166a111c5a286f11671024e00884f5070a13c427580c5043a121425183830bee029c04980d5159a075c05d878b058a13a452e40d59682074c5104093802213d41c284f109d6031410e8485089611340498ac901c1024e00880c509d6128c1c1838506f217dc27881d701761b9c01b878b0032055406d82c5024e0b8c04980d5021a2a02053c01109ea0e1427884eb043a12140888acd095a029a088c4a307060e1427585f709e2075c05d878b058a1d1c5a440e182ce2b32049c1a315f1019683d8061036201941b140758022143c731811080cb01941ee80110a1e01d4124907b00c20e9c09782b9092e2c54263406580ea41ec030824904560e9c032826f0a3a1e841f387bf1eba058203ac3a707b6004403a907b00c206c41b1830f01260e9c09781f51dea031406f802f03de0a04380806d01c101d6008907b00c206c41b1830f01260e9c097815b0502128c0fa80df02d2414438084a7088e01d42a5847f013d01d6008907b00c204bc0f1807505de070c2cb818c82d30044049907b00c206c41b1830f05020e9c0fa84a3018a04bc0f1816903160bbc2cb80e1031b143c27c40e185c6070c070418b86563b3a0b4d07b00c20e9c0fa80c502b20ca415c82e303860cac070c00104ea1b0c07084b718b1044612784c681270444187907b00c2024a088c01102d204bc83d83a703ea2c0c177817b02d2044404f417b80ce3efa0b4c011022241ec030850f045200dc12784c507e23bd2088c01120f601841d3812f0e621d2a029c2e30386014c11e877d0222153c54586db0db23a042e581690e360c0c6ea84b71a5d058622881bc82bb15a418b415ba0f612220a1c8f90f96290209fc579027b39cc0168067078504d603181468247019c03184c8823f00b46ec8280819f00b401d80ce801b003400580350471038603b86c303a2330c08f8d1281b7125c1f540d78c4610040658ee6819f01040a740c987661f52042c08518c231bc1338c64812b0a2426082ea80d700b40ae40619c4a06e2029c247047500ce06b80330022014c28981f3026a07c41ed80e101b602540354033802204fc06287670c2205e40c58061005a175412580ff045a00cc54c806f029a121416580c9068223aa064c057022a01bc016880100ae239a030c13f01ae185476a813d00c21d9c0c583a303ea03140a181230192033a0a1c76706820cec0c581790ede0e8c0fa851305720f9470b81cd0912114419580711f2904fe06b8362827b035c0cb412385f23b6c39e40cf864207aa064c3210b6a02ae6328d6f010208ba054c37906e2049c1ed406180c2018c20d8aa903e101862898f950c0201841b48ab481371ac4130858a80730da484540338c2a0aba016c02d013606c44e480cf013600b4461803905ee00cc4da40a188ca1d72016c1b1005a05ac142402d82d6006c008850f0072033c01680a10a42050c78781c7049a23345078b2f0dd90286050817102d6143406440a1805a020c067801b0022143c17b8841110a2f1c34e8655092221ec2818170813702a4050813f1e1e048c054802d02d616d401c809b034612c406781f91a3d028601c80ab09a20284054816b0136033c0d8802d027a048c3b78480827b05ac2da832d034612c417b8b4703f2317c58c81d319f20d641a0833f067609ec6958d4105b60b242ac8d310482096c019888a815702a401c809b034612c4055412382d600b4083c027020d036622e81708157033c0fc8d1a814312c406780390396070c0b5809b034600b42da80ab0142347a055c02d015202ac01c80d9013502ae0088f0f02864292054c2f70072026c01681b102d602a40d581a30156048c050813d002212c401c80cf1b3e347c165848502b604fc14e81f082b7072c2f4817b0382114a09ec02d0b69048e01682f7036200e404d816b0152141409140ab85ee00b40d88039013605ac05480ab0bd60bdc01681b10072026c0b580a9036204b6286886a824706c44e340d985ee020c2f540a993a2071c2f5409b849a033c0b588cc812706c41b140738152026a025c1bd1e8a04aa01cc011018a024c01c8485028604f41b0801103e207d41b6838906d238ec861862301b206c413d8611005a16d406782f7021e06f437680a1021a048473483b105ea16e41ea8e11217500e606280110126036418a80cf036200b417b81191dea402c290851106c21334091861504f616d40f7802f1de20b241ff840500e6151c2968e59009601c40f0816100721bb4050810d045e01f409083b10fa6071c1ea8323129e088434f40399b5e00e46d3856915161b6437085cb0c7e09140478c84812704b40498011090a3bd2049c0110c2a04b4062801102a60d8404941538a1e386c24881db098d024e0d88093005a16d40a9810f020e141c24041538362024c01685b50cf6188c1ff83fd03c2002c296905b1ce6) (ReplayFast.packedGroup 6 0x24c44a7889901061ce2009c00b002a00b407080ff0269001e0a2800b07fe004c2568007013a035c5a18b3f05662cda014c0110112007603281450279004600881451cd214b4019802901120ff425e840101aa00ec00e4089828a0aa2014c145002239a4296802907fa0aa2014c1451cd200cc06a802902c212f405784008053029c0a2813b040e087c54c800f080212aa008c02d0126004409d87cc8023024c164852d00ca05140168147002207940ce8088802314dc032802d028e151404982c9002214b40a2802902c20ff425e8401012a02be6df820880530194016852d028a00a41f6409580be124410e4029828a00a41fe84bd1c3500462968065028a00b4019807307da10440a3801102ea11cc20080288127024c032802d028a00cc1f6841106b60042049c04700ca0514016809302760224742828105821e5c3ac88dc812700b4177852d00ca05142bf8093015e0fb42968094815f00b417780470a5a05c4032814502320ff44bf81d919ca37bc6f88dd31be633046ef82a31cdd02560a28210812703140a28273059625fc108898081170954057406580ca0504044c145005101960a2802d00ca050401c8141028a00b4032806998de367415b8d8a80cb3ccc29780c30a5a3dc474290591ce6086c02f8491043a078c1b78381057e2f3a02dc1450065007650a8208802f005c02d816b091a105c02d84250039005e00b848880b7005c025c489011200ba014c02900960a4c1708d7a809736740c28d7c807301a414982bb1b11005e0b5859d007201940458017006636fc02540178b3a00b400b808b02d600e402d8bad0379022e049808a80cb022c03280938e7e05ac01c82a880cb05ac0458039013a1674016801720e6019410e8159012a126404984a702c1024e04980f8812b05ac26480398b3a00b400b85b520f6123420b84131ce6016c0058071032a07841ad8038811705ac016848d0b8200740678f448113039c10d828280fb00ec0338449016901ae0b8847504e9016e02f81ac80ab1d84448404180b6033201fc0df01820532008c03300e6039c734802d007e3dcc0088e7320f6039407a8a3b0502011c08e82a51c9607c4087808b02fe08bc0358acb0376261a008c03f0066017c039802d1ce614dc0238011036606dc25f804100a2015403e814701de030c0f4821c80fb059404480c7043901560168299020205941a5821c807f00cc039802d1cd239cc296804706c208dc119803f0086051c17e837d00a901060db81b3006601c4039802d008239a4739852d008e0d8411b8233007e051c17e8055812a11ca020c02d1cd239cc140852d008e0ff4087804100a300b402a401180660d843688073005a024c0088623021e00e401e82c1008305ac0168276802300cc049802d030606240bb818701c200442de82dd06be006c0e4403985aa066c02f8159098d00ce1b0816b006601cc0b08e85005e00b403e8173013a0d7c01c8017009604ac071818707f601043c586b7091a416c2d7814708160754248859506d20b74176805108e500e601681730aa63a142ce82c1026e3ccc02080dd019600e404984a71dce09641b784f2807300b42ce8039015e0b0406e81db05be2ec416e801b040101f603985b50256041c019c07302c241ec0198e25054a430c51d90b31ee20b8c095810d00fa1bb400d87d3024103961728e3a8023054c00840e1845a004206fc1930021036e097801081ab155c00840d18e7a0042057cf15002102a62888010814f144c008409d8a3e0042049c07303c1023e0478d870522362a047c2ad05663652046c011090a00b40b0804b20ea3dc4007816d15ae051a023c047091901962c981fe80c30b340a640599e9a3d7417740538a660042028c01b00a60184028804713a1014e008888d00b2014c06289c704da141c4354053802201944e48053047d019602b84b101e101864e48011111a274c02b89670782144c29089a108de17c412e81e7211101664e4805712ce274c1e089c713420974068405389c2014600881570259009600884eb09ea0e14278821d090a014c01283db03ea00f44178b2317d6014430c831d01ca2cc2028c01106f23c5427a838509e213ac10e84850bfa0e0c2fd85f900b20f7c81a832106c20bd41ac8dcd00ea014202cc2eb12760bc2029c02507b607d406f805300ca027400884eb070a13d4278821d06b21214053844b0836048c04f4053802200941ed81f5007a037c05484f5070a13c4275821d090a018406284a3070617dc0d8805304f60afc3c587bf00b20cb45a08aff169e000434b8725166901661928ee100b1014e27580c5007a0d64029827f00b23b8473185730385016627585f9022a13c4263820b03fa2be2029c5f70bf20d6412b8113022a0a5401e84a307060e1427584f1057e12343c587bf1dc20cbc2638e6705c6396419c84190ace014a028c1bf013d009604984eb070a13d4278821d015e072c1af835b06c203840ed80d5067a009426182e301b6137c02c84ed00a223d202cc4a309ea13ac2788f8f15c20ccc5fd405189da01643b540258022072c24285fd0bf2111c10a86d1004a28f45208a3107c2286a012c1cb02220b0c0a48a8b0db61b84740863f011e094c01288ff120238fc47a4025804a1af4046829500a20c845bf4111982e2f540af8c2e81ab13ac1c284f509e2))) (q (q (ReplayFast.packedGroup 6 0x340074019804a2cf200bc35f01a5002e1ed81f5007a0662003c1b10006002c02f80070062029c420800b00be0b8c05380a9119e22bc1c780991151002e00182750152002c4e983b514a6197434e80030152017c0038031110a274c1c783d3000e02a44e9830b051d002e02f810b05c5001e02f80a70386006400b800709ce002c22384a8802f0064062805f014e005c00f801d142a00dc010401f814e005c01180190462031402f82e303f20d6401083410f2e241c00f87b880470274053805f00321d9c0bc81c100150076001806706b202c200bc05f014e008c00b832f1dca027400540178032031402f822903e2005c00e40238032031402f80a70176070c010c05f003b05b47c8844b0015006602f82e30f02017c05381c2802f000c02f80a70b4d005600c801c802316e4583400b8006039c03582e30002346425b8d92800f002c01c800300160424008803b0166018c264800680230aa4005c00300220d84009800b0426019c0018aa5002e02f2008c00300a2002e001804a800b09d4001c0050016000c6ca8da9005611846c540038006006c01f400b8036000c0158053007e00540158023059200440018065001600cc08c80ad014600bc0998105005a00d40108cb702de351c14b8057052a0b9c0e18d570082345a010c02b08c2008201ac005001600bc01680870146008c0828133015a00541648011000601940198119197a05bc6a7909f00ae0d0403d402f805600840508138805b00ac00a8021026600bc2308d81006a32f2015c01100560014016817b00c100ae0118011005a01640238002802b008c00880150016001401681191ad2319404b802b09b23d747df8d651ada0bbc10c8133196500ae002800302fa00ac01fc591008e1712015c02d007e35c2011c00b005602b4011403f804200b42308d66805f32dc6c580351aed00ae002802d029a00ac036802e8047008c032801b1122244433288e680570194002802d029a17640a7402380460054001800b000a00b40a78c650352069c5608c628047002c0518005010e0044001802d008e2fdc32b8ea50aba0124039401580460054016800500ee053c0a680c10006002c019802f03de01b43df81b1017e047c1b1402380ee001401780e71eb9005603b8003000a021c016814d029e05440058455095a1efa001c00500ca00cc07381c30006346c00280e700660054062400380460014017802b004601a401f81d10006347c0168005029e05340608065001601b408b8d1d0592152413580111eba3d346888565014a0fda01fc005004601a40158c5901ce0056032801480570014032803301ce070a011c03f001600ac0228449090600ac01f800b008a11242c1800501ce019401985490046334c66b856b05e61b64753805d0386330a011c003005600fc00580450892160c00280e7012e00cc06281b1005a052c056808700ca04640278f510cf6178c82880dd095a008c05f404f84ce224402780fb00b5013e44888f312722422022c03f02e201146d384591af90116002800b089e00fc0b8802b012e02b400180451b3e35fc66d8d431abe15f4796404580161164668809b0da2355201fc00b000a00ac04b80ad000600846c98cd5008a35e46ca8d430da23562015c171000a006c0058133015a00b40158449004200fc230804f022a296c160875901d9013e6d6845d197900fe6c6845d196d000e0168d6b001600cc002804f029a053c63280c10ea2031401f81d3000633ea027c02d1ade00146b4800b015a025c03e8d67008a013c6b2407d805a35bc0028d6908c6333c09980d9196501ee1b98bca80cb00140b14053800a00ba010c065000a002c01780ad00f635240438053000a00b40008d9309c6008203dc00b000a00bc056844f009215840028087095a15ea039c4ad080901a601980c480cb00146c3405b8aaa0a841868917044500d60948218801f003c01a8286800f0b8c00380c480af128c2f18a370cf5014608480b8808b01f4224803b006602da01fcd1303a235aa019c02d000a01cc00580df029a07bc01787510066002c016800500e600fc0a6802f00da021c03d84ac807300e4034402586e20092019c00501ce135c7a6402982060aba00fc1a50346007c41e401d845203ac0f84015820626d40d088c280270014244400b801600447c88005011e002c0088f911b1200146ce82b11b25004600280e6801700140178005005a01e402f80fc800b004c0028145001600ec200801b1c69002e002800b002205140958065005a051c009805b018a3a14160816b002a021411740159fa60a02009c08900160012008c145002d002e0328145027d001e165831a800b00a4008801d00b603140a28e8500ca00b4002803b008a07c4005800700261d643aa808c802706c449888990106024449440078076001c007805b018a051474280510b3a0232005c0650052001402281f1005a0514008801d00b60314742803b010a001c0b880570302399c140400580ca00b40148011003a001c00281451d0a10041ff8f450a5e0b043ac800b1132029c02b891d0026151407f84930439004e04587cc801700b40a280291d0a01947a282c10eb206c449883ff00220074003824303ea08e41b4838903da032448e400780b603140a28e8503620194016800b07fe3d1416080070922129c0f880130eb2) (ReplayFast.packedGroup 3 0x5c006874b1cc60052004c0050006005c062802102d6003c00485b5038600742f4854b1cc62c8c08d401d82e2035428184808033000c00285b502620c840554009800a003c00b802104520554293800500de05540d8816103860354338893506b21e5c004805511e5003e038800f04520554293400f800a001c03880790026111c0108017003a006401180251dca003c0f84025800a001c001801703c6423425f879b1c85008e00280171df500860b581b1050a0084002816b02e20edc14f8509000a261c06d80d112ae03cc184863b0c661e7a010c01b02d615340b8401f804e03a200ec00300d5003e00185a6801b)) (q (ReplayFast.packedGroup 2 0x1400b80c5001201e4009844b02da111c010801b02d606c4000800f092a103c206908d098e385424b85270b6a00641ac807500162e14021803d06da158c08d804d024204342cd80f70021003e00282e300520c5c62c8d1b1a4634540ae807f01020b5a006c01f0012132404f400980420024002800300c6) (ReplayFast.packedGroup 0 0x7c00680070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27353 : (runProg 6 (evenMask 217) (s27353,get4 s27353 0) p27353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h39 h46 h56 h80 h91 h92 h102 h103 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5849 u56 56) u120 120),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R Z1761 u102 102),(R Z6602 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7782 u116 116),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z158,(R (R Z5183 u56 56) u120 120),Z158,Z158⟩,⟨(R Z1038 u116 116),Z6084,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2048,Z6810,Z2048,Z2048⟩,Z3528⟩,⟨⟨Z329,Z5381,Z329,Z329⟩,⟨Z1207,Z6244,Z1207,Z1207⟩,⟨(R u46 (R u45 Z2333 45) 46),(R (R Z7197 u16 16) u80 80),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3855⟩,⟨⟨Z497,(R (R Z5573 u56 56) u120 120),Z497,Z497⟩,⟨(R u93 Z1496 93),Z6410,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7449 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4583⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4970 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R (R Z5972 u16 16) u80 80),Z894,Z894⟩,⟨Z1820,(R (R Z6644 u108 108) u122 122),Z1820,Z1820⟩,Z3319⟩,⟨⟨Z179,Z5245,Z179,Z179⟩,⟨Z1108,Z6122,Z1108,Z1108⟩,⟨Z2152,(R Z6857 u116 116),Z2152,Z2152⟩,Z3616⟩,⟨⟨Z360,(R (R Z5439 u56 56) u120 120),Z360,Z360⟩,⟨(R Z1253 u120 120),(R Z6284 u122 122),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R Z7303 u16 16) u80 80),(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,Z3992⟩,⟨⟨Z518,(R (R (R Z5659 u56 56) u91 91) u120 120),Z518,Z518⟩,⟨(R u93 Z1531 93),(R Z6442 u123 123),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2744,(R (R (R Z7470 u16 16) u80 80) u108 108),Z2744,Z2744⟩,Z4735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5069 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z957,(R Z6008 u116 116),Z957,Z957⟩,⟨Z1836,(R Z6696 u123 123),Z1836,Z1836⟩,Z3359⟩,⟨⟨(R u65 Z221 65),Z5297,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R Z6158 u122 122),Z1144,Z1144⟩,⟨Z2233,(R Z6994 u108 108),Z2233,Z2233⟩,Z3684⟩,⟨⟨Z392,(R (R (R Z5477 u56 56) u102 102) u120 120),Z392,Z392⟩,⟨(R u92 Z1347 92),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u113 Z2516 113),(R Z7389 u122 122),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4256⟩,⟨⟨Z560,(R Z5720 u102 102),Z560,Z560⟩,⟨(R u29 Z1568 29),(R Z6484 u122 122),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2809 u56 56),(R Z7532 u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(R Z4775 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5118 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z996,Z6048,Z996,Z996⟩,⟨(R u39 Z1983 39),(R (R Z6779 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3463⟩,⟨⟨Z284,Z5330,Z284,Z284⟩,⟨Z1181,Z6200,Z1181,Z1181⟩,⟨(R Z2266 u60 60),(R Z7100 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3799⟩,⟨⟨Z459,(R Z5530 u91 91),Z459,Z459⟩,⟨(R u124 (R u92 Z1459 92) 124),Z6366,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u113 Z2558 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4345⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5782,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6560 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2967 u60 60),(R Z7653 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4885 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R (R Z5859 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u39 Z1770 39),Z6610,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7808,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z163,Z5193,Z163,Z163⟩,⟨(R u93 Z1070 93),(R Z6092 u122 122),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6821,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,Z3546⟩,⟨⟨Z340,(R (R Z5404 u56 56) u120 120),Z340,Z340⟩,⟨Z1215,Z6256,Z1215,Z1215⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z7220 u108 108),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,Z3875⟩,⟨⟨Z501,(R (R Z5583 u56 56) u120 120),Z501,Z501⟩,⟨Z1500,Z6418,Z1500,Z1500⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z7454 u16 16) u80 80) u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,(R (R (R Z4608 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4998 u56 56) u91 91) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z5980,Z908,Z908⟩,⟨Z1824,(R Z6656 u116 116),Z1824,Z1824⟩,Z3326⟩,⟨⟨Z184,(R (R (R Z5254 u56 56) u91 91) u120 120),Z184,Z184⟩,⟨Z1117,Z6134,Z1117,Z1117⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z6867 u108 108) u123 123),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3620⟩,⟨⟨Z369,(R (R (R Z5450 u56 56) u91 91) u120 120),Z369,Z369⟩,⟨(R u93 Z1287 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2499 49),(R Z7313 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z525,(R (R Z5674 u91 91) u102 102),Z525,Z525⟩,⟨(R u93 Z1535 93),Z6458,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2757 u56 56),(R (R (R Z7475 u16 16) u80 80) u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4744⟩⟩,⟨⟨⟨Z87,(R Z5079 u102 102),Z87,Z87⟩,⟨Z968,Z6016,Z968,Z968⟩,⟨Z1848,(R Z6729 u123 123),Z1848,Z1848⟩,Z3392⟩,⟨⟨Z244,Z5305,Z244,Z244⟩,⟨Z1148,Z6170,Z1148,Z1148⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z7066 u123 123),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3725⟩,⟨⟨Z402,Z5489,Z402,Z402⟩,⟨Z1377,(R (R Z6332 u16 16) u80 80),Z1377,Z1377⟩,⟨(R u49 Z2523 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4275⟩,⟨⟨(R Z564 u91 91),(R (R Z5739 u56 56) u120 120),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1593 93),Z6536,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7552 u116 116),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5142,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,Z6056,Z1005,Z1005⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R Z6784 u16 16) u80 80),(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,Z3489⟩,⟨⟨(R Z295 u102 102),Z5342,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1193,(R Z6210 u116 116),Z1193,Z1193⟩,⟨(R u109 Z2319 109),(R Z7138 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3816⟩,⟨⟨Z472,Z5540,Z472,Z472⟩,⟨(R u93 Z1484 93),(R Z6378 u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2577 49),(R (R Z7426 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4384⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5796 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2972 u60 60),(R Z7734 u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩,Z4821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4899 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5954,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1811,(R Z6620 u122 122),Z1811,Z1811⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z167,(R (R Z5204 u56 56) u120 120),Z167,Z167⟩,⟨(R u93 Z1083 93),Z6106,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),(R Z6841 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3574⟩,⟨⟨(R Z349 u103 103),(R (R Z5414 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1229,(R Z6266 u108 108),Z1229,Z1229⟩,⟨(R u109 Z2411 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3883⟩,⟨⟨Z505,(R (R Z5604 u56 56) u120 120),Z505,Z505⟩,⟨(R u29 Z1504 29),(R Z6426 u116 116),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2708 113),(R (R (R Z7459 u16 16) u80 80) u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5038 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,Z5992,Z930,Z930⟩,⟨Z1828,(R (R Z6666 u116 116) u123 123),Z1828,Z1828⟩,Z3335⟩,⟨⟨Z188,(R Z5278 u102 102),Z188,Z188⟩,⟨Z1131,(R Z6142 u108 108),Z1131,Z1131⟩,⟨Z2189,(R (R Z6932 u16 16) u80 80),Z2189,Z2189⟩,Z3637⟩,⟨⟨(R Z379 u16 16),(R (R Z5460 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1325,(R (R Z6304 u16 16) u80 80),Z1325,Z1325⟩,⟨(R u113 Z2508 113),Z7327,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4136⟩,⟨⟨Z539,(R (R (R Z5689 u56 56) u91 91) u120 120),Z539,Z539⟩,⟨(R u29 Z1554 29),(R Z6466 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2782 u120 120),(R (R (R Z7484 u16 16) u80 80) u123 123),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4755⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5096,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,(R Z6024 u123 123),Z985,Z985⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6741 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3412⟩,⟨⟨Z262,Z5312,Z262,Z262⟩,⟨Z1160,Z6180,Z1160,Z1160⟩,⟨Z2246,(R (R Z7072 u16 16) u80 80),Z2246,Z2246⟩,Z3763⟩,⟨⟨Z406,Z5498,Z406,Z406⟩,⟨(R Z1382 u28 28),(R (R (R Z6342 u16 16) u80 80) u123 123),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2527 49),(R (R (R Z7409 u16 16) u80 80) u123 123),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z4300 u56 56) u120 120)⟩,⟨⟨Z574,(R (R Z5748 u56 56) u120 120),Z574,Z574⟩,⟨Z1606,(R Z6544 u108 108),Z1606,Z1606⟩,⟨(R u49 Z2895 49),(R Z7572 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5158 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1018,Z6068,Z1018,Z1018⟩,⟨(R u39 Z2031 39),(R (R Z6788 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3496⟩,⟨⟨(R Z299 u102 102),Z5366,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1198,(R Z6222 u122 122),Z1198,Z1198⟩,⟨(R u109 Z2323 109),(R (R Z7156 u108 108) u123 123),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3841⟩,⟨⟨Z484,(R Z5552 u102 102),Z484,Z484⟩,⟨(R u93 Z1488 93),Z6386,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2588 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4407 u56 56) u120 120)⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R (R Z5803 u56 56) u102 102) u120 120),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1733,(R Z6580 u116 116),Z1733,Z1733⟩,⟨Z3018,(R Z7749 u108 108),Z3018,Z3018⟩,(R (R Z4834 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4919,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5962,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R Z6636 u108 108),Z1815,Z1815⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z175,(R (R Z5218 u56 56) u120 120),Z175,Z175⟩,⟨Z1101,Z6114,Z1101,Z1101⟩,⟨Z2133,(R Z6849 u108 108),Z2133,Z2133⟩,Z3594⟩,⟨⟨Z353,Z5424,Z353,Z353⟩,⟨Z1241,Z6276,Z1241,Z1241⟩,⟨(R u109 Z2424 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R (R Z3958 u56 56) u120 120)⟩,⟨⟨Z509,(R (R Z5643 u56 56) u120 120),Z509,Z509⟩,⟨(R u29 Z1509 29),Z6434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2720 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4715 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5053 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z6000,Z934,Z934⟩,⟨Z1832,(R Z6678 u122 122),Z1832,Z1832⟩,Z3352⟩,⟨⟨Z192,(R Z5283 u102 102),Z192,Z192⟩,⟨Z1137,Z6150,Z1137,Z1137⟩,⟨Z2209,(R (R Z6938 u16 16) u80 80),Z2209,Z2209⟩,Z3644⟩,⟨⟨Z385,(R (R Z5469 u56 56) u120 120),Z385,Z385⟩,⟨(R u92 Z1335 92),(R (R Z6316 u16 16) u80 80),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u113 Z2512 113),(R Z7355 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z4176 u56 56) u120 120)⟩,⟨⟨Z547,(R (R (R Z5703 u56 56) u91 91) u120 120),Z547,Z547⟩,⟨(R u29 Z1564 29),Z6474,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2787,Z7496,Z2787,Z2787⟩,Z4768⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5101,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z990,Z6038,Z990,Z990⟩,⟨Z1936,(R (R Z6764 u16 16) u80 80),Z1936,Z1936⟩,Z3434⟩,⟨⟨Z270,(R Z5318 u102 102),Z270,Z270⟩,⟨Z1172,Z6188,Z1172,Z1172⟩,⟨Z2255,(R (R (R Z7076 u16 16) u80 80) u116 116),Z2255,Z2255⟩,Z3793⟩,⟨⟨(R u65 Z441 65),(R (R Z5505 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z6354,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u49 Z2531 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4330⟩,⟨⟨Z593,Z5769,Z593,Z593⟩,⟨(R (R Z1630 u16 16) u64 64),Z6552,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2952,(R Z7614 u108 108),Z2952,Z2952⟩,Z4806⟩⟩,⟨⟨⟨Z146,(R Z5164 u102 102),Z146,Z146⟩,⟨(R u92 Z1026 92),(R Z6076 u108 108),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u39 Z2039 39),(R Z6799 u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3503⟩,⟨⟨(R u39 Z310 39),Z5375,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1202,(R (R Z6236 u16 16) u80 80),Z1202,Z1202⟩,⟨(R (R u109 Z2328 109) u110 110),Z7183,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3848⟩,⟨⟨Z491,(R Z5558 u102 102),Z491,Z491⟩,⟨(R u93 Z1492 93),(R Z6394 u123 123),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2613 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4554 u102 102)⟩,⟨⟨Z741,(R Z5816 u102 102),Z741,Z741⟩,⟨Z1753,Z6588,Z1753,Z1753⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7769 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z750 u13 13) u47 47),Z5852,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1762,(R Z6604 u108 108),Z1762,Z1762⟩,⟨Z3211,(R (R Z7785 u116 116) u123 123),Z3211,Z3211⟩⟩,⟨⟨Z159,(R (R Z5188 u56 56) u120 120),Z159,Z159⟩,⟨Z1042,Z6086,Z1042,Z1042⟩,⟨(R Z2056 u56 56),(R Z6811 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3536⟩,⟨⟨Z331,(R Z5385 u102 102),Z331,Z331⟩,⟨Z1209,Z6246,Z1209,Z1209⟩,⟨(R u46 (R u45 Z2334 45) 46),(R (R Z7198 u16 16) u80 80),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3861⟩,⟨⟨Z498,(R (R Z5577 u56 56) u120 120),Z498,Z498⟩,⟨(R u93 Z1497 93),Z6412,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z7450 u16 16) u80 80) u122 122),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z4587⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4975 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z905,Z5974,Z905,Z905⟩,⟨Z1821,(R (R Z6646 u108 108) u123 123),Z1821,Z1821⟩,Z3320⟩,⟨⟨Z180,(R (R Z5249 u91 91) u102 102),Z180,Z180⟩,⟨Z1111,Z6124,Z1111,Z1111⟩,⟨(R u46 Z2153 46),(R (R Z6863 u108 108) u116 116),(R u46 Z2153 46),(R u46 Z2153 46)⟩,Z3617⟩,⟨⟨Z363,Z5441,Z363,Z363⟩,⟨(R u29 Z1255 29),(R Z6286 u123 123),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7304 u16 16) u80 80) u122 122),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3994⟩,⟨⟨Z519,(R Z5662 u91 91),Z519,Z519⟩,⟨(R u93 Z1532 93),(R Z6444 u123 123),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2753,(R (R (R (R Z7471 u16 16) u80 80) u108 108) u122 122),Z2753,Z2753⟩,Z4737⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5073,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z6010,Z958,Z958⟩,⟨Z1837,Z6715,Z1837,Z1837⟩,Z3366⟩,⟨⟨(R u65 Z227 65),(R (R Z5299 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,(R Z6160 u122 122),Z1145,Z1145⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z7053 u16 16) u80 80),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3691⟩,⟨⟨Z395,(R Z5479 u102 102),Z395,Z395⟩,⟨(R Z1358 u122 122),(R (R (R Z6326 u16 16) u80 80) u116 116),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u113 Z2517 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4258⟩,⟨⟨(R Z561 u91 91),(R (R (R Z5721 u56 56) u102 102) u120 120),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1569 29),(R Z6486 u123 123),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2828,(R Z7537 u123 123),Z2828,Z2828⟩,Z4784⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5123 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,Z6050,Z999,Z999⟩,⟨(R u39 Z1984 39),(R (R Z6780 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3464⟩,⟨⟨Z285,(R Z5331 u102 102),Z285,Z285⟩,⟨Z1184,Z6202,Z1184,Z1184⟩,⟨(R Z2267 u60 60),(R Z7111 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3800⟩,⟨⟨Z460,(R Z5531 u91 91),Z460,Z460⟩,⟨(R u92 (R Z1460 u91 91) 92),Z6368,(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨(R (R Z2574 u116 116) u122 122),(R (R (R Z7421 u16 16) u80 80) u123 123),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5784 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6562 u123 123),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2968 u60 60),(R Z7658 u123 123),(R Z2968 u60 60),(R Z2968 u60 60)⟩,(R Z4817 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4887,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R (R Z5864 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1789,Z6612,Z1789,Z1789⟩,⟨(R Z3263 u123 123),(R (R Z7818 u108 108) u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z164,Z5197,Z164,Z164⟩,⟨(R u93 Z1076 93),(R Z6094 u123 123),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z6822 u108 108),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,Z3547⟩,⟨⟨Z343,(R (R Z5408 u56 56) u120 120),Z343,Z343⟩,⟨Z1218,Z6258,Z1218,Z1218⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z7221 u116 116),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3880⟩,⟨⟨Z502,Z5586,Z502,Z502⟩,⟨(R u29 Z1501 29),Z6420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R Z7455 u16 16) u80 80) u116 116),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z4649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5008 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,Z5982,Z921,Z921⟩,⟨Z1825,(R Z6658 u116 116),Z1825,Z1825⟩,Z3327⟩,⟨⟨Z185,(R Z5256 u91 91),Z185,Z185⟩,⟨Z1119,Z6136,Z1119,Z1119⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z6869 u116 116),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3632⟩,⟨⟨Z372,(R Z5452 u91 91),Z372,Z372⟩,⟨(R Z1304 u91 91),(R (R Z6298 u16 16) u80 80),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u49 Z2505 49),Z7315,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z4126⟩,⟨⟨Z528,(R (R Z5675 u91 91) u102 102),Z528,Z528⟩,⟨(R u93 Z1536 93),Z6460,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2769,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z2769,Z2769⟩,Z4751⟩⟩,⟨⟨⟨Z88,(R (R Z5084 u56 56) u120 120),Z88,Z88⟩,⟨Z972,(R Z6018 u122 122),Z972,Z972⟩,⟨Z1851,Z6731,Z1851,Z1851⟩,Z3395⟩,⟨⟨Z247,Z5306,Z247,Z247⟩,⟨Z1154,(R (R Z6174 u16 16) u80 80),Z1154,Z1154⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R Z7068 u16 16) u80 80),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3726⟩,⟨⟨(R Z403 u80 80),(R (R Z5490 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1378,(R (R Z6334 u16 16) u80 80),Z1378,Z1378⟩,⟨(R u49 Z2524 49),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4278 u102 102)⟩,⟨⟨Z565,(R (R Z5743 u56 56) u120 120),Z565,Z565⟩,⟨(R u93 Z1594 93),Z6538,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7554 u116 116) u122 122),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4790 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5144 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1008,Z6062,Z1008,Z1008⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R Z6785 u16 16) u80 80),(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,Z3491⟩,⟨⟨(R Z296 u102 102),(R Z5352 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1195,(R Z6212 u116 116),Z1195,Z1195⟩,⟨(R u109 Z2320 109),(R Z7143 u123 123),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3818⟩,⟨⟨Z475,Z5541,Z475,Z475⟩,⟨(R u93 Z1485 93),(R Z6380 u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4386 u102 102)⟩,⟨⟨(R u46 Z689 46),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6574 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3011,(R Z7741 u108 108),Z3011,Z3011⟩,(R (R Z4822 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4900 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5956,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1812 u103 103),(R Z6624 u123 123),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z172,Z5208,Z172,Z172⟩,⟨Z1091,Z6108,Z1091,Z1091⟩,⟨(R u109 Z2116 109),(R Z6842 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3575⟩,⟨⟨(R Z350 u103 103),Z5420,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1230,(R Z6268 u108 108),Z1230,Z1230⟩,⟨(R u109 Z2412 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3884⟩,⟨⟨Z506,(R (R (R Z5621 u56 56) u102 102) u120 120),Z506,Z506⟩,⟨(R u29 Z1505 29),(R Z6428 u116 116),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2713 113),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5043 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,Z5994,Z931,Z931⟩,⟨Z1829,(R (R Z6668 u116 116) u123 123),Z1829,Z1829⟩,Z3337⟩,⟨⟨Z189,(R Z5279 u102 102),Z189,Z189⟩,⟨Z1132,(R Z6144 u108 108),Z1132,Z1132⟩,⟨Z2197,(R (R Z6934 u16 16) u80 80),Z2197,Z2197⟩,Z3639⟩,⟨⟨Z380,Z5463,Z380,Z380⟩,⟨Z1327,(R (R Z6310 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u113 Z2509 113),Z7334,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4152⟩,⟨⟨Z542,(R Z5691 u91 91),Z542,Z542⟩,⟨(R u29 Z1555 29),(R Z6468 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z4758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5097,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z986 u91 91),Z6030,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6749 u16 16) u80 80),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3413⟩,⟨⟨Z263,Z5313,Z263,Z263⟩,⟨Z1161,Z6182,Z1161,Z1161⟩,⟨Z2249,(R (R Z7073 u16 16) u80 80),Z2249,Z2249⟩,Z3764⟩,⟨⟨(R u1 Z408 1),(R (R Z5499 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1383 u28 28),(R (R (R Z6344 u16 16) u80 80) u123 123),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2528 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4314⟩,⟨⟨Z580,(R (R Z5749 u56 56) u120 120),Z580,Z580⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6546 u116 116),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R (R Z2916 u41 41) u61 61),(R Z7590 u108 108),(R (R Z2916 u41 41) u61 61),(R (R Z2916 u41 41) u61 61)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5160 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1020 92),Z6070,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u39 Z2032 39),(R (R Z6789 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3498⟩,⟨⟨Z300,(R (R Z5369 u56 56) u120 120),Z300,Z300⟩,⟨Z1199,(R Z6224 u122 122),Z1199,Z1199⟩,⟨(R u109 Z2324 109),Z7163,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3842⟩,⟨⟨Z486,(R Z5553 u102 102),Z486,Z486⟩,⟨(R u93 Z1489 93),Z6388,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z7431 u16 16) u80 80) u122 122),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R (R Z5807 u56 56) u102 102) u120 120),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1735,Z6582,Z1735,Z1735⟩,⟨(R Z3020 u60 60),(R Z7750 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4942,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5964,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R Z6638 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z176,(R (R Z5231 u56 56) u120 120),Z176,Z176⟩,⟨Z1102,Z6116,Z1102,Z1102⟩,⟨Z2136,(R Z6850 u116 116),Z2136,Z2136⟩,Z3613⟩,⟨⟨Z354,Z5426,Z354,Z354⟩,⟨(R Z1249 u120 120),Z6278,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2435,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2435,Z2435⟩,Z3980⟩,⟨⟨Z510,(R (R Z5648 u56 56) u120 120),Z510,Z510⟩,⟨(R u29 Z1510 29),Z6436,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2731,(R (R (R Z7466 u16 16) u80 80) u123 123),Z2731,Z2731⟩,(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5058,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z6002 u108 108),Z936,Z936⟩,⟨Z1833,(R Z6680 u122 122),Z1833,Z1833⟩,Z3353⟩,⟨⟨Z193,(R Z5284 u102 102),Z193,Z193⟩,⟨Z1140,Z6152,Z1140,Z1140⟩,⟨(R (R Z2210 u41 41) u47 47),(R (R Z6941 u16 16) u80 80),(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,Z3647⟩,⟨⟨Z386,Z5472,Z386,Z386⟩,⟨(R u92 Z1336 92),(R (R Z6318 u16 16) u80 80),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u113 Z2513 113),(R Z7364 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4196⟩,⟨⟨Z551,(R (R Z5713 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1565 29),Z6476,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u39 Z2801 39),(R Z7498 u122 122),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z4769⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5106 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,(R (R Z6042 u16 16) u80 80),Z992,Z992⟩,⟨Z1937,Z6771,Z1937,Z1937⟩,Z3452⟩,⟨⟨Z275,Z5321,Z275,Z275⟩,⟨Z1175,Z6194,Z1175,Z1175⟩,⟨Z2257,(R (R Z7077 u16 16) u80 80),Z2257,Z2257⟩,Z3794⟩,⟨⟨(R u65 Z446 65),(R (R Z5517 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6356,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u49 Z2532 49),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4332⟩,⟨⟨(R u92 Z594 92),(R (R Z5770 u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6554,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2956,(R Z7618 u116 116),Z2956,Z2956⟩,Z4808⟩⟩,⟨⟨⟨Z147,(R (R Z5174 u56 56) u120 120),Z147,Z147⟩,⟨Z1027,(R Z6078 u116 116),Z1027,Z1027⟩,⟨Z2041,Z6801,Z2041,Z2041⟩,Z3505⟩,⟨⟨(R u39 Z320 39),Z5376,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1203,Z6238,Z1203,Z1203⟩,⟨(R u46 (R u45 Z2330 45) 46),(R (R Z7190 u16 16) u80 80),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3849⟩,⟨⟨Z492,Z5566,Z492,Z492⟩,⟨(R u93 Z1493 93),(R Z6396 u123 123),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4556 u102 102)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5841,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1758,(R Z6592 u122 122),Z1758,Z1758⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7770 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4855 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4864 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z771 u80 80),(R (R Z5853 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1763 u102 102),(R Z6606 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7787,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z161,(R (R Z5189 u56 56) u120 120),Z161,Z161⟩,⟨(R u29 Z1044 29),Z6088,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2074,Z6813,Z2074,Z2074⟩,Z3540⟩,⟨⟨Z332,(R (R (R Z5386 u56 56) u102 102) u120 120),Z332,Z332⟩,⟨Z1212,Z6248,Z1212,Z1212⟩,⟨(R u46 (R u45 Z2335 45) 46),(R (R (R Z7199 u16 16) u80 80) u122 122),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,Z3866⟩,⟨⟨Z499,Z5580,Z499,Z499⟩,⟨(R u93 Z1498 93),Z6414,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2651 u56 56),(R (R (R Z7451 u16 16) u80 80) u123 123),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R (R (R Z4606 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4987 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,Z5976,Z906,Z906⟩,⟨Z1822,(R (R Z6648 u108 108) u123 123),Z1822,Z1822⟩,Z3323⟩,⟨⟨Z182,(R Z5251 u91 91),Z182,Z182⟩,⟨Z1113,Z6130,Z1113,Z1113⟩,⟨Z2156,(R Z6864 u108 108),Z2156,Z2156⟩,Z3618⟩,⟨⟨Z365,(R Z5444 u91 91),Z365,Z365⟩,⟨(R u29 Z1261 29),(R Z6288 u123 123),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u49 Z2492 49),(R (R (R Z7305 u16 16) u80 80) u123 123),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z4015 u102 102)⟩,⟨⟨Z522,(R Z5667 u91 91),Z522,Z522⟩,⟨(R u93 Z1533 93),Z6454,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2754,(R (R (R (R Z7472 u16 16) u80 80) u108 108) u123 123),Z2754,Z2754⟩,Z4738⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5077,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,Z6012,Z959,Z959⟩,⟨Z1838,(R (R Z6716 u16 16) u80 80),Z1838,Z1838⟩,Z3375⟩,⟨⟨(R u65 Z232 65),Z5301,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,(R Z6162 u123 123),Z1146,Z1146⟩,⟨(R Z2237 u108 108),Z7059,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3719⟩,⟨⟨Z398,(R Z5480 u102 102),Z398,Z398⟩,⟨Z1374,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1374,Z1374⟩,⟨(R u113 Z2521 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z4265 u91 91)⟩,⟨⟨(R Z562 u91 91),(R Z5723 u102 102),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1581 93),(R Z6488 u123 123),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7546 u108 108) u116 116),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4785⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5136 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,Z6052,Z1001,Z1001⟩,⟨(R u39 Z1987 39),(R (R Z6781 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3465⟩,⟨⟨Z287,Z5334,Z287,Z287⟩,⟨Z1190,(R Z6206 u108 108),Z1190,Z1190⟩,⟨(R Z2268 u60 60),(R Z7130 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3811⟩,⟨⟨Z465,Z5537,Z465,Z465⟩,⟨(R u29 Z1468 29),(R Z6374 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2575,(R (R Z7424 u16 16) u80 80),Z2575,Z2575⟩,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5785 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6564 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2969 u60 60),(R Z7669 u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩,Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4888,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,(R (R Z5865 u56 56) u120 120),Z776,Z776⟩,⟨Z1799,Z6614,Z1799,Z1799⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z165,Z5198,Z165,Z165⟩,⟨(R u93 Z1077 93),(R Z6096 u123 123),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6823 u116 116),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3550⟩,⟨⟨Z347,Z5410,Z347,Z347⟩,⟨(R Z1224 u56 56),Z6260,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z7232 u116 116),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,Z3881⟩,⟨⟨Z503,(R Z5587 u91 91),Z503,Z503⟩,⟨(R u29 Z1502 29),(R Z6422 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2682 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5025 u56 56) u102 102) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z923,Z5984,Z923,Z923⟩,⟨Z1826,(R Z6660 u116 116),Z1826,Z1826⟩,Z3328⟩,⟨⟨Z186,(R Z5259 u102 102),Z186,Z186⟩,⟨Z1122,Z6138,Z1122,Z1122⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z6871 u116 116) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3633⟩,⟨⟨(R Z375 u16 16),(R Z5455 u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,(R (R Z6300 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u113 Z2506 113),(R Z7318 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4132⟩,⟨⟨Z531,(R (R (R (R Z5676 u56 56) u91 91) u102 102) u120 120),Z531,Z531⟩,⟨Z1552,Z6462,Z1552,Z1552⟩,⟨Z2778,(R (R Z7479 u16 16) u80 80),Z2778,Z2778⟩,Z4752⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5091,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z983 u91 91),(R Z6020 u122 122),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1857,Z6732,Z1857,Z1857⟩,Z3397⟩,⟨⟨Z256,(R (R Z5308 u56 56) u120 120),Z256,Z256⟩,⟨Z1155,(R (R Z6176 u16 16) u80 80),Z1155,Z1155⟩,⟨(R Z2241 u123 123),(R (R Z7069 u16 16) u80 80),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3729⟩,⟨⟨(R Z404 u80 80),Z5493,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1380,(R (R Z6336 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u49 Z2525 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4280 u102 102)⟩,⟨⟨Z567,Z5745,Z567,Z567⟩,⟨(R u93 Z1595 93),Z6540,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7570,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z4793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5146,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,Z6064,Z1016,Z1016⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,Z3493⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5359 u56 56) u91 91) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1196,Z6214,Z1196,Z1196⟩,⟨(R u109 Z2321 109),(R (R Z7152 u108 108) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3823⟩,⟨⟨Z478,(R Z5542 u102 102),Z478,Z478⟩,⟨(R u93 Z1486 93),Z6382,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4388 u102 102)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5800 u102 102),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1712,(R Z6576 u108 108),Z1712,Z1712⟩,⟨Z3012,(R Z7742 u116 116),Z3012,Z3012⟩,Z4824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5958,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u103 103),(R (R Z6630 u108 108) u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z173,Z5212,Z173,Z173⟩,⟨Z1095,(R (R Z6110 u16 16) u80 80),Z1095,Z1095⟩,⟨(R u109 Z2121 109),Z6843,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3589⟩,⟨⟨(R Z351 u103 103),Z5421,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1235,(R Z6270 u116 116),Z1235,Z1235⟩,⟨(R u109 Z2420 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3885⟩,⟨⟨Z507,(R Z5623 u102 102),Z507,Z507⟩,⟨(R u29 Z1507 29),Z6430,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2714 113),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5047 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,Z5996,Z932,Z932⟩,⟨Z1830,Z6674,Z1830,Z1830⟩,Z3339⟩,⟨⟨Z190,(R Z5280 u102 102),Z190,Z190⟩,⟨Z1133,(R Z6146 u116 116),Z1133,Z1133⟩,⟨Z2198,(R (R Z6936 u16 16) u80 80),Z2198,Z2198⟩,Z3641⟩,⟨⟨Z382,(R Z5464 u102 102),Z382,Z382⟩,⟨(R Z1328 u28 28),(R (R Z6312 u16 16) u80 80),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u113 Z2510 113),(R Z7336 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z4156 u102 102)⟩,⟨⟨Z543,(R (R (R Z5694 u56 56) u91 91) u120 120),Z543,Z543⟩,⟨(R u29 Z1556 29),(R Z6470 u116 116),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2784 u102 102) u120 120),Z7489,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z4761⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5098 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z988 u91 91),Z6032,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6751,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3417⟩,⟨⟨Z267,Z5316,Z267,Z267⟩,⟨Z1165,Z6184,Z1165,Z1165⟩,⟨Z2251,(R (R Z7074 u16 16) u80 80),Z2251,Z2251⟩,Z3765⟩,⟨⟨(R u65 Z434 65),Z5501,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1450 92),Z6350,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u49 Z2529 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4315⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5757 u56 56) u102 102) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6548 u116 116),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2939 113),(R Z7595 u123 123),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4803⟩⟩,⟨⟨⟨Z139,(R (R (R Z5161 u56 56) u102 102) u120 120),Z139,Z139⟩,⟨Z1021,Z6072,Z1021,Z1021⟩,⟨(R u39 Z2034 39),(R (R (R Z6791 u16 16) u80 80) u123 123),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3500⟩,⟨⟨Z308,Z5372,Z308,Z308⟩,⟨Z1200,(R Z6226 u123 123),Z1200,Z1200⟩,⟨(R u109 Z2325 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3843⟩,⟨⟨Z488,(R (R (R Z5555 u56 56) u102 102) u120 120),Z488,Z488⟩,⟨(R u93 Z1490 93),(R Z6390 u122 122),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z7432 u16 16) u80 80) u123 123),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4515⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R (R Z5812 u56 56) u102 102) u120 120),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1736,Z6584,Z1736,Z1736⟩,⟨(R Z3023 u60 60),(R (R Z7752 u108 108) u123 123),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R Z4847 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4948 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5966,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z6640 u108 108),Z1818,Z1818⟩,Z3317⟩,⟨⟨Z177,(R Z5238 u102 102),Z177,Z177⟩,⟨Z1106,Z6118,Z1106,Z1106⟩,⟨Z2150,Z6851,Z2150,Z2150⟩,Z3614⟩,⟨⟨Z356,(R (R Z5427 u56 56) u120 120),Z356,Z356⟩,⟨(R Z1251 u120 120),Z6280,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z7301 u16 16) u80 80) u116 116),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3990⟩,⟨⟨Z511,(R (R Z5649 u56 56) u120 120),Z511,Z511⟩,⟨(R u93 Z1528 93),(R Z6438 u122 122),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2734,(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),Z2734,Z2734⟩,(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5061 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R Z6004 u108 108),Z941,Z941⟩,⟨Z1834,(R Z6692 u122 122),Z1834,Z1834⟩,Z3355⟩,⟨⟨(R u1 Z195 1),Z5292,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z6154,Z1142,Z1142⟩,⟨(R (R Z2212 u41 41) u47 47),(R (R Z6942 u16 16) u80 80),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,Z3649⟩,⟨⟨Z389,(R Z5474 u102 102),Z389,Z389⟩,⟨(R u92 Z1344 92),(R (R Z6320 u16 16) u80 80),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u113 Z2514 113),(R Z7370 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z4229⟩,⟨⟨Z556,Z5716,Z556,Z556⟩,⟨(R u29 Z1566 29),Z6478,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2802,(R Z7505 u108 108),Z2802,Z2802⟩,Z4770⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5109,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z993,(R (R Z6044 u16 16) u80 80),Z993,Z993⟩,⟨Z1940,(R Z6772 u108 108),Z1940,Z1940⟩,Z3460⟩,⟨⟨Z276,(R (R Z5323 u56 56) u120 120),Z276,Z276⟩,⟨Z1179,Z6196,Z1179,Z1179⟩,⟨Z2260,(R (R Z7078 u16 16) u80 80),Z2260,Z2260⟩,Z3795⟩,⟨⟨(R u65 Z447 65),(R Z5527 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 (R u92 Z1457 92) 124),Z6362,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u113 Z2554 113),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4334 u102 102)⟩,⟨⟨(R u92 Z599 92),Z5774,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6556,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2965,(R (R Z7620 u116 116) u122 122),Z2965,Z2965⟩,(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨Z148,(R (R Z5179 u56 56) u120 120),Z148,Z148⟩,⟨(R u92 Z1029 92),(R Z6080 u116 116),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2043,(R Z6803 u122 122),Z2043,Z2043⟩,Z3506⟩,⟨⟨Z321,(R (R Z5378 u56 56) u120 120),Z321,Z321⟩,⟨Z1204,Z6240,Z1204,Z1204⟩,⟨(R u46 (R u45 Z2331 45) 46),(R (R Z7192 u16 16) u80 80),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3850⟩,⟨⟨Z495,Z5567,Z495,Z495⟩,⟨(R u93 Z1494 93),Z6402,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2617 113),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4574 u56 56) u120 120)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z5843 u56 56) u120 120),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R Z1759 u102 102),(R Z6594 u123 123),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7776 u108 108) u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z772 u80 80),(R (R Z5858 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,(R Z6608 u116 116),Z1765,Z1765⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7797 u108 108) u116 116),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z162,Z5192,Z162,Z162⟩,⟨(R u29 Z1057 29),(R Z6090 u122 122),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6815 u122 122),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,Z3545⟩,⟨⟨Z334,(R (R Z5399 u56 56) u120 120),Z334,Z334⟩,⟨Z1213,Z6254,Z1213,Z1213⟩,⟨(R u46 (R u45 Z2336 45) 46),(R (R (R Z7200 u16 16) u80 80) u123 123),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3868⟩,⟨⟨Z500,(R (R Z5582 u56 56) u120 120),Z500,Z500⟩,⟨(R u93 Z1499 93),Z6416,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2652 u60 60),(R (R Z7453 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R (R (R Z4607 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4992 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,Z5978,Z907,Z907⟩,⟨Z1823,(R Z6654 u116 116),Z1823,Z1823⟩,Z3324⟩,⟨⟨Z183,(R Z5253 u91 91),Z183,Z183⟩,⟨Z1114,Z6132,Z1114,Z1114⟩,⟨Z2171,(R (R Z6866 u108 108) u122 122),Z2171,Z2171⟩,Z3619⟩,⟨⟨Z366,(R Z5447 u91 91),Z366,Z366⟩,⟨(R u93 Z1286 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2497 49),Z7311,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z4016 u102 102)⟩,⟨⟨Z524,(R (R Z5673 u91 91) u102 102),Z524,Z524⟩,⟨(R u93 Z1534 93),Z6456,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2755 u56 56),(R (R (R Z7474 u16 16) u80 80) u116 116),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5078,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,Z6014,Z960,Z960⟩,⟨Z1845,(R Z6724 u108 108),Z1845,Z1845⟩,Z3382⟩,⟨⟨(R u65 Z233 65),(R (R Z5303 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,(R Z6164 u123 123),Z1147,Z1147⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z7061 u108 108),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3722⟩,⟨⟨(R Z400 u80 80),Z5488,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1375,(R (R Z6330 u16 16) u80 80),Z1375,Z1375⟩,⟨Z2522,(R (R Z7402 u16 16) u80 80),Z2522,Z2522⟩,Z4274⟩,⟨⟨(R Z563 u91 91),(R (R Z5734 u56 56) u120 120),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1582 93),Z6534,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2835 u120 120),(R (R Z7550 u108 108) u123 123),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4788⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5139 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1002,Z6054,Z1002,Z1002⟩,⟨(R u39 Z1996 39),(R (R Z6783 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3488⟩,⟨⟨Z290,(R (R Z5336 u56 56) u120 120),Z290,Z290⟩,⟨Z1191,(R Z6208 u108 108),Z1191,Z1191⟩,⟨(R u109 Z2318 109),(R Z7131 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3813⟩,⟨⟨Z471,(R (R Z5538 u56 56) u120 120),Z471,Z471⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6376 u108 108),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2576 49),(R (R Z7425 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4382⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5788,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6570,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2970 u60 60),(R (R Z7671 u108 108) u123 123),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4894 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5871 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z6616,Z1800,Z1800⟩,(R u128 Z3293 128)⟩,⟨⟨Z166,Z5201,Z166,Z166⟩,⟨(R u93 Z1082 93),Z6102,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6840,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3564⟩,⟨⟨(R Z348 u103 103),(R (R Z5413 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1228,Z6262,Z1228,Z1228⟩,⟨(R u109 Z2409 109),(R Z7265 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3882⟩,⟨⟨Z504,(R Z5596 u91 91),Z504,Z504⟩,⟨(R u29 Z1503 29),(R Z6424 u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2694 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R (R Z4693 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5036,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z5990,Z926,Z926⟩,⟨Z1827,(R (R Z6664 u116 116) u122 122),Z1827,Z1827⟩,Z3333⟩,⟨⟨Z187,(R (R Z5264 u56 56) u120 120),Z187,Z187⟩,⟨Z1128,Z6140,Z1128,Z1128⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z6886 u16 16) u80 80),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3635⟩,⟨⟨(R Z377 u16 16),Z5459,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1316,(R (R Z6302 u16 16) u80 80),Z1316,Z1316⟩,⟨(R u113 Z2507 113),Z7322,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4134⟩,⟨⟨Z536,(R (R Z5679 u91 91) u102 102),Z536,Z536⟩,⟨Z1553,Z6464,Z1553,Z1553⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R (R Z7481 u16 16) u80 80) u123 123),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z4753⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5093 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z984 u91 91),(R Z6022 u123 123),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6733 u16 16) u80 80),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z3399⟩,⟨⟨Z261,(R (R Z5309 u56 56) u120 120),Z261,Z261⟩,⟨Z1158,Z6178,Z1158,Z1158⟩,⟨Z2244,(R (R Z7070 u16 16) u80 80),Z2244,Z2244⟩,Z3756⟩,⟨⟨(R Z405 u80 80),(R (R Z5495 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1381 u28 28),(R (R (R Z6340 u16 16) u80 80) u122 122),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2526 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z4299 u56 56) u120 120)⟩,⟨⟨Z569,Z5746,Z569,Z569⟩,⟨(R Z1604 u91 91),(R Z6542 u108 108),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2839 u103 103),(R Z7571 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4795 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5153 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1017 92),Z6066,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2030,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2030,Z2030⟩,Z3495⟩,⟨⟨(R Z298 u102 102),(R Z5364 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1197,Z6220,Z1197,Z1197⟩,⟨(R u109 Z2322 109),(R Z7154 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3830⟩,⟨⟨Z483,(R (R Z5547 u56 56) u120 120),Z483,Z483⟩,⟨(R u93 Z1487 93),Z6384,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2587 49),(R (R Z7429 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z4405 u56 56) u120 120)⟩,⟨⟨Z714,(R Z5801 u102 102),Z714,Z714⟩,⟨Z1723,(R Z6578 u116 116),Z1723,Z1723⟩,⟨Z3017,(R (R Z7748 u108 108) u116 116),Z3017,Z3017⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4917 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5960,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z6632 u108 108) u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z174,(R Z5213 u102 102),Z174,Z174⟩,⟨Z1096,(R (R Z6112 u16 16) u80 80),Z1096,Z1096⟩,⟨(R u109 Z2122 109),Z6848,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3591⟩,⟨⟨(R Z352 u103 103),(R Z5422 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1239,(R Z6272 u116 116),Z1239,Z1239⟩,⟨(R u109 Z2421 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3886⟩,⟨⟨Z508,Z5641,Z508,Z508⟩,⟨(R u29 Z1508 29),Z6432,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2719 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5052 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,Z5998,Z933,Z933⟩,⟨Z1831,Z6676,Z1831,Z1831⟩,Z3351⟩,⟨⟨Z191,(R (R (R Z5281 u56 56) u102 102) u120 120),Z191,Z191⟩,⟨Z1134,(R Z6148 u116 116),Z1134,Z1134⟩,⟨Z2199,(R (R Z6937 u16 16) u80 80),Z2199,Z2199⟩,Z3642⟩,⟨⟨Z383,Z5467,Z383,Z383⟩,⟨(R Z1330 u28 28),(R (R Z6314 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u113 Z2511 113),(R Z7341 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4165⟩,⟨⟨Z545,(R (R (R Z5698 u56 56) u91 91) u120 120),Z545,Z545⟩,⟨(R u29 Z1557 29),(R Z6472 u116 116),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z7494 u108 108),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5100,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z6034,Z989,Z989⟩,⟨(R (R Z1920 u102 102) u103 103),Z6756,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3427⟩,⟨⟨Z268,Z5317,Z268,Z268⟩,⟨Z1167,Z6186,Z1167,Z1167⟩,⟨Z2253,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2253,Z2253⟩,Z3767⟩,⟨⟨(R u65 Z440 65),(R (R Z5504 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z6352,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u49 Z2530 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4316⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5768,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6550,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2942 u122 122) u123 123),(R (R Z7612 u108 108) u116 116),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩,(R Z4804 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5163 u102 102),Z141,Z141⟩,⟨(R u92 Z1023 92),(R Z6074 u108 108),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u39 Z2035 39),Z6794,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3501⟩,⟨⟨(R u39 Z309 39),(R Z5373 u102 102),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1201,(R (R Z6234 u16 16) u80 80),Z1201,Z1201⟩,⟨(R u109 Z2326 109),Z7180,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3847⟩,⟨⟨Z489,(R Z5557 u102 102),Z489,Z489⟩,⟨(R u93 Z1491 93),(R Z6392 u122 122),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2591 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5813 u56 56) u102 102) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1737,Z6586,Z1737,Z1737⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7754 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4852⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4962 u56 56) u120 120),Z35,Z35⟩,⟨Z883,(R (R Z5970 u16 16) u80 80),Z883,Z883⟩,⟨Z1819,(R (R Z6642 u108 108) u122 122),Z1819,Z1819⟩,Z3318⟩,⟨⟨Z178,Z5240,Z178,Z178⟩,⟨Z1107,Z6120,Z1107,Z1107⟩,⟨Z2151,(R Z6856 u108 108),Z2151,Z2151⟩,Z3615⟩,⟨⟨Z359,(R Z5434 u102 102),Z359,Z359⟩,⟨(R Z1252 u120 120),(R Z6282 u122 122),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u128 Z2469 128),(R (R Z7302 u16 16) u80 80),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3991⟩,⟨⟨Z512,Z5652,Z512,Z512⟩,⟨(R u93 Z1529 93),(R Z6440 u122 122),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2742,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2742,Z2742⟩,Z4733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5064 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z953,(R Z6006 u116 116),Z953,Z953⟩,⟨Z1835,(R Z6694 u123 123),Z1835,Z1835⟩,Z3357⟩,⟨⟨(R (R Z218 u13 13) u37 37),(R (R Z5294 u56 56) u120 120),(R (R Z218 u13 13) u37 37),(R (R Z218 u13 13) u37 37)⟩,⟨Z1143,Z6156,Z1143,Z1143⟩,⟨Z2230,(R (R (R Z6944 u16 16) u80 80) u123 123),Z2230,Z2230⟩,Z3680⟩,⟨⟨Z391,(R Z5476 u102 102),Z391,Z391⟩,⟨(R u92 Z1345 92),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u113 Z2515 113),(R (R Z7386 u116 116) u123 123),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4254⟩,⟨⟨(R Z559 u91 91),(R Z5718 u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1567 29),Z6480,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u39 Z2807 39),(R Z7506 u116 116),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z4774⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5111 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z995,Z6046,Z995,Z995⟩,⟨Z1943,Z6774,Z1943,Z1943⟩,Z3462⟩,⟨⟨Z281,Z5329,Z281,Z281⟩,⟨Z1180,Z6198,Z1180,Z1180⟩,⟨(R Z2263 u60 60),(R (R (R Z7080 u16 16) u80 80) u123 123),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3797⟩,⟨⟨Z455,(R (R (R Z5528 u56 56) u91 91) u120 120),Z455,Z455⟩,⟨(R u124 (R u92 Z1458 92) 124),Z6364,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u113 Z2555 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4336 u102 102)⟩,⟨⟨(R u92 Z605 92),(R (R Z5779 u56 56) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u128 (R u92 Z1650 92) 128),(R Z6558 u122 122),(R u128 (R u92 Z1650 92) 128),(R u128 (R u92 Z1650 92) 128)⟩,⟨Z2966,(R Z7645 u108 108),Z2966,Z2966⟩,Z4815⟩⟩,⟨⟨⟨Z152,Z5181,Z152,Z152⟩,⟨(R u92 Z1032 92),Z6082,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2045,Z6806,Z2045,Z2045⟩,Z3527⟩,⟨⟨Z328,Z5380,Z328,Z328⟩,⟨Z1206,Z6242,Z1206,Z1206⟩,⟨(R u46 (R u45 Z2332 45) 46),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3854⟩,⟨⟨Z496,(R (R Z5568 u56 56) u120 120),Z496,Z496⟩,⟨(R u93 Z1495 93),Z6404,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2626 u116 116) u123 123),(R (R Z7448 u16 16) u80 80),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z5848 u56 56) u120 120),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1760 u102 102),(R Z6596 u123 123),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z3158,(R Z7777 u108 108),Z3158,Z3158⟩,(R Z4859 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27353 ok27353)
