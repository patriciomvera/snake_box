import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s36242 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 1107976776926019622) (lf 77978150488493595035746308)) (node (lf 6509830175) (lf 94568939372588) (lf 1071946878649925664) (lf 6509830175)) (node (lf 4362575917) (lf 963856087936204828) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 864791192469504054) (lf 761883) (lf 761883))) (node (node (lf 13624500363) (lf 3440955) (lf 9076437672385918910476) (lf 13624500363)) (node (lf 15772016811) (lf 107215269642304) (lf 7969930278730879074340) (lf 15772016811)) (node (lf 1026937276964839618) (lf 864777998329970718) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709958095056) (lf 8265105231896812109908) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 46730922074131) (lf 3514795) (lf 8560181039900245147660) (lf 46730922074131)) (node (lf 11215908654132681343016) (lf 8264852997332330070040) (lf 8560262135479863541828) (lf 11215908654132681343016)) (node (lf 8707854109071898132620) (lf 112158642372648) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638249700) (lf 101165472088096) (lf 15638249700) (lf 15638249700))) (node (node (lf 48932092846101) (lf 864780749122306076) (lf 8560172033800502018062) (lf 48932092846101)) (node (lf 135802505322663) (lf 1008889887871205400) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 7527091332868290822190) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800631) (lf 1062926487001071628) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1089541) (lf 3490077) (lf 1098979473275912248) (lf 1089541)) (node (lf 1368227) (lf 963865983540813870) (lf 1071953475719790624) (lf 1368227)) (node (lf 4362592311) (lf 1008892086894460956) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 8265105215404137693238) (lf 1663131) (lf 1663131))) (node (node (lf 112711552966797) (lf 3293509) (lf 936825693675978764) (lf 112711552966797)) (node (lf 97318390292645) (lf 112163272900684) (lf 8781623047872106397734) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 7896161313535881281566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 118757658787928) (lf 1925283) (lf 1925283))) (node (node (lf 117110136316053) (lf 3252619) (lf 9076861010750892507148) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 7895981166252251250712) (lf 9003056057440805912656) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 7084360466799689891884) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676909) (lf 828752501791981604) (lf 15906676909) (lf 15906676909))) (node (node (lf 119309428007049) (lf 89620667678748) (lf 792714901499150356) (lf 119309428007049)) (node (lf 31339772715033) (lf 864776894657396764) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038389123694614) (lf 1008901980485648430) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974905) (lf 1071934785767456782) (lf 974905) (lf 974905)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 972891877848842320) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 98964502765620) (lf 1044943972181000224) (lf 8412526040113556504708)) (node (lf 864796144030826654) (lf 7822194193255813709854) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810637) (lf 1008911876090347584) (lf 1810637) (lf 1810637))) (node (node (lf 96217938911367) (lf 3457357) (lf 9002749775282748817420) (lf 96217938911367)) (node (lf 1433647) (lf 13087260750) (lf 8560181059691454447664) (lf 1433647)) (node (lf 7181279307) (lf 95662343831592) (lf 7181279307) (lf 7181279307)) (node (lf 16443580645) (lf 891797947766325260) (lf 16443580645) (lf 16443580645))) (node (node (lf 84022336846697872777953286) (lf 878287699444989976) (lf 972855590743441422) (lf 84022336846697872777953286)) (node (lf 134702322573461) (lf 8264952076524132401176) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 7822284272944942678060) (lf 14430150867) (lf 14430150867)) (node (lf 16040960209) (lf 936845489918836784) (lf 16040960209) (lf 16040960209))) (node (node (lf 85835946946058649289785356) (lf 107212987547678) (lf 792716001010778134) (lf 85835946946058649289785356)) (node (lf 106115288703129) (lf 774704906270769180) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076770979996205891734) (lf 7527091336166825705524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443613373) (lf 828744803935518742) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 1108015259832991852) (lf 13355901063)) (node (lf 57727112241189) (lf 107215269199936) (lf 8560036937906308562980) (lf 57727112241189)) (node (lf 581699) (lf 810734799177547806) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 116556688949320) (lf 14967038111) (lf 14967038111))) (node (node (lf 5436219425) (lf 3424599) (lf 8560081960708442816524) (lf 5436219425)) (node (lf 7010555477762724118670) (lf 6346382606463792283672) (lf 7969885253729721565240) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 1008906378532012072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798631) (lf 972862741193359374) (lf 7986798631) (lf 7986798631))) (node (node (lf 118209782145159) (lf 89620399243288) (lf 6494001589552452780046) (lf 118209782145159)) (node (lf 30239992635415) (lf 954846689523990552) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974708232082422267924) (lf 1008900880974069804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 1107994370387132486) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572614550798350) (lf 123156241842216) (lf 8560181045397803286550) (lf 86441664369572614550798350)) (node (lf 417819) (lf 7084369465202851627036) (lf 417819) (lf 417819)) (node (lf 48933972287513) (lf 7822338320538517733428) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 134149546344480) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 936845488643768368) (lf 1335429)) (node (lf 53328528777241) (lf 1008900880973979692) (lf 828753594659684384) (lf 53328528777241)) (node (lf 4094009373) (lf 7822338307344378200092) (lf 4094009373) (lf 4094009373)) (node (lf 680011) (lf 1008906378532159542) (lf 680011) (lf 680011))) (node (node (lf 5167489035) (lf 3350935) (lf 7969660049559096819724) (lf 5167489035)) (node (lf 26941055131685) (lf 5235081283) (lf 9002947946860493013028) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 963857187447832606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 85221547507724) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46732801187861) (lf 3211625) (lf 9076689873965052117004) (lf 46732801187861)) (node (lf 12953460909) (lf 810731499300388888) (lf 9076861041537218084932) (lf 12953460909)) (node (lf 44535523106831) (lf 116556688949288) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 107760394469408) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560988180) (lf 107212853280796) (lf 8560181040999756775438) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 6641539521041959993372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 8264961095818015064110) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 675618018558132238) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 972885280779075652) (lf 2483200005)) (node (lf 29140078370853) (lf 95668451393582) (lf 936849882931986464) (lf 29140078370853)) (node (lf 4228309039) (lf 864777994169024542) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 105558351347776) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828892453707914) (lf 3227975) (lf 1071933684510359564) (lf 918828892453707914)) (node (lf 130303739125901) (lf 1008918479804039244) (lf 7305739412282139934768) (lf 130303739125901)) (node (lf 48933703852103) (lf 963857190132301854) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 135250333204598) (lf 1876069) (lf 1876069))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6493929531958414721038) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 6715398552731947221016) (lf 9076843038133824847960) (lf 31339638464533)) (node (lf 5436465225) (lf 8264952087519248678956) (lf 5436465225) (lf 5436465225)) (node (lf 15906676909) (lf 972867689868099620) (lf 15906676909) (lf 15906676909))) (node (node (lf 972878684850667656) (lf 774708756708950046) (lf 1107966880112705556) (lf 972878684850667656)) (node (lf 35737953542169) (lf 1008892084880736284) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610110881991) (lf 8265060175009817395246) (lf 122610110881991) (lf 122610110881991)) (node (lf 958553) (lf 81372987523092) (lf 958553) (lf 958553)))) (node (node (node (lf 4764852231) (lf 3506473) (lf 1107999866670202960) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 100060390514742) (lf 1071971067906097184) (lf 88859811120682653817520134)) (node (lf 4362543137) (lf 6641611579735509680158) (lf 4362543137) (lf 4362543137)) (node (lf 6510338135) (lf 954868682575216704) (lf 6510338135) (lf 6510338135))) (node (node (lf 95668115988618) (lf 3408207) (lf 7231871351402665394188) (lf 95668115988618)) (node (lf 61026049777679) (lf 1008922871206674499) (lf 8560262124484747264048) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 963865983540641832) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676933) (lf 1098963530625744908) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615582834835) (lf 878296495538143256) (lf 1107963581577822222) (lf 100615582834835)) (node (lf 134702591025301) (lf 7527091320773662916632) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 918828887084433452) (lf 14430134419) (lf 14430134419)) (node (lf 16040730801) (lf 1107982273611743280) (lf 16040730801) (lf 16040730801))) (node (node (lf 85837127663780156267462668) (lf 1008913529518686238) (lf 936831191234117654) (lf 85837127663780156267462668)) (node (lf 101717040857240) (lf 7527055294175667142684) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348821) (lf 7527136372163099492404) (lf 53332287348821) (lf 53332287348821)) (node (lf 15839494332) (lf 1107967980832997398) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 83572078723204) (lf 3424565) (lf 6051171644292049518604) (lf 83572078723204)) (node (lf 31339370061861) (lf 105564055650368) (lf 7674638258362913259556) (lf 31339370061861)) (node (lf 1630403) (lf 7084369466302363254814) (lf 1630403) (lf 1630403)) (node (lf 6510321745) (lf 954875276826361932) (lf 6510321745) (lf 6510321745))) (node (node (lf 10035389090458612383756) (lf 3178841) (lf 7674674273965792755724) (lf 10035389090458612383756)) (node (lf 8781505959783715618958) (lf 7526974227183351070744) (lf 8560262128882793775160) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 105558351282216) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257863) (lf 936833944576983060) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026202252887867526) (lf 711654507528044572) (lf 9076545759876487626766) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 7896125281440327368728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530389) (lf 8265105209906579554348) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880243) (lf 639588122027474956) (lf 16577880243) (lf 16577880243))) (node (node (lf 999886538786652302) (lf 13087260712) (lf 9076843001849941131286) (lf 999886538786652302)) (node (lf 1548467) (lf 8264961085922410414108) (lf 1548467) (lf 1548467)) (node (lf 103971162662587912732344344) (lf 98964502855732) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3350935) (lf 828752500516913188) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1107982274484158512) (lf 1335431)) (node (lf 4362346521) (lf 107213927465004) (lf 1107976775717404704) (lf 4362346521)) (node (lf 1581245) (lf 954848888547295260) (lf 1581245) (lf 1581245)) (node (lf 1810643) (lf 8265060179407863906358) (lf 1810643) (lf 1810643))) (node (node (lf 5167620109) (lf 3473729) (lf 7231799293808627335180) (lf 5167620109)) (node (lf 59926672416805) (lf 117653516124227) (lf 6789194543922755797030) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 7822338308443889827870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 10402988064) (lf 1876163) (lf 1876163))) (node (node (lf 83418980840616371656237060) (lf 3244397) (lf 9076734909961325903884) (lf 83418980840616371656237060)) (node (lf 3557187603) (lf 963853888912687128) (lf 9002947965552190685254) (lf 3557187603)) (node (lf 61028197523471) (lf 6715398563727063498796) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 118757658394656) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462613) (lf 89620667285532) (lf 9076734911060837531662) (lf 101715094462613)) (node (lf 1515577) (lf 7526983236581629083676) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 864786791201767470) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 792711608869978126) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 1107993269600436292) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 864790088998453300) (lf 1107986671322202144) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 1008893184392364062) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 105561572573248) (lf 6241755165) (lf 6241755165))) (node (node (lf 3154370575) (lf 3375433) (lf 6493992581253686394892) (lf 3154370575)) (node (lf 130304007577741) (lf 116553870327875) (lf 8707691961886615994416) (lf 130304007577741)) (node (lf 57729796874309) (lf 864785690750451752) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 666609718919331852) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 9076473702282449567758) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 783709903281045528) (lf 9076897090125446414440) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 819749695416352812) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291503) (lf 891803996086911014) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286299) (lf 819744752982736926) (lf 9002758786880050085908) (lf 1286299)) (node (lf 3825639449) (lf 6715389547731715719196) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 95665967972398) (lf 135804250415255) (lf 135804250415255)) (node (lf 860249) (lf 891794099207192596) (lf 860249) (lf 860249)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 1098997065461956696) (lf 9597689991)) (node (lf 127005338427527) (lf 963877534855512118) (lf 1071984262045827104) (lf 127005338427527)) (node (lf 106115557171377) (lf 7527055295275178770462) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376054863) (lf 112155421147208) (lf 6376054863) (lf 6376054863))) (node (node (lf 3288457229) (lf 3539279) (lf 8560036924712169029644) (lf 3288457229)) (node (lf 91277957943850287122137102) (lf 116561319805012) (lf 9076861030542101807152) (lf 91277957943850287122137102)) (node (lf 59928551710733) (lf 864790088797028392) (lf 59928551710733) (lf 59928551710733)) (node (lf 15369543845) (lf 738675560569667598) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834823) (lf 864780748853870616) (lf 7231862345302922264590) (lf 100615582834823)) (node (lf 9002857885867424759956) (lf 7527136356769936703512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 1008900880974020652) (lf 48933972369477) (lf 48933972369477)) (node (lf 15638077617) (lf 972885282054144068) (lf 15638077617) (lf 15638077617))) (node (node (lf 990895282651873428) (lf 94568939094056) (lf 6493992586751244533782) (lf 990895282651873428)) (node (lf 499763) (lf 783712105525526556) (lf 499763) (lf 499763)) (node (lf 6510288983) (lf 8265006135112823734324) (lf 6510288983) (lf 6510288983)) (node (lf 1040481) (lf 101164197019680) (lf 1040481) (lf 1040481)))) (node (node (node (lf 10201669764) (lf 3359031) (lf 7231763265011608305676) (lf 10201669764)) (node (lf 10920940896786378440740) (lf 954870336271843392) (lf 9002803831672416895012) (lf 10920940896786378440740)) (node (lf 46734412161093) (lf 8264961087021922041886) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510288929) (lf 8265096220299510841420) (lf 6510288929) (lf 6510288929))) (node (node (lf 3422740499) (lf 3473755) (lf 7305793435686459179020) (lf 3422740499)) (node (lf 35737416622125) (lf 702645113209454616) (lf 9076870042139403075640) (lf 35737416622125)) (node (lf 114912724033677) (lf 105561572507688) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911015) (lf 936833944711200790) (lf 16040911015) (lf 16040911015))) (node (node (lf 18143619768341) (lf 107212853018652) (lf 9002803819577788989454) (lf 18143619768341)) (node (lf 101717107957911) (lf 963853888912998424) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 7084360467899201519662) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 747674513084563468) (lf 16443662549) (lf 16443662549))) (node (node (lf 18144022470681) (lf 878300894926897196) (lf 792723697592205344) (lf 18144022470681)) (node (lf 1564843) (lf 864776895597117468) (lf 1564843) (lf 1564843)) (node (lf 123709622493337) (lf 963869284760207412) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 1044925282631090212) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 972878683709308984) (lf 1597579)) (node (lf 303139) (lf 864786790463569966) (lf 936845484885409824) (lf 303139)) (node (lf 12684992669) (lf 7896161312436369653788) (lf 12684992669) (lf 12684992669)) (node (lf 1827019) (lf 1008906378532208694) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093899) (lf 3178821) (lf 792710503452639244) (lf 112710479093899)) (node (lf 90673421238059478307651620) (lf 10939777096) (lf 8707655927592038826022) (lf 90673421238059478307651620)) (node (lf 126458200121538) (lf 954849988058923038) (lf 126458200121538) (lf 126458200121538)) (node (lf 1892547) (lf 101165472743480) (lf 1892547) (lf 1892547))) (node (node (lf 86321931657349) (lf 3244399) (lf 9076770938758344933388) (lf 86321931657349)) (node (lf 12148170899) (lf 7084324427007554584600) (lf 9003056051943247773766) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 783720898397323308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639370194458083372) (lf 135247849324571) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 119309428007063) (lf 963877533110681628) (lf 8781695092272004923406) (lf 119309428007063)) (node (lf 3825655861) (lf 8264852999531353325596) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 864786794422992942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 936826796946096142) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 1062958372838277190) (lf 11074117765)) (node (lf 810742502000967812) (lf 1008905283517022260) (lf 1044942872669356064) (lf 810742502000967812)) (node (lf 12953575583) (lf 7084324430306089467934) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 8265060184905422045248) (lf 15101304989) (lf 15101304989))) (node (node (lf 43432789794827) (lf 3539273) (lf 7674584201973245181964) (lf 43432789794827)) (node (lf 8707655931444491223180) (lf 123151745400899) (lf 7969876242132420296752) (lf 8707655931444491223180)) (node (lf 12101532535098593321030) (lf 963864884028997672) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7852564549) (lf 738667312957390860) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830836387863) (lf 3539327) (lf 828740400520101902) (lf 47830836387863)) (node (lf 93091568025198314593222676) (lf 7084360455804573614104) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 819749698637578284) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1071947981182058534) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286173) (lf 878307491057238046) (lf 9076680871163843870740) (lf 1286173)) (node (lf 3825541145) (lf 774704903049543708) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 963865986225324078) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872483031964266987576) (lf 1062930885047582740) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 10134610055) (lf 3408175) (lf 1099005861554978920) (lf 10134610055)) (node (lf 1035927981061849222) (lf 100066497904694) (lf 1108019656671526944) (lf 1035927981061849222)) (node (lf 106115624304816) (lf 8264925058224903012382) (lf 106115624304816) (lf 106115624304816)) (node (lf 6375989279) (lf 117653516173384) (lf 6375989279) (lf 6375989279))) (node (node (lf 5436219407) (lf 3473749) (lf 7231916387398939181068) (lf 5436219407)) (node (lf 97318524477583) (lf 117660831432790) (lf 7969876246530466807864) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 100060390408232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986864231) (lf 828747553117241358) (lf 7986864231) (lf 7986864231))) (node (node (lf 118209782145171) (lf 107212584894488) (lf 8560027918612425900046) (lf 118209782145171)) (node (lf 1499191) (lf 8265006119719660945432) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 7896125292435443646508) (lf 64327135043605) (lf 64327135043605)) (node (lf 130857723101360) (lf 936857584546742342) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 18144022421519) (lf 105564055535656) (lf 9076545764274534137878) (lf 18144022421519)) (node (lf 516147) (lf 7822230220953321111580) (lf 516147) (lf 516147)) (node (lf 5973401625) (lf 954862082686779444) (lf 5973401625) (lf 5973401625)) (node (lf 211114689036352) (lf 118756383326240) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 11476770955) (lf 3506487) (lf 8559928838321111941132) (lf 11476770955)) (node (lf 11745468587) (lf 1008911880586788928) (lf 9002839860469435924516) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 864777995108745246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 1008922871206674510) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 12013723795) (lf 3375457) (lf 8707745985290935238668) (lf 12013723795)) (node (lf 35737416605737) (lf 711652308840333336) (lf 9076689904751377694788) (lf 35737416605737)) (node (lf 130305886822541) (lf 117653516124200) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 1107970730551590934) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 48930482233367) (lf 810733699330375708) (lf 8560117990604973473806) (lf 48930482233367)) (node (lf 101717107859607) (lf 8265096191712208519192) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 7822230230848925761582) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 891789701160681484) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214846489) (lf 94562832375852) (lf 936838887815544864) (lf 2214846489)) (node (lf 1400987) (lf 864776898818342940) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 864791189248278582) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 891803994811842598) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1106053) (lf 3277077) (lf 828759097586679856) (lf 1106053)) (node (lf 53330676293663) (lf 954870334929666092) (lf 1098968476816801824) (lf 53330676293663)) (node (lf 4362575901) (lf 1008892084880998428) (lf 4362575901) (lf 4362575901)) (node (lf 778323) (lf 918834384642572342) (lf 778323) (lf 778323))) (node (node (lf 7453250302387237781643) (lf 3473723) (lf 666609712812425228) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 112155286896707) (lf 8560226089090658467876) (lf 15771984011)) (node (lf 954875284410613892) (lf 918821190503039006) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709958062288) (lf 963886876946251860) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 29139004497941) (lf 3162467) (lf 8707754992490189996044) (lf 29139004497941)) (node (lf 106114751783085) (lf 711652312464211992) (lf 9076770969544670511172) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 123151745400872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 101163324604448) (lf 7449976939) (lf 7449976939))) (node (node (lf 48932092911641) (lf 864776894858919964) (lf 9076680867865308987406) (lf 48932092911641)) (node (lf 135801968320663) (lf 711654505716105244) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 819750794927980590) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 1071933686255829004) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 1107986672530669624) (lf 1409392645)) (node (lf 1400995) (lf 1008901984982138926) (lf 1107982273275625504) (lf 1400995)) (node (lf 4362592303) (lf 774706000279437342) (lf 4362592303) (lf 4362592303)) (node (lf 999920077649821850) (lf 963870384271835190) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 774704907278172292) (lf 3342661) (lf 972854491231813644) (lf 774704907278172292)) (node (lf 97318390292621) (lf 954875276826345539) (lf 9076770953051996094502) (lf 97318390292621)) (node (lf 44535120453701) (lf 8265096195010743402526) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 127553751810152) (lf 1990851) (lf 1990851))) (node (node (lf 99516339626117) (lf 3375481) (lf 6051198666989325418510) (lf 99516339626117)) (node (lf 1482805) (lf 8264916047727113371672) (lf 9076843033735778336848) (lf 1482805)) (node (lf 53331750412365) (lf 810742495758942252) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941709) (lf 882795697320525860) (lf 1941709) (lf 1941709))) (node (node (lf 828746454143238280) (lf 85770363232284) (lf 828743699054985236) (lf 828746454143238280)) (node (lf 3825655849) (lf 85766739132444) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 95665967923246) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815065) (lf 1098956383531728910) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 1044949471886901328) (lf 7231862348606289805445)) (node (lf 1368103) (lf 864791194952532022) (lf 1071965570347876384) (lf 1368103)) (node (lf 1581121) (lf 7895981169550786134046) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 105561572622400) (lf 14832738461) (lf 14832738461))) (node (node (lf 783713206178758790) (lf 3490125) (lf 9076536751577721241612) (lf 783713206178758790)) (node (lf 26941189316623) (lf 963886874261880899) (lf 8707755012281399296048) (lf 26941189316623)) (node (lf 15772262603) (lf 918829986595848232) (lf 15772262603) (lf 15772262603)) (node (lf 15638241477) (lf 936833944040112140) (lf 15638241477) (lf 15638241477))) (node (node (lf 84023517438318590189256710) (lf 878288798956634136) (lf 1044913185855111182) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 810731504266543128) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 7896071249239915102252) (lf 16309199059) (lf 16309199059)) (node (lf 16040960177) (lf 972874284790382640) (lf 16040960177) (lf 16040960177))) (node (node (lf 85837127537679366701088780) (lf 963857187447791646) (lf 828744798566613014) (lf 85837127537679366701088780)) (node (lf 864792845495992472) (lf 6715398554930970476572) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061472918) (lf 8264961099116549947444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16376496348) (lf 972859992011636758) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 1108019657879502964) (lf 13356032135)) (node (lf 31339370061863) (lf 918839888039215168) (lf 6789194542823244169252) (lf 31339370061863)) (node (lf 614467) (lf 7896017198347805163550) (lf 614467) (lf 614467)) (node (lf 123160269340830) (lf 1008923970718318664) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1225005489071439884) (lf 3473751) (lf 9076590794773249785868) (lf 1225005489071439884)) (node (lf 8781505959783715651750) (lf 6420169582758764707864) (lf 8560181064089500958776) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 100064014286888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 6912794663) (lf 1044920335231418382) (lf 6912794663) (lf 6912794663))) (node (node (lf 6715326495144419672198) (lf 83571339976728) (lf 6789149494732342476814) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 1008889885857742872) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 94566456344620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662547) (lf 1044949473161969744) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572064459407374) (lf 123151745310760) (lf 7969930271034297679894) (lf 86441664369572064459407374)) (node (lf 1007667) (lf 819740898920677404) (lf 1007667) (lf 1007667)) (node (lf 5973385241) (lf 8265060178308352278580) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 135249057988640) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 972874285662797872) (lf 1597573)) (node (lf 4362346525) (lf 1008913530458210348) (lf 972868784883023904) (lf 4362346525)) (node (lf 12953559221) (lf 7896125283639350624284) (lf 12953559221) (lf 12953559221)) (node (lf 1007699) (lf 100064014434358) (lf 1007699) (lf 1007699))) (node (node (lf 42333143932939) (lf 3375425) (lf 9076464693983683182604) (lf 42333143932939)) (node (lf 24741897609229) (lf 13086867528) (lf 9076734923155465437220) (lf 24741897609229)) (node (lf 1630279) (lf 1008893184392626206) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 85221681725454) (lf 1892581) (lf 1892581))) (node (node (lf 83417800140907063963435012) (lf 3342697) (lf 8560226075896518934540) (lf 83417800140907063963435012)) (node (lf 105564995961004) (lf 819738698689347608) (lf 7969930297422576746566) (lf 105564995961004)) (node (lf 61028331806735) (lf 1008923970718318632) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 108862053597216) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028833030774806) (lf 918823944650850332) (lf 9076689875064563744782) (lf 10330573028833030774806)) (node (lf 9076626847213796245654) (lf 6715326497336932417564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 819750798149206062) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259798) (lf 78074452639758) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 1044942874817134660) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 107214061682734) (lf 972878680487821344) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 86866250760222) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 954868679756546112) (lf 6510321693) (lf 6510321693))) (node (node (lf 7527046286980775231620) (lf 3260743) (lf 1098955282677235724) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 112161125810252) (lf 7674674293757002055728) (lf 97318390243469)) (node (lf 57729796874311) (lf 1008893186406088734) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 698136016963354636) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7305586271203111387150) (lf 7822122132367603810436)) (node (lf 64325255864341) (lf 7084333434206809341976) (lf 9076861052532334362712) (lf 64325255864341)) (node (lf 6510223439) (lf 810742499382820908) (lf 6510223439) (lf 6510223439)) (node (lf 15906480301) (lf 1044925283906158628) (lf 15906480301) (lf 15906480301))) (node (node (lf 972878684850651272) (lf 783715955963707422) (lf 6493992585651732906004) (lf 972878684850651272)) (node (lf 4362543157) (lf 85770363011100) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881943) (lf 918829989951537198) (lf 122610110881943) (lf 122610110881943)) (node (lf 958521) (lf 792714907404861460) (lf 958521) (lf 958521)))) (node (node (node (lf 2617434119) (lf 3375405) (lf 1044953869933412440) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 107214598111286) (lf 1107999865461932064) (lf 88859811120685952352403462)) (node (lf 4362477601) (lf 6715398556030482104350) (lf 4362477601) (lf 4362477601)) (node (lf 6510338127) (lf 8265105220901695832128) (lf 6510338127) (lf 6510338127))) (node (node (lf 95668115988614) (lf 3440975) (lf 7305658327697637818380) (lf 95668115988614)) (node (lf 91276186993368266130636814) (lf 1008922877850550356) (lf 8707836077074692112432) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 1008901980485435432) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 698140415144149006) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301511) (lf 783715955561054232) (lf 6125057700878335901710) (lf 87421443301511)) (node (lf 134702322458773) (lf 819738700300075032) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 94563235069996) (lf 16309182611) (lf 16309182611)) (node (lf 15906709713) (lf 891820483057057819) (lf 15906709713) (lf 15906709713))) (node (node (lf 103914386137229) (lf 89620801896478) (lf 972859988789952534) (lf 103914386137229)) (node (lf 105565532897432) (lf 783712102304301084) (lf 105565532897432) (lf 105565532897432)) (node (lf 48934106603593) (lf 864790089736650804) (lf 48934106603593) (lf 48934106603593)) (node (lf 134156258083004) (lf 90169080578080) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 9195012228) (lf 3473717) (lf 6124958620587021942796) (lf 9195012228)) (node (lf 57727649128485) (lf 105558351306816) (lf 7969786163542802956324) (lf 57727649128485)) (node (lf 1663171) (lf 819741998432305182) (lf 1663171) (lf 1663171)) (node (lf 6510321697) (lf 963882476215320652) (lf 6510321697) (lf 6510321697))) (node (node (lf 1225023082331373582) (lf 3359067) (lf 7969822179145682452492) (lf 1225023082331373582)) (node (lf 8781505959233624260750) (lf 702645109988229144) (lf 9076770962947600744504) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 954868679756480552) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 85222217744406) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551489900678) (lf 878288799225069596) (lf 6789194530728616263694) (lf 7896026205551489900678)) (node (lf 93696104703966975552176150) (lf 8265060162915189489688) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 963864886713696300) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 675616919046504460) (lf 16309182643) (lf 16309182643))) (node (node (lf 999903581552459926) (lf 783720904101576748) (lf 9076861016248450646038) (lf 999903581552459926)) (node (lf 1548459) (lf 819740902544556060) (lf 1548459) (lf 1548459)) (node (lf 123709622509781) (lf 8265096207105371308084) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 891802895300214820) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 882806691161735224) (lf 1597575)) (node (lf 6509830169) (lf 810743601377476654) (lf 828759092217905184) (lf 6509830169)) (node (lf 12685058221) (lf 963856087936253980) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 918834387998048310) (lf 1810635) (lf 1810635))) (node (node (lf 5167751181) (lf 3506497) (lf 7305586270103599759372) (lf 5167751181)) (node (lf 59926672416781) (lf 117660831105096) (lf 7231916401692590342182) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 7896125284738862252062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 90170356465700) (lf 1876131) (lf 1876131))) (node (node (lf 86321931657363) (lf 3309933) (lf 8560262104693537964044) (lf 86321931657363)) (node (lf 7717953587) (lf 1008889885857480728) (lf 9076734941847163109446) (lf 7717953587)) (node (lf 100949364644900102929465414) (lf 7084333445201925619756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639370194860933196) (lf 118755510911008) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 119307280507029) (lf 85767142006812) (lf 8560262105793049591822) (lf 119307280507029)) (node (lf 35737953558581) (lf 711654508266242076) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003799) (lf 7822284274044454305838) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805122822326) (lf 828740405889007630) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 936857583271673926) (lf 11074084997)) (node (lf 99517413499013) (lf 98960878886964) (lf 891820483057057824) (lf 99517413499013)) (node (lf 8523341855) (lf 86869874638878) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 918839882334961728) (lf 15101305045) (lf 15101305045))) (node (node (lf 5301854223) (lf 3408201) (lf 6789140486433576091660) (lf 5301854223)) (node (lf 130303739076749) (lf 117653516173379) (lf 8781478938181588418608) (lf 130303739076749)) (node (lf 57730333745221) (lf 94562832187432) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852630117) (lf 85221546655756) (lf 7852630117) (lf 7852630117))) (node (node (lf 7822230220957885309060) (lf 3441023) (lf 738668406630514702) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 8264925054926368129048) (lf 9076897092324469669996) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 7822239236948668891180) (lf 6510223433) (lf 6510223433)) (node (lf 69826438094895) (lf 936839992360697894) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302683) (lf 819741998096760862) (lf 9002803822876323872788) (lf 1302683)) (node (lf 35737953443865) (lf 7084324429206577840156) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116164807) (lf 8265096203806836424750) (lf 135804116164807) (lf 135804116164807)) (node (lf 860217) (lf 936830095480979476) (lf 860217) (lf 860217)))) (node (node (node (lf 10134560903) (lf 3506477) (lf 1108004264716714072) (lf 10134560903)) (node (lf 819750800901554310) (lf 1008906383028650038) (lf 1108013059601661984) (lf 819750800901554310)) (node (lf 869299194305118384) (lf 783713201815928862) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523604055) (lf 954875276826345544) (lf 8523604055) (lf 8523604055))) (node (node (lf 5435940877) (lf 3375445) (lf 8707610877302113878028) (lf 5435940877)) (node (lf 97318524510375) (lf 1008923970718318659) (lf 9076870037741356564528) (lf 97318524510375)) (node (lf 59928820162629) (lf 98960878764072) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944167) (lf 738668412469018638) (lf 7449944167) (lf 7449944167))) (node (node (lf 118207768879239) (lf 864774695835664408) (lf 7305649321597894688782) (lf 118207768879239)) (node (lf 9002839869819446395028) (lf 864774696573861912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 94566456295468) (lf 46734814781461) (lf 46734814781461)) (node (lf 130857723298000) (lf 1044942876092203076) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 990895282651873420) (lf 95668450738216) (lf 7674584207470803320854) (lf 990895282651873420)) (node (lf 499755) (lf 810733699665920028) (lf 499755) (lf 499755)) (node (lf 53332287348761) (lf 864790092957876276) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040449) (lf 107761266884640) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1138699) (lf 3408183) (lf 7305550241306580729868) (lf 1138699)) (node (lf 10920940896786848227364) (lf 963875879145463872) (lf 9076590807967389319204) (lf 10920940896786848227364)) (node (lf 55531042086981) (lf 819742002056183838) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510223393) (lf 954875279644983372) (lf 6510223393) (lf 6510223393))) (node (node (lf 10134659219) (lf 3490139) (lf 7674728317161321299980) (lf 10134659219)) (node (lf 3288719405) (lf 6346391613663047041048) (lf 7674737355146901635140) (lf 3288719405)) (node (lf 130306155323533) (lf 112155286896680) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781959) (lf 972862741730230294) (lf 16577781959) (lf 16577781959))) (node (node (lf 31337759301653) (lf 774708756574732316) (lf 9076590795872761413646) (lf 31337759301653)) (node (lf 135802102669491) (lf 1008889885857792024) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 810743595270570030) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662517) (lf 792710509358350348) (lf 16443662517) (lf 16443662517))) (node (node (lf 2214846493) (lf 819749701120606252) (lf 828752495148040224) (lf 2214846493)) (node (lf 1564827) (lf 7822284264148849655836) (lf 1564827) (lf 1564827)) (node (lf 123159866687700) (lf 1008905281033994292) (lf 123159866687700) (lf 123159866687700)) (node (lf 3383707) (lf 1062939681140604964) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335443) (lf 3391773) (lf 1044936277747367992) (lf 1335443)) (node (lf 319523) (lf 107214061240366) (lf 972874282441244704) (lf 319523)) (node (lf 1548461) (lf 8265096193911231774748) (lf 1548461) (lf 1548461)) (node (lf 1826971) (lf 100064014483510) (lf 1826971) (lf 1826971))) (node (node (lf 95118293049477) (lf 3195205) (lf 828739301008474124) (lf 95118293049477)) (node (lf 90673421184014633310388236) (lf 8456306755) (lf 9076590809066900946982) (lf 90673421184014633310388236)) (node (lf 117661100425350) (lf 963857187447881758) (lf 117661100425350) (lf 117661100425350)) (node (lf 1892515) (lf 107762542510148) (lf 1892515) (lf 1892515))) (node (node (lf 99516339658901) (lf 3285391) (lf 8707908114877520871436) (lf 99516339658901)) (node (lf 16308936883) (lf 774702703623634968) (lf 9076843028238220197958) (lf 16308936883)) (node (lf 100949364644900102929432590) (lf 7895990184446622285868) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941739) (lf 135250333057056) (lf 1941739) (lf 1941739))) (node (node (lf 101715094446217) (lf 1008895937198424092) (lf 9076861011850404134926) (lf 101715094446217)) (node (lf 35737953558569) (lf 711654511487467548) (lf 35737953558569) (lf 35737953558569)) (node (lf 103366625961301253300994070) (lf 918829986596061230) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 972855593965125646) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 1071965572093034566) (lf 13221601413)) (node (lf 1026919682631049378) (lf 1008905279020490804) (lf 1107993268392067104) (lf 1026919682631049378)) (node (lf 12819292335) (lf 774706002158518302) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 918839885556187200) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863536651) (lf 3375437) (lf 8560027917512914272268) (lf 43433863536651)) (node (lf 8707709976289488486540) (lf 123158389325902) (lf 8560172052492199690288) (lf 8707709976289488486540)) (node (lf 12101532535098593321028) (lf 1008900880973791272) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7852564517) (lf 792718755963994124) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832447000599) (lf 3277185) (lf 882783596853854222) (lf 47832447000599)) (node (lf 101716973740197) (lf 810731500642664472) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 864785691287486508) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 1107976778201088038) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888187405) (lf 86866250981406) (lf 7969885233938512265236) (lf 18143888187405)) (node (lf 106115288719541) (lf 7822194192156302082076) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571270) (lf 1008901982499110958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 1107966881321369620) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 1108013060809736296) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 100064014393398) (lf 6494001601647080685604) (lf 8486322024707295297670)) (node (lf 106115624272048) (lf 783713205037154334) (lf 106115624272048) (lf 106115624272048)) (node (lf 8523603999) (lf 123151745400904) (lf 8523603999) (lf 8523603999))) (node (node (lf 3288604685) (lf 3539285) (lf 7305703363693911605260) (lf 3288604685)) (node (lf 96218744414351) (lf 123153758814275) (lf 8560172056890246201400) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 918834384642424872) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927751) (lf 882783600545136654) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488007) (lf 963853888912908312) (lf 8781388847497343172622) (lf 100615985488007)) (node (lf 31339772698647) (lf 864774699795087384) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 8265060173910305767468) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130857454665904) (lf 972886381565771846) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 86440483642843358226989070) (lf 105557613084712) (lf 6789194535126662774806) (lf 86440483642843358226989070)) (node (lf 516139) (lf 7896017197248293535772) (lf 516139) (lf 516139)) (node (lf 6510288981) (lf 963869282075738164) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 127552476479520) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3522871) (lf 8707502790911056789516) (lf 13624254603)) (node (lf 11611234443) (lf 1008911876090257472) (lf 9076626836764408348708) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 7822284265248361283614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 116556688949326) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14161207443) (lf 3408225) (lf 9002893890470824935436) (lf 14161207443)) (node (lf 3288703017) (lf 7526983234382605828120) (lf 8707800059272789360708) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 123151745351720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 90170355646496) (lf 1908841) (lf 1908841))) (node (node (lf 48932092846103) (lf 878300893853155356) (lf 7305793436785970806798) (lf 48932092846103)) (node (lf 135802102669479) (lf 954846692342661144) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 8264952088618760306734) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 936825697434468364) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 35736342749209) (lf 107213927022636) (lf 972867685371379744) (lf 35736342749209)) (node (lf 855787295240175770) (lf 918820090991411228) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761939) (lf 7822284278442500816950) (lf 761939) (lf 761939)) (node (lf 3457297) (lf 972868788104658982) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1138821) (lf 3293461) (lf 882802293115224112) (lf 1138821)) (node (lf 2214830105) (lf 963864884029186092) (lf 1107975676205760544) (lf 2214830105)) (node (lf 4094074925) (lf 85770363273244) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 100060793208886) (lf 778315) (lf 778315))) (node (node (lf 1155085) (lf 3506491) (lf 6493920523659648335884) (lf 1155085)) (node (lf 8633859947400709554314) (lf 112163272884296) (lf 8707800041680603316260) (lf 8633859947400709554314)) (node (lf 1026932878448541828) (lf 86866653675550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709823844560) (lf 1008922873220038740) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 46731190542357) (lf 3309923) (lf 8781541968785162420236) (lf 46731190542357)) (node (lf 11879702701) (lf 774702701744554008) (lf 9003056050843736145988) (lf 11879702701)) (node (lf 8707854109071898083468) (lf 8456355880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 107756703186971) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428900450345598996) (lf 878307490923020316) (lf 7674737325460087685134) (lf 10330428900450345598996)) (node (lf 7010591510958326464662) (lf 6346391615862070296604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 7822239238048180518958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 1098955284020101132) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 891820487486259268) (lf 2483134469)) (node (lf 1466531) (lf 1008901980485607470) (lf 882806686598234144) (lf 1466531)) (node (lf 4362592287) (lf 783713199668396062) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 1008906380545622070) (lf 1810525) (lf 1810525))) (node (node (lf 918820095354028164) (lf 3162439) (lf 1044912086343483404) (lf 918820095354028164)) (node (lf 130304007577771) (lf 963882476215304259) (lf 9076861025044543668262) (lf 130304007577771)) (node (lf 48933166964805) (lf 954849990877544478) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 130852286693486) (lf 1990819) (lf 1990819))) (node (node (lf 117108525670533) (lf 3449251) (lf 675618011578810382) (lf 117108525670533)) (node (lf 31339638579237) (lf 774702707247513624) (lf 9076861048134287851600) (lf 31339638579237)) (node (lf 5436465229) (lf 7527082324569524437036) (lf 5436465229) (lf 5436465229)) (node (lf 1941677) (lf 891802896575283236) (lf 1941677) (lf 1941677))) (node (node (lf 972861642219094152) (lf 107212853723164) (lf 882786895388737556) (lf 972861642219094152)) (node (lf 3825655833) (lf 918820090991149084) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 918829986730311726) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815033) (lf 1107963582786486286) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1062963870396416080) (lf 1105927)) (node (lf 30239724216359) (lf 864791188510081078) (lf 1107994367903711264) (lf 30239724216359)) (node (lf 35737953509409) (lf 8264916051025648255006) (lf 35737953509409) (lf 35737953509409)) (node (lf 1810589) (lf 7896161332227578953792) (lf 1810589) (lf 1810589))) (node (node (lf 86871016292486) (lf 3539277) (lf 6494001588452941152268) (lf 86871016292486)) (node (lf 61026184060967) (lf 963886881576763476) (lf 7969930285327948841008) (lf 61026184060967)) (node (lf 13758980235) (lf 95662746484776) (lf 13758980235) (lf 13758980235)) (node (lf 15638241445) (lf 1044920335097200652) (lf 15638241445) (lf 15638241445))) (node (node (lf 84023517546404981246148614) (lf 89620398538776) (lf 1062927584633028622) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 7084369463003828371480) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 8265006130714777223212) (lf 14295916691) (lf 14295916691)) (node (lf 16040927441) (lf 1044931880975925296) (lf 16040927441) (lf 16040927441))) (node (node (lf 85837127663781805736280084) (lf 1008895937332641822) (lf 882787994900365334) (lf 85837127663781805736280084)) (node (lf 105565532897460) (lf 7084333436405832597532) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 819754096684089396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16376496316) (lf 1044917586049695766) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 7305658333200028598407) (lf 3375413) (lf 5534662810227242549260) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 918839882200670272) (lf 7231916400593078714404) (lf 57727649128487)) (node (lf 680003) (lf 8264952079822667284510) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 117656200593480) (lf 1843297) (lf 1843297))) (node (node (lf 1225023081257484300) (lf 3490135) (lf 7231952416195958210572) (lf 1225023081257484300)) (node (lf 8781442908838841073806) (lf 7084252369413516525592) (lf 7969930289725995352120) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 105557948629032) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927463) (lf 1071941932995690510) (lf 16040927463) (lf 16040927463))) (node (node (lf 7895918115861830975622) (lf 107212585287704) (lf 7305658328797149446158) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 83571340017688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400518164) (lf 8265096202707324796972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662515) (lf 1044953871208480856) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014031999119) (lf 123158389325864) (lf 8560262110191096102934) (lf 105014031999119)) (node (lf 94905178124558540946620442) (lf 7527091322972686172188) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288921) (lf 918833288486420532) (lf 6510288921) (lf 6510288921)) (node (lf 3318163) (lf 747687707224096804) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 1044931879700856880) (lf 1138823)) (node (lf 6509830173) (lf 94568939765804) (lf 1044926379994693664) (lf 6509830173)) (node (lf 12953559213) (lf 8265060165114212745244) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608356753915930) (lf 918834384776822838) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217674763) (lf 3408193) (lf 675616912067182604) (lf 42334217674763)) (node (lf 59926403964965) (lf 116553870278723) (lf 9076770951952484466724) (lf 59926403964965)) (node (lf 47834058006599) (lf 86869874901022) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 85222084378644) (lf 1925349) (lf 1925349))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 8707800028486463782924) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 864774695634141208) (lf 8560226107782356140102) (lf 1466419)) (node (lf 43435743043599) (lf 117656200593448) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 108859906113568) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573028833030774804) (lf 918820090991370268) (lf 7969930266636251168782) (lf 10330573028833030774804)) (node (lf 9076653869361651826838) (lf 7084261378811794538524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 864786790799114286) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259766) (lf 738668413341433870) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 1062957273326649412) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 819754099167117364) (lf 1044936275599491104) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 86866653413406) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 963875879145504832) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828892453707908) (lf 3293511) (lf 1107962482066194444) (lf 918828892453707908)) (node (lf 130304007577765) (lf 112158642372675) (lf 7969822198936891752496) (lf 130304007577765)) (node (lf 57730333745223) (lf 783720896249823272) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 666609712476880908) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957885309074) (lf 3359103) (lf 7674521152677973508110) (lf 7822230220957885309074)) (node (lf 64324987297813) (lf 783709902878392344) (lf 9076897081329353392216) (lf 64324987297813)) (node (lf 53331750395977) (lf 819749695013699628) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 828753601303609382) (lf 1957999) (lf 1957999))) (node (node (lf 237595) (lf 810737553727979550) (lf 7674584206371291693076) (lf 237595)) (node (lf 31339638497305) (lf 6420241642551826022428) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804250415303) (lf 963865983540903982) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597337) (lf 828743704423890964) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 1062968268442927192) (lf 4764917767)) (node (lf 100617059360903) (lf 918834390481076278) (lf 1044953867785797664) (lf 100617059360903)) (node (lf 96716463925156082222497824) (lf 7084333437505344225310) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8523620447) (lf 963875881829974080) (lf 8523620447) (lf 8523620447))) (node (node (lf 783713206178758790) (lf 3457359) (lf 7674593209172499939340) (lf 783713206178758790)) (node (lf 91277957943850287122169894) (lf 116559172321364) (lf 8781623053369664536624) (lf 91277957943850287122169894)) (node (lf 44535388921925) (lf 95665967710248) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 85221680873486) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615985504407) (lf 810737553325326360) (lf 6493992582353198022670) (lf 100615985504407)) (node (lf 6936804533563976614036) (lf 8264961083723387158552) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 954857684640268332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906709681) (lf 891820488761327684) (lf 15906709681) (lf 15906709681))) (node (node (lf 846763051944411276) (lf 86869874860062) (lf 1044917583901622294) (lf 846763051944411276)) (node (lf 105565532881048) (lf 7822203199355556839452) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973401685) (lf 7822284277342989189172) (lf 5973401685) (lf 5973401685)) (node (lf 8523800687) (lf 91268592222240) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 83572078723204) (lf 3506485) (lf 6493893502061884063756) (lf 83572078723204)) (node (lf 57728185999397) (lf 107215269249088) (lf 8560081973902582349860) (lf 57728185999397)) (node (lf 1728707) (lf 819741998834958366) (lf 1728707) (lf 1728707)) (node (lf 6510288977) (lf 1008918473160114252) (lf 6510288977) (lf 6510288977))) (node (node (lf 1225023082331373580) (lf 3391835) (lf 8560117989505461846028) (lf 1225023082331373580)) (node (lf 1450033) (lf 7895909108658213191704) (lf 9076843020541638803512) (lf 1450033)) (node (lf 130305886871693) (lf 963875879145439272) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 747682760361295894) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551422750854) (lf 89620666974236) (lf 7674638246268285353998) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 918817895323631640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 1008900882987483180) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 76974941011980) (lf 2007157) (lf 2007157))) (node (node (lf 999903581552459918) (lf 878297596391964716) (lf 9076870023447705403414) (lf 999903581552459918)) (node (lf 1548443) (lf 864776895194464284) (lf 1548443) (lf 1548443)) (node (lf 119311441764505) (lf 954862085505450036) (lf 119311441764505) (lf 119311441764505)) (node (lf 3482023) (lf 936838891574001700) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3473689) (lf 891813890416492600) (lf 1204363)) (node (lf 53330676293657) (lf 819750800632234030) (lf 882802288551657504) (lf 53330676293657)) (node (lf 12685058205) (lf 1008892084881047580) (lf 12685058205) (lf 12685058205)) (node (lf 1810587) (lf 954863182198456374) (lf 1810587) (lf 1810587))) (node (node (lf 42334217805837) (lf 3522881) (lf 738667307118886924) (lf 42334217805837)) (node (lf 59926403915789) (lf 123151745351747) (lf 7969786164642314584102) (lf 59926403915789)) (node (lf 98531217821735768159698950) (lf 8265060166213724373022) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 91269868093478) (lf 1925351) (lf 1925351))) (node (node (lf 99516071190675) (lf 3342701) (lf 8707836057283482812428) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 83571339755544) (lf 8560262136579375169606) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 783720897994670124) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 127553751547936) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094462601) (lf 954848888547205148) (lf 8781623034677966864398) (lf 101715094462601)) (node (lf 31339772813353) (lf 7822131141761518780444) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641372183) (lf 7896071250339426730030) (lf 52232641372183) (lf 52232641372183)) (node (lf 1112522164304265398) (lf 882783601417551886) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 972886380290703430) (lf 13221568645)) (node (lf 125906229502117) (lf 918841538447507508) (lf 936856480001851424) (lf 125906229502117)) (node (lf 12953575607) (lf 6420241643651337650206) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 7822338327135587500096) (lf 15101305037) (lf 15101305037))) (node (node (lf 5301985295) (lf 3457353) (lf 7231862344203410636812) (lf 5301985295)) (node (lf 6936768500368374268044) (lf 117660831105102) (lf 9076626843361478115376) (lf 6936768500368374268044)) (node (lf 57730333810761) (lf 918828887084204072) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693637) (lf 76974068596748) (lf 7315693637) (lf 7315693637))) (node (node (lf 1237015) (lf 3473791) (lf 747675606019473422) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 783709906502271000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101206733) (lf 7896026213243641315372) (lf 15101206733) (lf 15101206733)) (node (lf 13503584176538450182190) (lf 972868789379727398) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1269907) (lf 864780749256523806) (lf 7969876226739257507860) (lf 1269907)) (node (lf 4362543145) (lf 774704902646890524) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 954858786970566702) (lf 118211661586583) (lf 118211661586583)) (node (lf 729145) (lf 972858892500008980) (lf 729145) (lf 729145)))) (node (node (node (lf 11208302727) (lf 3522861) (lf 1062977064535949416) (lf 11208302727)) (node (lf 1035927981531652258) (lf 1008906378532118582) (lf 1108015258624950304) (lf 1035927981531652258)) (node (lf 869299194305118384) (lf 7822203200455068467230) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054815) (lf 1008918473160097864) (lf 6376054815) (lf 6376054815))) (node (node (lf 3288604687) (lf 3391829) (lf 9076545758776975998988) (lf 3288604687)) (node (lf 97318524510351) (lf 1008923977362178134) (lf 7305793459875714990136) (lf 97318524510351)) (node (lf 44535388872717) (lf 1008905279020367912) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274567) (lf 747682759824424974) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985488019) (lf 878307490654584856) (lf 7674584203072756809742) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 7822284261949826400280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 918828887218683948) (lf 48933972254741) (lf 48933972254741)) (node (lf 130857723297968) (lf 1107993270875504708) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 8117414155484147122316) (lf 98966985670696) (lf 9076536757075279380502) (lf 8117414155484147122316)) (node (lf 499739) (lf 7527082315773431414812) (lf 499739) (lf 499739)) (node (lf 5973401673) (lf 918833285130944564) (lf 5973401673) (lf 5973401673)) (node (lf 8523620417) (lf 108860778528800) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1006739467) (lf 3424567) (lf 7674485122781442850828) (lf 1006739467)) (node (lf 1400875) (lf 963877535526600768) (lf 7674674287159932289060) (lf 1400875)) (node (lf 46734412128261) (lf 864777994706092062) (lf 46734412128261) (lf 46734412128261)) (node (lf 106389051217826615441096736) (lf 963882478899740748) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 12013707411) (lf 3539291) (lf 7969876222341210996748) (lf 12013707411)) (node (lf 3288719401) (lf 6420178589958019465240) (lf 7969885260326791331908) (lf 3288719401)) (node (lf 130306960629957) (lf 5235081256) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 1044920335768289302) (lf 16577781927) (lf 16577781927))) (node (node (lf 48929945346069) (lf 878296495806578716) (lf 7305739393590442262542) (lf 48929945346069)) (node (lf 105015777091751) (lf 83571340066840) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 7527082325669036064814) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 828739306377379852) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749213) (lf 864785697394393132) (lf 882795691481792544) (lf 35736342749213)) (node (lf 1466539) (lf 7896071240443822080028) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638552) (lf 864791188845625398) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3375377) (lf 1107975677414391844) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597587) (lf 3440925) (lf 1062950676256882744) (lf 1597587)) (node (lf 417827) (lf 918829992434565166) (lf 1044931877552914464) (lf 417827)) (node (lf 1548445) (lf 954848891365916700) (lf 1548445) (lf 1548445)) (node (lf 1728715) (lf 8265096208204882935862) (lf 1728715) (lf 1728715))) (node (node (lf 112710479093893) (lf 3227973) (lf 882782497342226444) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 13087260744) (lf 8560118003799113007142) (lf 90673421238059478307651596)) (node (lf 126457193447558) (lf 1008893184392675358) (lf 126457193447558) (lf 126457193447558)) (node (lf 1990891) (lf 108862054137926) (lf 1990891) (lf 1990891))) (node (node (lf 117108525703317) (lf 3342703) (lf 9076842996352382992396) (lf 117108525703317)) (node (lf 12282388627) (lf 7527046284777389129752) (lf 9076861042636729712710) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 8264925065921484406828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726061) (lf 135248185573408) (lf 15906726061) (lf 15906726061))) (node (node (lf 119307280490633) (lf 1008892084880957468) (lf 9076870019049658892302) (lf 119307280490633)) (node (lf 35737953558553) (lf 774704900767809564) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151126) (lf 95662746697774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974953) (lf 1044913188003184654) (lf 974953) (lf 974953)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 1098987169857306694) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1008913530995081268) (lf 936857579513495584) (lf 1026915284114751620)) (node (lf 12819292319) (lf 7527046288075924013086) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 954868679756595264) (lf 1810645) (lf 1810645))) (node (node (lf 43433863667727) (lf 3391821) (lf 8707601870102859120652) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 10939777102) (lf 8707746005082144538672) (lf 8707709974640019669132)) (node (lf 1663051) (lf 94566456066088) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 828747552983023628) (lf 6778560549) (lf 6778560549))) (node (node (lf 47830836371463) (lf 734172511369134104) (lf 891790796242812942) (lf 47830836371463)) (node (lf 134702591025331) (lf 810731501045317656) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718215763) (lf 7527136367765052981292) (lf 7718215763) (lf 7718215763)) (node (lf 131407344877742) (lf 828759098861748272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 51129505521685) (lf 918823944785068062) (lf 9076861015148939018260) (lf 51129505521685)) (node (lf 101717107974297) (lf 7895981168451274506268) (lf 101717107974297) (lf 101717107974297)) (node (lf 8191327264458147414166) (lf 7084369478396991160372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007731) (lf 82472499150870) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 1071986462813962348) (lf 13355835527)) (node (lf 26940786663461) (lf 107214598553654) (lf 6789149506826970382372) (lf 26940786663461)) (node (lf 106115490054320) (lf 6715425577628246376478) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101321431) (lf 8456355912) (lf 15101321431) (lf 15101321431))) (node (node (lf 5436088333) (lf 3359063) (lf 7674638245168773726220) (lf 5436088333)) (node (lf 131403384938639) (lf 123158389571680) (lf 9076680890955053170744) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 100060793061416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927719) (lf 891797947900542990) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532423) (lf 1008889885857701912) (lf 9002749776382260445198) (lf 118208171532423)) (node (lf 65424767508519) (lf 918817891968155672) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762089264516544363790356) (lf 918828890439909420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 129757943038128) (lf 1044943975603830854) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 86441664234464075638292494) (lf 10939334696) (lf 9076590800270807924758) (lf 86441664234464075638292494)) (node (lf 1007679) (lf 8264952078723155656732) (lf 1007679) (lf 1007679)) (node (lf 53332287332377) (lf 1008905279020531764) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 129751499767840) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 3359035) (lf 8781289767206029213708) (lf 11476787339)) (node (lf 15772000427) (lf 1008913531800387648) (lf 7674728330355460833316) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 7896071241543333707806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 117656200593486) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 9076680866765797359628) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 711652309242986520) (lf 9002947964452679057476) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 8456306728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047028777) (lf 91269867290656) (lf 7047028777) (lf 7047028777))) (node (node (lf 31338296188949) (lf 819744752848519196) (lf 7674728318260832927758) (lf 31338296188949)) (node (lf 135802102669463) (lf 8265105198911463276568) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 810743598894448686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 972854494453497868) (lf 2023543) (lf 2023543))) (node (node (lf 53328528793625) (lf 918828892922937388) (lf 1044925280483049504) (lf 53328528793625)) (node (lf 1548349) (lf 85767142047772) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 7896071254737473241142) (lf 761931) (lf 761931)) (node (lf 3490065) (lf 1044926382142717990) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1204357) (lf 3162391) (lf 891809492369981488) (lf 1204357)) (node (lf 35736342732825) (lf 1008900885470511148) (lf 792724797103849504) (lf 35736342732825)) (node (lf 4094074909) (lf 918820091125661724) (lf 4094074909) (lf 4094074909)) (node (lf 1007711) (lf 963870381587365942) (lf 1007711) (lf 1007711))) (node (node (lf 3020005387) (lf 3522875) (lf 7305577262904345001996) (lf 3020005387)) (node (lf 1417261) (lf 10939383880) (lf 8781587017975575740452) (lf 1417261)) (node (lf 1026937276495052932) (lf 954849988058873886) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876645) (lf 1008923972731666518) (lf 876645) (lf 876645))) (node (node (lf 46732801155093) (lf 3178857) (lf 9002902897670079692812) (lf 46732801155093)) (node (lf 12953460911) (lf 783709901133512728) (lf 9076843027138708570180) (lf 12953460911)) (node (lf 61028331806791) (lf 1008922871206674472) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 107762541953056) (lf 15906726091) (lf 15906726091))) (node (node (lf 84628054252200188107210772) (lf 85766739353628) (lf 7969885230639977381902) (lf 84628054252200188107210772)) (node (lf 9076653869361651925158) (lf 6420178592157042720796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 7896026214343152943150) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805995245751) (lf 1107962483274858508) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 936856483760046148) (lf 4630618117)) (node (lf 1351717) (lf 1008913530592428078) (lf 891813885987192864) (lf 1351717)) (node (lf 8523358271) (lf 819741997224230942) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 918839882200711232) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828891447050372) (lf 3211591) (lf 1062926485121400844) (lf 918828891447050372)) (node (lf 130303739125925) (lf 1008918473160097859) (lf 7231952435987167510576) (lf 130303739125925)) (node (lf 57729259987013) (lf 8265105202209998159902) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 134150821576820) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136348821) (lf 3187075) (lf 6051207674188580175886) (lf 117110136348821)) (node (lf 64324987412517) (lf 6641611576436974796824) (lf 9003056061838852423768) (lf 64324987412517)) (node (lf 53331750412361) (lf 7896017206044386557996) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 936838892849070116) (lf 15906480301) (lf 15906480301))) (node (node (lf 972878684850667668) (lf 89620801191966) (lf 972858889278324756) (lf 972878684850667668)) (node (lf 35737953542185) (lf 85767141785628) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441748119) (lf 7822338317239982850094) (lf 119311441748119) (lf 119311441748119)) (node (lf 958569) (lf 675621317093015572) (lf 958569) (lf 958569)))) (node (node (node (lf 2617368583) (lf 3457321) (lf 1098992667415445584) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 100066497462326) (lf 1044949469739221024) (lf 88859811084653856798556166)) (node (lf 4362543153) (lf 774706005782396958) (lf 4362543153) (lf 4362543153)) (node (lf 1826911) (lf 8265096213702441074752) (lf 1826911) (lf 1826911))) (node (node (lf 95667109314694) (lf 3359055) (lf 6789149493632830849036) (lf 95667109314694)) (node (lf 61026184060943) (lf 1008922875703066708) (lf 9076734929752535203888) (lf 61026184060943)) (node (lf 15772246155) (lf 954858784151683112) (lf 15772246155) (lf 15772246155)) (node (lf 16443613413) (lf 1062926485121359884) (lf 16443613413) (lf 16443613413))) (node (node (lf 87421443301523) (lf 774708756306296856) (lf 1071934784021987342) (lf 87421443301523)) (node (lf 134702591025317) (lf 819738699897421848) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 864785694911365164) (lf 16309215443) (lf 16309215443)) (node (lf 16040927409) (lf 1107982273275625499) (lf 16040927409) (lf 16040927409))) (node (node (lf 85837127663781805736280076) (lf 1008893184392585246) (lf 891795194289324054) (lf 85837127663781805736280076)) (node (lf 864792845495992472) (lf 783712101901647900) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 864790089333997620) (lf 1777753) (lf 1777753)) (node (lf 16376365244) (lf 1062931984559210518) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 83572078723204) (lf 3391797) (lf 639588115048153100) (lf 83572078723204)) (node (lf 57728185999399) (lf 918841539252813888) (lf 7305703376888051138596) (lf 57728185999399)) (node (lf 1614019) (lf 810734802801426462) (lf 1614019) (lf 1614019)) (node (lf 6510338137) (lf 123153758814280) (lf 6510338137) (lf 6510338137))) (node (node (lf 1225023082331226124) (lf 3539287) (lf 7305739392490930634764) (lf 1225023082331226124)) (node (lf 8781505959783715651726) (lf 702645109585575960) (lf 8560226100085774745656) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 918839882200645672) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577798375) (lf 1107970730014720014) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026205551489900690) (lf 734173611149213724) (lf 7969741115451901263886) (lf 7896026205551489900690)) (node (lf 93696104730989123407855654) (lf 918817892102406168) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 954857687458938924) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 1108016360619688046) (lf 16577880275) (lf 16577880275))) (node (node (lf 855771350710796430) (lf 10939777064) (lf 9076770944255903072278) (lf 855771350710796430)) (node (lf 1564861) (lf 7896026204447548293148) (lf 1564861) (lf 1564861)) (node (lf 5973286937) (lf 1008905279020580916) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 792723703497883684) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1062946278210371632) (lf 1204359)) (node (lf 53330676293661) (lf 94566456254508) (lf 1071947978161569824) (lf 53330676293661)) (node (lf 12953559197) (lf 918820094346887196) (lf 12953559197) (lf 12953559197)) (node (lf 1827037) (lf 7896125297933001785398) (lf 1827037) (lf 1827037))) (node (node (lf 3020136461) (lf 3440961) (lf 6493929530858903093260) (lf 3020136461)) (node (lf 26941055082509) (lf 116561319460936) (lf 9076861023945032040484) (lf 26941055082509)) (node (lf 43435608825863) (lf 918821190637289502) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990885) (lf 85222218596374) (lf 1990885) (lf 1990885))) (node (node (lf 83418980840614172431630340) (lf 3195245) (lf 8781587004781436207116) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 83568118530072) (lf 8707800060372300988486) (lf 3691421747)) (node (lf 52232104501263) (lf 123153758814248) (lf 52232104501263) (lf 52232104501263)) (node (lf 1071986469458493610) (lf 114359611818016) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84122774184073) (lf 918841536836894748) (lf 8560226076996030562318) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 711654507863588892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 7527136368864564609070) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928128694) (lf 747675612596191246) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 1071964472581406788) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 864790095440904244) (lf 1062950674377408544) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 963857187447570462) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1008911876090298432) (lf 6241820701) (lf 6241820701))) (node (node (lf 1171471) (lf 3342663) (lf 6125057699778824273932) (lf 1171471)) (node (lf 103915728511117) (lf 112163273293900) (lf 8560118009296671146032) (lf 103915728511117)) (node (lf 48933703852101) (lf 810742494416699432) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 698139315498287116) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7969669057857863204878) (lf 7822230218758660702340)) (node (lf 93089501971846011145191444) (lf 7527055291976643887128) (lf 9076861061328427384936) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 7527091331768779194412) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324303) (lf 882796796832153638) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253979) (lf 810734798842003486) (lf 9002749779680795328532) (lf 253979)) (node (lf 3825639465) (lf 6641602571436743295004) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 1008901980485697582) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852597305) (lf 882786899952435220) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4765048839) (lf 3440941) (lf 1071975467697684568) (lf 4765048839)) (node (lf 127005875364007) (lf 954863187500105782) (lf 1108004263508508704) (lf 127005875364007)) (node (lf 106115691389105) (lf 783713201413275678) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338079) (lf 1008911878103760960) (lf 6510338079) (lf 6510338079))) (node (node (lf 2214715405) (lf 3490127) (lf 7969741114352389636108) (lf 2214715405)) (node (lf 91277957943850287122169870) (lf 116556688949315) (lf 9076770958549554233392) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 819754091852234792) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 78073580224526) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171548823) (lf 819744752580083736) (lf 6789140487533087719438) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 864774696171208728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 963864884029227052) (lf 1744981) (lf 1744981)) (node (lf 15906513073) (lf 936856485035114564) (lf 15906513073) (lf 15906513073))) (node (node (lf 990878240020267148) (lf 107212987940894) (lf 1107967979624333334) (lf 990878240020267148)) (node (lf 516157) (lf 8264925057125391384604) (lf 516157) (lf 516157)) (node (lf 48934106603545) (lf 7896071253637961613364) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457101795695841518534718) (lf 96766150443040) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10201669766) (lf 3522869) (lf 6789041407241773760524) (lf 10201669766)) (node (lf 57728186064937) (lf 954868679756505152) (lf 8781442902787499622436) (lf 57728186064937)) (node (lf 1613893) (lf 7896026205547059920926) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 112158642389068) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1543675923) (lf 3440987) (lf 9076626823570268815372) (lf 1543675923)) (node (lf 26941189365801) (lf 8264843990133075312664) (lf 9076861034940148318264) (lf 26941189365801)) (node (lf 130306155323589) (lf 1008911876090232872) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911047) (lf 891797948437413910) (lf 16040911047) (lf 16040911047))) (node (node (lf 1253401) (lf 85766403588124) (lf 7969786151448175050766) (lf 1253401)) (node (lf 101717107957927) (lf 954846689524039704) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 6715425586424339398702) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 738667313829806092) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140077751713934) (lf 810742501865848876) (lf 747687700647411744) (lf 8191210140077751713934)) (node (lf 1564851) (lf 7527136358968959959068) (lf 1564851) (lf 1564851)) (node (lf 123709622509721) (lf 8265105214304626065460) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 972867688593031204) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 936849886690279480) (lf 1335435)) (node (lf 6510092321) (lf 864786796906020910) (lf 891809487940616224) (lf 6510092321)) (node (lf 1548469) (lf 85770363322396) (lf 1548469) (lf 1548469)) (node (lf 1827027) (lf 963870381587415094) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049483) (lf 3547567) (lf 747674506507845644) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 123158389325896) (lf 8560081975002093977638) (lf 90671650296583557193433100)) (node (lf 127008023044231) (lf 918821193858514974) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 96767426232368) (lf 1990887) (lf 1990887))) (node (node (lf 99516339626131) (lf 3162479) (lf 9002983962463372509196) (lf 99516339626131)) (node (lf 12282405043) (lf 6420241640352802766872) (lf 9076770970644182138950) (lf 12282405043)) (node (lf 100949364581849158054887438) (lf 7527055302971760164908) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1639370194860736556) (lf 130852286480416) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 119307280507017) (lf 963856087936163868) (lf 9076770939857856561166) (lf 119307280507017)) (node (lf 31339772813337) (lf 7895918118056491204636) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 8265006131814288850990) (lf 65426780905495) (lf 65426780905495)) (node (lf 974965) (lf 891790800672309262) (lf 974965) (lf 974965)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 1044943974328762438) (lf 10000375941)) (node (lf 125906229436549) (lf 954862082686738484) (lf 972885277557686304) (lf 125906229436549)) (node (lf 12953575599) (lf 6715389548831227346974) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 7896125303430559924288) (lf 1843421) (lf 1843421))) (node (node (lf 25840603750411) (lf 3490121) (lf 7305649320498383061004) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 123156241842254) (lf 7305793455477668479024) (lf 8707709976289488486564)) (node (lf 12101460473106039095364) (lf 94563234840616) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315693605) (lf 738675560435449868) (lf 7315693605) (lf 7315693605))) (node (node (lf 30238650343447) (lf 3506559) (lf 792711602964267022) (lf 30238650343447)) (node (lf 93091568025196665124454420) (lf 6715425574329711493144) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15034097868) (lf 8264961094718503436332) (lf 15034097868) (lf 15034097868)) (node (lf 13503516619794991923246) (lf 1044926383417786406) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 864777994370547742) (lf 8560172037099036901396) (lf 1269899)) (node (lf 4362543129) (lf 7527046286976412385308) (lf 4362543129) (lf 4362543129)) (node (lf 135804653068487) (lf 8265105211006091182126) (lf 135804653068487) (lf 135804653068487)) (node (lf 7047159865) (lf 1044916486538067988) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 1071984263790706792) (lf 13355786375)) (node (lf 1035923583015338118) (lf 1008913531129298998) (lf 1108016358136594464) (lf 1035923583015338118)) (node (lf 106115624304824) (lf 7895990176750040891422) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523604047) (lf 112158642372680) (lf 8523604047) (lf 8523604047))) (node (node (lf 5436088335) (lf 3424597) (lf 6789194529629104635916) (lf 5436088335)) (node (lf 105015240155303) (lf 117656200593475) (lf 7674728341350577111096) (lf 105015240155303)) (node (lf 59928551661581) (lf 864791188308672552) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 792718756098211854) (lf 7047274535) (lf 7047274535))) (node (node (lf 118208171532435) (lf 83567716098072) (lf 7969732108252646506510) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 7896071238244798824472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995510293) (lf 7822338316140471222316) (lf 51132995510293) (lf 51132995510293)) (node (lf 1071986469257216176) (lf 936857579513495579) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1302559) (lf 100066497314856) (lf 6494001593950499291158) (lf 1302559)) (node (lf 1007677) (lf 810733700068573212) (lf 1007677) (lf 1007677)) (node (lf 48934106505241) (lf 98961281581108) (lf 48934106505241) (lf 48934106505241)) (node (lf 794689) (lf 114358336749600) (lf 794689) (lf 794689)))) (node (node (node (lf 9597722763) (lf 3473719) (lf 7969633027961332547596) (lf 9597722763)) (node (lf 3154485291) (lf 1008911876090232867) (lf 8560118002699601379364) (lf 3154485291)) (node (lf 97926090784102505085681668) (lf 7527136360068471586846) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179345) (lf 1008918475173527628) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14161191059) (lf 3318163) (lf 8560172032700990390284) (lf 14161191059)) (node (lf 4362477615) (lf 7084261376612771282968) (lf 9002902928456405270596) (lf 4362477615)) (node (lf 121509793800333) (lf 116553870278696) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 1071941933532561430) (lf 15503777959) (lf 15503777959))) (node (node (lf 31338296188951) (lf 783715955829489692) (lf 7969822180245194080270) (lf 31338296188951)) (node (lf 135802505339063) (lf 7896161310237346398232) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 810743595673223214) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 882782501905924108) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793629) (lf 864785690951942188) (lf 891802890870751264) (lf 53328528793629)) (node (lf 1466523) (lf 8265006121918684200988) (lf 1466523) (lf 1466523)) (node (lf 119311374647448) (lf 7527136373262611120182) (lf 119311374647448) (lf 119311374647448)) (node (lf 3408145) (lf 828753600028540966) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 1071957875511640120) (lf 7158066364012550996100)) (node (lf 1351843) (lf 918829986596020270) (lf 1062946276330831904) (lf 1351843)) (node (lf 1564735) (lf 963856090620674076) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 954863185017077814) (lf 1728667) (lf 1728667))) (node (node (lf 112711552835717) (lf 3260741) (lf 891789696731185164) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 112155421147203) (lf 7969930279830390702118) (lf 90673421238059478307602444)) (node (lf 1035945575395639430) (lf 86869874950174) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 114359612276816) (lf 1925315) (lf 1925315))) (node (node (lf 99516071190661) (lf 3482023) (lf 9003074034455920082956) (lf 99516071190661)) (node (lf 16308953267) (lf 774702704026288152) (lf 8707908152260916215888) (lf 16308953267)) (node (lf 1712209) (lf 783720901618548780) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 747687708499165220) (lf 1941733) (lf 1941733))) (node (node (lf 119309428007061) (lf 1008913529384468508) (lf 738671705165398036) (lf 119309428007061)) (node (lf 4362543159) (lf 783712100156768284) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215052822) (lf 963865983540854830) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974937) (lf 1062927586512699406) (lf 974937) (lf 974937)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 1107994369112064070) (lf 13221666949)) (node (lf 1026919682161262724) (lf 98966986276916) (lf 972886377069330464) (lf 1026919682161262724)) (node (lf 12819226783) (lf 774706002561171486) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 963875879145553984) (lf 14832803997) (lf 14832803997))) (node (node (lf 96217938911371) (lf 3440973) (lf 8781388846397831544844) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 8456355907) (lf 7969885249331675054128) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 864786790262095912) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 882790748511567884) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832447049751) (lf 702645109250031640) (lf 936826793187606542) (lf 47832447049751)) (node (lf 134702322573477) (lf 7896017195049270280216) (lf 134702322573477) (lf 134702322573477)) (node (lf 5704933395) (lf 864785691690139692) (lf 5704933395) (lf 5704933395)) (node (lf 16040960233) (lf 891809493645049904) (lf 16040960233) (lf 16040960233))) (node (node (lf 51129505521677) (lf 918821190502998046) (lf 738672804677025814) (lf 51129505521677)) (node (lf 106115288719513) (lf 8264916049926136627228) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061571222) (lf 819754093060210740) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007723) (lf 792716006916489238) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208417415) (lf 3522863) (lf 1099008060578234476) (lf 11208417415)) (node (lf 31338833174565) (lf 105557948653632) (lf 7674593222366639472676) (lf 31338833174565)) (node (lf 565315) (lf 7084360459103108497438) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 1008922871206674504) (lf 15101321375) (lf 15101321375))) (node (node (lf 5436219405) (lf 3408215) (lf 7969786150348663422988) (lf 5436219405)) (node (lf 131404458745999) (lf 5829873772398985314328) (lf 7674737348549831868472) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 963870381587218472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798663) (lf 936833944174329870) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782210711) (lf 1008913529116033048) (lf 9076536752677232869390) (lf 118209782210711)) (node (lf 65424767508503) (lf 83568118792216) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632852) (lf 963864884029276204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 1071965573368102982) (lf 1990771) (lf 1990771))) (node (node (lf 86441664369572614550798358) (lf 13086818344) (lf 7969876227838769135638) (lf 86441664369572614550798358)) (node (lf 417835) (lf 810733703289798684) (lf 417835) (lf 417835)) (node (lf 5973385289) (lf 98964502806580) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 130851011412000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624270987) (lf 3391803) (lf 9002650696090946486284) (lf 13624270987)) (node (lf 11745452171) (lf 105561572532288) (lf 7674737337554715590692) (lf 11745452171)) (node (lf 125908377247941) (lf 8265006123018195828766) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958095064) (lf 123153758814286) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1220629) (lf 3473761) (lf 7969885229540465754124) (lf 1220629)) (node (lf 4362477609) (lf 7895918115857467949080) (lf 9076734940747651481668) (lf 4362477609)) (node (lf 8707800064226900869260) (lf 1008918473160097832) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282128667113555558440) (lf 96767425511456) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48930482233365) (lf 819740898585133084) (lf 7969876223440722624526) (lf 48930482233365)) (node (lf 135801968418983) (lf 963853891597418520) (lf 135801968418983) (lf 135801968418983)) (node (lf 8117540287063797563540) (lf 819750794525327406) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800663) (lf 1044912088491556876) (lf 8523800663) (lf 8523800663))) (node (node (lf 4362346527) (lf 918841537910636588) (lf 1062939679260966944) (lf 4362346527)) (node (lf 4362575925) (lf 954848888547246108) (lf 4362575925) (lf 4362575925)) (node (lf 1007709) (lf 8265006136212335362102) (lf 1007709) (lf 1007709)) (node (lf 3178773) (lf 1062940780652232742) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p36242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17062e086170b85524603193baa91f17b4a46c5410b7d522e22f804d094e165ca0ac6df282a0512a44c6cd0ae2507a9acc46726b152061b19480a90f1edc3d6927506924a220a1c4610926050ca0ad47711551b7e36f85970925127e0cb9414871b1bcc02b849e87170e2c1f7838ca90b00bc3c954838d821c02a40c21b28f551fe003800302c551f60018164a8f71b5c0258248893311a424c5479908251de48d880a86af017424e435386ae0fa41a954758c6651ce32e867ca74b018c9d25471829e19842df546f823a18fc2c0546d8b5a1262a35c02f02d7019c00680a682cf05ac0078166a8d33f6c7e8826d1f95519e10f8039047151961dc83b51671518e0798128a8c3005404c935e90a3247c4284855912e2152a2fc277059d517636882408adb15b4311545b80ee028a0f6c3ed07ce197c0f6545986ee0dcc1fd510d8126443212dc43d087e096aa2bc43b070951560798164a2f345dc3d89178a8a71ecc8c954518872115aa20c093181908b610c8025052a08b2a1cc0f3025d45b6a1c944120ea036c8b6544b80ee031a9fec07701851e4e03b80a68f1f1e3c34b8792a6e710e422c493983664dcc31144e3886e138a342d3fd28951a0e342860f0d05221e49c83e5112e221aa27c93310eb249443a544d88ce1b34244863f0af64cd2a25d44b15de07cc580544b83f208145cc5449a88e512410b820115ed5126a238b0103fe2d62a23c1f90426084463f5445856e0afc13d80a483a706c40e953fba7f6085c109820d15c9510ea21821103fe082c56f5443a8862b940f98af6a88707e41028b8ca883035406790dca87f01dc052543d836e06c4052543b80ee0312a1cc0d701ba03848365437844609ec00f543580221a9aa19c6e328631184248542f88c2013c249542d862e0feaa15c19727ed50a607d85a70a99509e1f68622a81f0144a0754258dfe091ca11c903120d21864938860a00309948005421801e005406248d7924a235aa0fc467006a121aa0ec45f08f1506e49388a4a8335064a0d920d04ba47f2a0dc26b04ca47baa0cd1f1243a09849035417843208b2a0ac05300d1504e74781711d193c4678d8f110f463c52a08c7630c45503e13c807d01855036a0680df01a244faa06d06701b24282a05c7790f8d5026079812a815b12fc31484da815302a400280aca80f14c410080e8a6b710f49ad5405835e10ac09b81dea80706bc21780bd03c117f63ba87710d4d07ae0d981ea89c709e418182e689bb13742fe84e2a80316749ffc7eb10514ff6109820d04022b7a9fdd3fb15de082c5ac53fb840a08445fb53f98c821f22099c7c70f921d8436386a6825b04b4003813288bb087c01986cf068e08fa22dc45d07ce116a038c071000601ba9fbc05300dd4fd601f84828fc300043f087dea7e71c2c26453f180f6139c05344a180c212829c2c3032709204e4928812894311a42dc86f309414fbe3618480a7db1ac411653eb84424faa9e5c46927954fae1bc8258900b15d42fa47e59072042c2bbc7e5100915ae2b585770c454fa611086eb04ad4f9e03e82db01854f96379876106fa1e429f1c31f07f54f8623486e9093d4f7e18b8386a7bb06c431153db81e605a29ecc46909354f5e233821f0082007a9eac5410c45245e49389169dcb3b9431153d38da2010424253d191ee2282419c92910654f3e3b08790893716bc24d53cd8dd24f0a9e5c5af093d4f2607a83fa907700f41a5812e8fd31fa441d4083836e020a16bc2d705a60fea9e3c07f01894f16234849aa78711a424e53c18dde4efe37b82e2a77711a49dd53b587d60b9a412d3b510494ef628a93578fda20aa466d35711994eee37b849ca773088412d53b781e6058a99ec63926794ed649788f883a318fc0e853b388d212829d8c469275f1bdc25053a183624e829d6c41108b14e7e0d8939e918f24bc4634911913e200e48d880290df248448847f18fe221ba9d5c6372753105c3e453a79252226a9d2c6f704b1237649788dca7471ff447d47ed8fda2332426c92b10991fae3f588e091cb23944808878a72706c49c953a18c864e7e20781d2a73b228447b8838a73710349bf533f8c864cfa9ccc869124a20729cbc14f03514e4e3229392a72b06cc0db80c4a72710740e9539184f20b8a9c7c68b0f194e3611491f2a7171bb43c6538983e632129c3c1f319194e162068452a7070e3c1fa82eaa703088c11283faa6ff09e415d537d88361cac3e5537b80a201ac00280c4a6f3016406253778fda1fec074481b911a1ff6495881a8fdf1fbc3fe5375878e484a9b9c0fb03d54dc6199888d10cf24ac433536f88d611b4311536d861e0cca9b5c5cd0a76157a9b4c31726cf09e420983faa6cb2e3c57c8c6126c7105408d93348fe71fcc46e859ca6c308441058ae6a6bf074c0e78415025d4d761878368a6b706cc0a681eaa6b31b342434903924e20f2065c0b1226d0326064800d019522563f8889490bf1fc442f47dd8fba240c3445357923e24d29aac2cf26a724d442dc91f10b5215e4978856a6a303cc00f534f836607b29a6c5410b014d2e02880c4a693222c9a3c92f10494d1649b882d920220b2496c92f12594d0e2058452a683104c15b533f8362028499ec41903a520863f78820a67706b404781c7267303a499bc81b12561fda0e8c1b1023a074299ac1b103a1) (ReplayFast.packedGroup 6 0x47e4a5688a0816f3fb4a44927d005603bc0d0806f0daa22b494580b729ff47e44508359295902de7f6806f291249f435786d5016e1bfa485c06f0daa242c37f4b4b84362d2aa49d281284b01bca498fed034201bca7f9424a9270df4a4e54259fda508e029951496970b14a1248a5a8461bfa41ed493092502de10d806f0daa11847f68909120e24a449387df100e20f445280010282092c24880b7058252d419ac05122a90966a7b806f1fda0154a62928b2a0e3fb4a7b805524fe01bc0d08259094e01b401a927c84b33fb4a7b81a100aa53149458221235a01bc93f86d51e4e1e64944948924fa09648e980ef0b2e050ca45835904a60f241e5840b067a10dc1fd91f905b60cd212cc06f1fda0154a62928b0f324a240d0822124fe3c9c1bc825304b20f241e586f108160cf421b928707f60b6c8aa851116ea1e045a5551582d2001c033551380fe031aa88c7b72501543e033950d800a031aa85c2a328d5524ea4986feaa1308841bd86f504a9541e3d19280aa0b088412c825706de0b5aa30c64328c1531611094c4a8db1bcca36550391f6235649588d4aa03206c2264579a9c64a0207dd4110c4603ec2a6456d8af215b223dc45f08f54ebe2348063275d092610d8248a9d3086c36b94e8a9ff16c4a4e42a58e120a92a7ec41707f553ee1be878ea9ef01bc3d99274a9c71ec403745c38436170aa70c59911c31834470892511dd535603d8622a9a31abc36986fea993102c22c54c58dea53123d2c7a52515531e3d9806ea97f1e7403754bd8f022d92a4dc0ef02ea05122dbc19b0b050b562db82d4a74b0184a7045698ad2188a941c63b0b012476374849d88d21272037c06f25061ba42348fed093b015c24e406fa74a011493f846125063fb4029805500a2474c92f915504361b8c03786e50dce4a1c94582c90a22165c1b194bc80df01bc9418fed123a49fca64927d094a52c4940491da74a3fb402991d300aa497c93a835b123a526c934491da4fe4e947f6805524be1b8c10d805122aa011494187470e9a4a1c94282c90e06092c48e8736a9374e947f680512935243e494890ea97b092c4218494a74b49fc03793a529724a042528fed24fa248601a806a9233248448c54b9a9623fb2a54c293293f1ad426b94e2a82b005406653a5a4ea4a0c9d286e7282924764228889123921f6361887ca937455406a91f8a82b520ca5c53a5a9a24a2a43ec57329791c56497887d07c901be037871500ae3fb238ac06f008a4a0c93f87151fda014c02a805123a6497c8aa86e3293d23a6a6a941f24f9228623084931156246c40588a7125220040778143028a07cc1ac810b06460f22406c7610f151e6e20e93348e2b49fc7f6807100aa014c0289155008a49d4a5f816f24be49d48e9835b033a47e4a7b91ad03b21d1c0778141250e2034a5486df8db61444a1840f186b652ea037d283279a01ba043c19d0b0501be7f6806f1fda01ac7f69283010e06540d0816f006a03c493e408780de49fc04391d3032e531a043c06b006246b4077802f217200d493e8021009a11848fc80db019e49a48aa874d0e8e537c942928724be135c35a8703043611e4450889911ee249c48987db0e2a021c00045e984424e922c3c18f00d9160e018806688ef160c3088586866b07648aa42718cbe1a02086d1ad02e247e2078d2811fda49fc23091d3009a1634078821b0dc6124c453892911361f7c400827100ce0084018802f235a42e4077855500020434045847684e31634230804d0926229449388e9114e24a4400819b293646b48fc80ef0056155408681f70bd103c693f928123a6163402692831fda118492f80f104421bac12c819b06b20dec8d6928b01de5052013c02701de15540dd810c81e349fc94091d30b1a0134941839108c2497c11086eb04b20d641bd928b0b821b7c58888ab04e21e6c48d88472512202c48f814510d603c40778335235a0d2459f448788ce121aa7cc63f039d53de8fc925f24ea49a4131844519b253bc67254f587ea0b82a79c02f00d52186430883ca9e30fac17054ef886a0e141f48452a9db1baca6454eb924e201aa74c35b0491535e233803b29ad1cde2888736a9ab15cc2ba94d524f9539e1a485750ef553963738700a9c71c0c38a54e18dd24f2aa6fc2d927d1537634c869b003d536e1b883faa9b30b0406348ad88c20d8c36f94bb1087210c45654d789f2121227bc4f709d6188a16ac5b30c450a9616a82a500fa0a12a6ac6b92511534e3b283fa86ff0dfc1c083faa9a31e8493a54cf8c321a02a66c22104b11cd63e68734a9971ba4a64c6c30e01531ea5f9274a98b0dec12c53db83224f6aa5ec467297952de3b094b6a9871ff441354c185020feaa5fc7b525011b8610d86e106c60922a5ec03f090d52de3bd854f0ae252daa5dc21b0dc609229f5c6eb27d552e63d59288a96f11ec93e54b5828200040eb8073017203348aa54b3a9124a243d792752963068403854af920e1bfaa56c5890f1d0abe00180130d9a15c424342a3855e0a8c1fd54aba74e229aa54c889115d529e0cd8070a94b1e9c94454a38006003ca50c575069204baa4fd1f903b2526c038549d8f3a4a2a421c8f71085526e0b781a103364a048d6858d01de050aa4cc61909f5525e3768795292b1a7439e45ab8b56169c3115493a836241a2e1c2c5048d)) (q (ReplayFast.packedGroup 6 0x6740d094892246453c8ae835306564a1c49593eea50f44cc3a38900a4ff015c9f09286a4fb36b409f8d82a4ef015403552038dce20328cfd3d3233e067493b519fa7a64e14017806f24fa0684a44835324fe1b0c24385f101ae47dc8cf91f32406142419593ef8a66379a8dfc0d7237d49fe03793d324fe035c03753ed863a03f293ed3d324ef01bc06b927c923f247c93b925d04ca498a9f5c5090b1a39629f3c65f03d14f96077802300ea1f829ecc57b26b14f4e02b93c4a797015c9f05287a2b24a1c0d09489229e1ebc8ae538388764e0a62ec3a3075e31729c2c92f00dd4df68a984a322a14da60379261005e24be497913301a642529afd28b0d5e00ac48493a708f54cf636a9430a677011c16186d7048d4a2e35786fea51345642559152a50f455c25a9158a50b3fb4421c843235924964928feca5031b24242527fa3fa12ac8fb527da3f612a48fb526180a601aa8add2750dc60b0c492514d8cbe4d3a49dc639039d24be06b80dd20d124ae284850722b5249e31a8680924b22bc23c8246923f247c936826324c1247e133826f24b5246e3788256920b07cc601490181ae03848a640fba6de03ea0a1c04d028523de0d8935e91eb102499d438d8dae0e3239bc6db0e6d009e0bf802686ef119c1bb48f3805e019a478c05100cd233e0cf94a0915b013c45640f1809e03c244bc21927d902b629180ac838b06b40e241db835e076a0f0c1af03c108ae10c822a84630864118422f843208ba0e3c1ad038d07260d681c8838306b40e041c3835a070a23ec45f08f9078e0d781e283bf06bc0ef41dd835e0772125c21b0495124e2308492848f086c12347cf8f761f3a24ac461092921ee44b887a905f225c4174823912e208a40bc897102d220e48088829187240446748b79202230a444c901116d1f9e44487e68fc723dc3f148c1923e230245ac91f1169211e48f88468ff7247c3fd4869924a21a2440c92b11011f6e49587da917b24ac45e4885925e2212438c92f10e123be48d893a862b249c18a4001924e0002344c9050d11183647a860c91db23bc30648eb91e21832442c8eb0c19220e479860c910323b430643e5910a0f9243fc88107c9218e44183e48fb721fc1f2431590c60c52000c7db00011f8e3f180008fcf1f9c00052758dc6013c2849430a4d306c4a7c525f8dde126236fc0490dbd47e60cf94a2a3a717aca3a51ad809e52ea1abc46906ad096e110825aa2ab087ca2e422d8d6e08b285cc46d28513fb602794329e4f11ac9f94b4b8cb2500a494c46727e9242e21b938491d301849ec48a188ce4fba44dc0612795211602d93e6908306c499e40fd836a03f2142c2230509095e110825684ab088412a44c988d613220e6c1b10399073e0d881ce83ab06c40ea4241843e090211fc21f047d08ee10f823a847b087c11e42538442094a241c46709051226233848886430894190454d88da153211cc21f047107a60d981e883df06cc0f741e78366079a242c467090912062338480907b017c9f542a584460a92400c05b29bd1ede23393d2870f19049be437789e21212045c3f507e20e1a037c06f24fe022c027837724bd16e600f869904ad126e2a085ba8923051c00f406f9fda1244029846900de126c9404579832a4fda037c49100de1edc3d187ad24ea4a2c94485b927c90afe02a822105b2095a15cc2b907d60afa248c5791fda124402a91d3009a4eec93f45799fda124402a93bb0115124624894b90af11e9630683e5100223ca356c04b0436526ca3c947a8d531bcc9e1449180de49d4a8891d324be49d4037804b01163fb405b87a4871b09945a5410d80ae02e637793c2816f11a42d6838c811701bc24894c724ea509404591d3021a538c94080b724d2022c0b794c724ea52fc945806f0f4e02e42ba9288817301bc3d392890ec20d24a7383cd025a1b1c22886450f9102de7f6927f00de02e425684a7016e4a0205cd1d324fe01bc1bb925f04ca22b4945883d0d521ab435780b9251249f4940857b0ec2521c3bd483da4fe01bc132808b0daa11844858889108a52ec09d883c86ef3fb403794c724ea0ddca4e480b8d92535a403c43b26d1200648088848fbf0c8c09744c591f619d2045c06f011612463d8928086ef0154a62408b811601bca639275297e4a2c1bb94a488f3222442243779fda0674018857506921d84a50812d29ce007400d841d0c8a1a2c346813286e7099ca7443358c2216ea12cc4c50a01042e1b783fa81733fb403786a90d5e23a2045c06f0f6249fc7f6806f2502022c25380b7a96649f2045d4f72502096492f91ad00de49fca4991d3294a3fb40d0806f0daa522493e802b016e0994934808b06c653fc945408b9fda522493e802b01de068410d806f0daa1184a45928b11420dcc1bb808b049620fc42288411252222448d87df115e202c0008491028201cc0eb80b926964552045cfed0342086c160808b250e0b248aa80bb80a2543a045c06f1fda522493e80ef29164a2c01586af03421b54230808b017650c44538929113611e4a5b91f90d8e4a12045c06f01de00ac35786d508c23fb47938323017650c4453892911361f7c40084790002042c265808b217102ee160806f0d5e3fb43a1928523f211e444c89270fb6201c00094b501760cd28fccfed1e4e132c26b90b9aa1642e2450c06f0daa) (q (ReplayFast.packedGroup 6 0x1b3c11d55178992188aa8ac7fd102154462c0857d007e4a02a85d237037646d29a1c43507764d0aa83c03d047153fe3f68514a9fb1b1411d54f98c724e7aa7bc63903a553ae03093c4a9d310d41df8456a80f024c05882f303c2501ca71c7fb1055537e21d810b05d54cce35e9332a7d71b149f554d984d24cca9a8c05926a1535e3718246a98f1dec18b94fc9237016c48d541580b250540b654bf806e029aa5dc05d01711ae62ac86b88adf016c2b754b98e2a212c14e54b7807208f2a55d4ab1fd9526e368949aa8bb00f4a2e47df8d7a1f7aa5ac661269d52ce001823e8ecb0fec190c765064152b612b88072999529646f8598a94700ec24154a18d624ccaa4ec69d0d1a1deaa4dc041090d524e2d485a30c45043e087822ea91715cc49454878d7a5074a0b84cb050e1e4aa3dc6c306ed4f6601f93d886ef00ec1bb54798c5a14eca3bc4df28eb230447545c38dba170aa2ec6c5068a08faa19c061279950c635e941ca8531ba41ab4111862e0e22087c111021d500e1c5835b19b14fde31b87c8a7eb1ba438046f78dee095a830c2a107f5009e0139060a7d700cc11e53e180a201dc9425333804a0a3ca0b532f80560ca4117532b8066127a93ad27510614c96025835b04914c762d793d2a613235c47652ef8d9e08fa968c60f0b7d4a9634593c2a51f104c9bf5255829250da8dec03300aa24428cdc6c50479228e41989090dfd1fa601686bd22420ca445187e9045d44862aa847a804f009c8de919a804f009c9b49120a3d716342548492804f009c96880db24a946f601392d101aa4952488c6eb0d8a1f96a668257047e201c11e47e18da208fa046c3f10575009e0469121004e4fac8cd408d811a4a94282c05529e50506368823c811b023402980272806466a046c7e1265e47ac3f2808d237a1414995817501de0504013919b0dc616340a181d924a92026029819500cd1f8628293f68aef00cc11c45058282090c013919b29624bbc038819724aa47ac1c581d906b631ac0f3843f1c0a02d46bf414180e215dc947850526121af448894b125de097c04691bd00560ca4117883129d6009c8cd8047032e49548f581d906b605022bbc08d237a1414984802b08be2444a5892ef004e466c023821b006601ac24f805723d6495498e80ef06b607642538141265e202436287e1047a01d415591208a0b14149928027233615dc94787b709e24fd22bbc08d237a1414992891129624bbca449333006a00a435d825f27c24cbc361857706ee4482488d32b12224cbc25684b3263a4c24a12c0571241500e035802f27eb44849f5c0cf24a92446282875126491f9e3f388af09291416013850523350236046932b113f0674038480380aa019a046d255011a4c943d88751265d1ffe02b806a8fcb247498e408d804e035c8cd402780a21f94046805100e201ac0108033006200bc94791bd22421af43ff802725de09b412f932f10024a92013c1a10af24cac8f592550aaa009c488847a8fff0144046806b00664a3c03887ff265e2004952825f25de068499584a5279a4c723ffc26d09664bbc0d0932a811b014404687e592424c22046c08d270a00840198031005e4a3c8de91210d7a15de03894b102de065c977925523d60ca40dd80ef0fca08ba088c803106d0236028932b27ea46f49fb932f10024a944909309005615549c28033005e4a3c89086bd00e205bc04692ef065208bc41b880327d60442046c6bd0aaa00ac22f821b0af247ac92a80ef0096009c3ff85771006000441c889f282e023423e53f78f624caa9fac05127e700c403553ef87220e2c1ad8cdea7d706ec92a53e1a9121ebc999538580a201aa9bec11b082a190c99a536980a253ca9afc02d0d621bfc48493a710665074a0b84cb050e5212945c831045d1f7e016847b045e153c3ef450581ae495227fc4ff0c261412492c6e3009e0b142838924a50b1b8c02792759206536412347578e4e1d5a48dc2dd0de24ee22b7c2dd1235152e2a5876901f915a62b78568828303bc0b98140a4030efc229470987f60aa61548709050947ee37a8256a37f0a04353519f83b2165c64d515da9561b7a8adc57b09110a1603c8284a2b31e3c8615157900e0f2a8a9c6370f8545461b8816886e7012c1b9514b886e115a893c6330afd448e023915a8d731ae423d4dd7a4d6163c939492b8586091a480c3e7071d05160a28070915700d4337c6c309090cae21f81e6828b19bc8ab93d326d2467c9c2802f24ee44cc893806f22962404037816f22a606740d0914f22a245640a28747125505168a7835b224603bc8a9804d1fda22aca3b81450b2e457c373948306a645741958dd6a2a31b8c026826706e61ebc481915d120e52249459150a2af19bc9e9919f270a00bc9b491fb034201bc93b91570a1201248df80d723e647bc1ad92750dc64a24457826308f247c412582c90e8e48028fdc02f24ee01bc0d0915700de14248df80d723e647f48f7835b04ce4a128dfd1bf00dd47de2079334a2af035c8fb4e638872079a337d3d323f6454c9b4912722ae16348cf806f226619bc3418e62a3f74f4c8cf936900de46fc06b91fb27d647da944c35b25094a1e03d80a4a4ff35fc09f8d9ea3eb15549af519f80de467c9e9937d01ae47d425191f6a33f4e14017806f233e49fc94491530d8612a424391570be2) (ReplayFast.packedGroup 6 0x558c202830f0f7609dc3c0887f10ea1f44ab38366ab93116c1e0841110d648043229393266a56fc04280ff0e2257243e88da31bbe382cae38cfcab9337746d08e0919f6571e177956aab8b08046a853a1810a024c9d08e54ab871044a7455c1881e53a29c4d38917f956fe20887c8ab7b197432d8433059e217442d882d126a078c3e781350efa19fc30885beab77102c1e08456ab73016c1294cf79746074467b55b797a607dc6ee55b5880a08a41d78338ab6736840fb8bc6ab53046c0e655958d9608f29a2cc0503ee399a6b9c2cf10be14623b3c7670a992d7e2058456965b0b345968d72968f1f3c9a281e2965b21dc16695a9081e18e499a95b3163621ac5af8b65165a196405e84330e6609dc5a3893510b60bcc1674b4796be21ac59687330f9e1e045a387c70f9210d4aca874f08b156ce0fc82ccab5f02f4abe55a9840207e45b15599ab320b3aacec05f04a555ae202830f072a08a419795a5053d367e365823a9ae707e40f98ae690c7091421581af10fe218c43a885b2ad534566b98d531a2a353c122878523b135ceace8245178e368c6b98d9f29f208a43c2946723a956768ec91d705de368c3c28d9eab3320b442e5597881653a2a8fc6332a3d56461ef8330aa93103c22b536590a620840e442cd90ee30ec1668409171e101463086452b5e31d4208933502364d94615886b0f921f1c627834908b60ee43a18071191a566480f55278476322636786cb0f950b3616695af18ea31ae20889318e464fe2166d5af10ee30ec641952712622164acb8c8b18ea104431b87c70eda1f2464195a9191a56dc1668c872a3e3224329877f10d6313caa495990f9d21ae21b830708b10b36ace8c6b085a1e041668459086e313cacc95910f9d0b36ace8c6b085a0bb44358457086e313c13b9599059a091461555998e663212435c2ed2b320f04ada8c2b18c221ac1148851053d56662a7874f2b31567621a94e908b2115c57c82ed07220eec6158c61020e08a414f95a50671565e3e88c8cab1f176c2af5527ab5e31d420895270e221f2431b86452b1e322aa93c84d0ffa21dc61d95b72b5e31d4208959d2b2e1f1c31b86450c7a322c5c78c870412549c57c83c118c1565e43b8c3b2b5e31d4208884d2b6e5674433876d2b6a2be4acb86370c8a322c1048b8eab2f21dc61d95b72b5e31d420895b32b2e322aadbc085012a4e4c5c755978eda219c42695af18ea21dc61d959d072256d457c8209171e4cd407f83492b2e3182ad9c76d10ce21343fe84112b5256cc5c780950c620724ace95b515f2040c0828c612816321aadac39129d20f046358c6118560c3c1148330ab3b116c22b82ed086e567414e55b3882256a43b688d5117a4e4c99a808501fe56cc643862d2b6a157c2e385cd0cfe197464455b58c5a182429d84df1912147cacd55b3a66a03fc433811d2a7a2be463083b12b2f565c19982ed061e116421a8c6aab6310743e455af8fa63232ad6c71f27e25052ad5c41d03a156a638887c8ab4f0a7419995a590d2213aacbc84d10ce565aad1c3d90665568607f855cab3f12fc26f559d84ee313aacdc65d0d01566634086830cba17daacbc29d07be0ccaacac6810d061974ac9c5750bed557e1269456aaab1f8c3444877aabe21dc20d9555042e322a38ec7210e3a1a9aac8c6571909557e43b8c8d2abe1f446455201886a4802aafc8772abe31d2ac7c20d171d562e1e0845aaaeb0c2422d487790ee07fcac0958b2ae9563629d86551c4e18b40d786830a3e38a471880b3097e10cc442860d11d6234c41787ed0abe078c2c68514ab171064aaa558988365552ac3c6190a015616364848691b71fc446d5583897e1362ac0c2011c5d55fe1218366aafb10ac32a813f0f06078c1b4957b90ea20a2abcc6cd090955de3788254aaeb07cc5f655738c724cd2ab8c05b05cd55be32e867eaadb208c46d556b86ca076416555698d9608fa43bc877081a55541008e66920b080448254bda7261914a5e5537881a0c0ca9b4b5d8a8216f243bd55f10ee2d72ab3c24519f5559625f8592aac738240fb8be2aac309141b34877881a07cc1008c030612074472f843329d2116422d8e09086e0e441e08da11bba33ec05882f5061e1dbc3c0824506ce21cc43b886710b60b2c1e983330c8a03fc99a555f881a5552aaec7811c0d556e32e85ef0cfd55660908350aaaf1034aa954bd85621f225aec40d03f20c245b284330cb607cc573933f16ba11645af8437086a02cc25f8525165a2d1c39985190fda24d4a5e87ceaaab18dcaa9c7250f9155463c08368a6af4d5c28c554f886a1162aa6c65f26b5552e187824510c6216c16648878f761e141878886aa9310c42198c4eaa8f1bb43c548d18de612622c9c0bd0cb21eec3998519119223443f68881105e24d40f185930f9d551638884dea82b50443bd51ed8cb204fc24693bd03c523364668512a33b1ccc05e91ed282a4672aa1c103038955061fa82b6aa7f0fc415b48cd919a1f3aa9ec127266954ee45b8936aa73220c49b4887910e1f3aa9bc43708b154d62ea9316aa6710dc17355318c7247daa97c57f2a5b185c33f552b861e1c52a8fc65d2a3d51d6a3a84d8aa53547426d5527880a18b404a952582120722a91c6330cfd5486a8e81c8aa3f17ac33f485f90be2342a8ec8c1103d546e379849caa33)))) (q (q (ReplayFast.packedGroup 6 0x15c03881a11d7d57c677184ab1db91bde03186f6abdb223422655e99d163a240698e9eabcf3bfc78a82651df94cce2888dac9d574ccc7578eab1d76033c74b80511dad3aae06d80d51d12014475553339d5e3bfc75980d11d9a01447484eafabc657a4b038eb71d5d3d4601686bd2c324cca7a6d3951d993b060d881b328853afe7608ebf094e12cc7ad4ec19e9a3d4c2568f509d7f587c7ae4eb78d9200d4af84eafabd257b4b1180332bce3abc06d8eb69d5f57a4b1183ed07f200cc15a96252bce587401895ed1d7e0a3c7574ebfabce58941f683f92bd2588c01982b52c4257b40d881b32c123afc16684a71d8202e49df80d51d5558760d881b3184607cc5ce5609851e5822af3d62507da0fe4af4962300660ad4b0e95ed2c4e3acc783828f1966579c05c93bf01a23b32b13c0331df55896af4962300665884af6826b1d6e3bec06d95ecac4701acaf45621ac3a3b14af6939501a23b8ab0fc4a51ec95876b03961b8e96578ab0cd39d2839585ea5086b11145585625584b11e99584e0488cb4abc300ccaf056119df609a4780560b836a06dc2338035003d581eb0595ed272a581c06c8eaaac0f581cb05560f89463d4ab06c21f0066007ab05cec32bda036c787560983762e72b03c0df2bd95816a7285be869700f41a55603859a3c52b00c1b32bf157fe74e84a71d3557f674f84b11d354efe1fc83f3036e06cc06693bf06ad57ee2b88480abf30b3474855e9abda57a474454a184d65282af6cebb1dfe4e54af655f7836a06cc2d78164abeb08cc15a55f38d9257c62778484abdf2744047896ca9bb06d40db94dcabdb033c76b55eb976a02446a455e9a72a034474555e79e16129c78a55e586f251faaf0c1b5036e5782af1c3ed0c2a1f22af0c23d043e1a4400f55df9d26097474a49fd812227f2aeec9ff012225d2aedc13903b9502e31e841728154e8610b93a0abb30d1c11d55d7812a071aa8ec5230c5202540e3951d2b9557563858622aba7088c11082e0aba318acaa155cfa72600dc3cd516982ae057400f434b869645a2ae6c46708d613eaae5c6292b3d572638f871b0d4d57163b987770d4d56f621e866102be07aaadbc6490c9a3932ad9c6970d161deaad8d3930c8a107499a80370912513438f87caab5318ac106954aab4b10f40a681e6ab1b19840a781e8ab031dfc24685992afb14543f688e2aadf19840a781eaaacf10f40ad81e6aacb1c8c28143d385f603b214fc6cd27b2121c04e81d485370a7c1e9829a99ef17b467b554b8812023c0e353a1841a08045c65389841a260268ac4a320290b3668a82cc90ef0a4419c43678e0e1322166c367059a21dc0fc8b4ea70f14ec2e7855e90ef0d9c166887703fe56023cdc6450f354d5620082f116594bc6322927f883a1f1a8cec6452b6145a6367824085d319149b142e585d20fc41724e07823a49a26ebc4152b512cb613b829c920b1c8c27d487786ce0b3443b89051a2a2cb26dfc53b11092cb65f18639083a4e4c3cd81d102322cb433e8e2d1c621dfc71480b31c521f243e386c70ef61d843918e270f2614948c84b2d97c6371c20e81d11c561dbc31c879b01fe4e4c71887bb165a36fc32e86772b1a38b26dfd3930c721e6c08c93f10c7206c4311879b022610740e8867f0f8e17bca08854c9b4318e43404d1583fe0b3267bc11d0afd330604582e297c718e49b14bc78fa630125d1c41d27262cb627993f8859f1ccc167467d8cba17bc33e490583e607fc5f6436788220b340f98b2d19ee0f044828877059a0d9c5da8ba310d6116ca7495bb178e0bb45f1841f04ee091466080b10596196c42e882d03c604fc60085ef2b7a1ccc9c4487190e2219267bc90510ee0b3459681af10d653a466087bb086633dc9c4873303e62ed45d18bd317c609dc17984052a9533de0f98bc699834e1c60249dd8e664d543e7490590ee0b3459683670c724cd44ee8cc1033e24143414cc1965a21dc16683670c724cd44ee819f037206bc43584590cfe1a0c20f865d0a3e14d468a8cf7198233cc67e8cf919ea18b4ab24d1590ee0b3459683670c724cd408d89dd077e21ac0cf8683023253e429a80a7001a094c3c9867f0cba1e3c0c881b91a2a36846eb8dbe9a2b382c732813f1a29375e43b82cd165a0d9c31c9335023627741df886b033e1a0c08c94f90a6a029c00682530f2619fc32e878f032208e40dc87c90e8236846968e071afe381411482fb0efe375c8ce4da18f0234540ec927f048a45a254cc43705c5277622d82ed0c724cd408d8119022603fca7c8085060e53a406493a10a6a026434186810bde064c0ce86190f1e277454c8da10ea61c449784da18e9a21f427d4a99aaee497c03249dd9532559c00f89dd1b42291aab3c9df1b42292a54cca9d1532007a9d0d4e90c724cd408d8119022603fca7c8085014e003403593a1032655bc0b653a1a9d20c1c17681a90bde1e3c3e487110e864bc69788d531bbe33f4ab58e0aa5e34bc46698cc119f233641878399016255f2978cda11b7e381c6bf8e05075e1dfc39992f09b430e8c3c09022920b1d3cadf4367ab8a0d9c1768905081e07441008cfb1cbe0c1c6d093a104ee191499a80ff0236377420282290ede56d4ad28296aac70efc22d53458dea09521b3d5c5082248040d7845b10d611641c883c1083e5724adb93452b66) (ReplayFast.packedGroup 6 0x3cc0c781688c433e3c12e8f8c871b06d40db8e98857f141c7f6420f80064f0a031c8a5048d011615f80631d3e3a5c02280d91d15018eaf1804507f20fcc031874105cd018e107838d27d20e3415f80451d1618847508e971d560ab4af18ea31d123a9416386d3115a3a7423480631d2600dc74d8e8d096647d2456c4ad0a2236721c6c2bf008a3a2c3108ea12bc63a540238e951d563a5c74987411d363a941c6874b1d450e3635784b30719083e75595e300063b42022ceab2bc6083c0018ed1057e083c02e8e9d0c423a8402c8e8f00b63a54371861b0c3e16f40228e97055a3a7c254892523d622b475288af1d5211e437691ad06b24f3c3d48ea6857f3aacaf18ef9057d1886543862100ae3be4a6e4a87ac023aacaf1880b1d2e18845438ea32bfa3b44748800301724efc06a8e8a950f3aac75e82be8c43578c0d98cf50c423aac40595ff2bf1188667a95e303663be43108ec31d5e202c76a82cd1e163c3c54385091e992a1e0da81b7150e2a2c00f4ed5ac2a3d642538f4e9d87188467a80511dae3b0c7ac80d91db93b0e67a862100a206cc7618edf09563b52761c2ad19ea188476b805500a6011477c95e3036206dc7618eab01b2202c05180a51de63d3c14384cb00de1abc76c4ec388c20ab4af184a709563d3c7998ef10d92507c405821b267615cc761883f27ca3ba276bc3f300aa0fe402882e103663cfc7a08ed7095614246ce80b11909188677c86209dab0b347664cf599ea578c7518ef91daa33d47ae8ea31e8a0ab4af18f631dca014477180d92be13b960d98eaf10163b94b014ee380aa014479b91231dc53be6001802f1d5d3b660168ed89def00b435e941699eb578c39f874b055a3bdc757880b057e00bc74e8e9f1d4a3a6c28384a319e93bdeaf18003057e3aaa77ac727014918863108eaa9de706c40db82b301453bbe02d943a9dc3004ca1a4ed9a83a4e74a0b4ed59da23aaa107ceaf036650ea101c20f04062b7a762c1f715c93afe35e932e9d7b000c9e64e99843e00e400f4e938d920dda744c7412bc5188676895e2857f06c40db80a50e4e028a156d5e3055a188415f8eab1d2e3a8c711826b1d2518863108eab1c4700e477946218d7e0afc30d861f0c423a5c74982691d3220f4747873f0e963a947118e9f1d521f349fa8e9d0b8a165c2838e7c9c470fe41f995092ae25312310d5df1d2d0ab615695e287ef3a240678e90855b0afc156874d0c4258641fb46219d463a541338e9887ef1d3c1fb959500720afcaf443f7855a0afc74c83f70e9a3a8a156c74f057e0ab43a6862098bb028c001943a855b0fb430a86cb055a57643e346218c42586474f8e9101ae3a2a310cea31d2a098474943f784da3a4a15fc3ed07e60fdc0d986211c463b54b148ebd059a3b8402a874d1d7e021c1a682bf0dea01c476c81970712317437e8ee303b23bd215fced51dc2015471181b3059a1d3415f94f30dfa3b12772d60f1ec53afe11080552c164eec75f4ee19d7a3b54b1486211dca1d347774ed9836e06cc16c80c29d7b18840db81b31d7a4d2c76c4ebd9c46188476a81b1036e033c75e802f0562028a76ace230c423b840288ed51e7a035476c4ed59dc2015402880031c463b5475580d701aa3b447a04ed59daa098c76b4ef38d960acc11e4ee1a9e63aba765c1b103663b82711cecb0e9a388c77e80550c423bfc75795e12c21388e3108f0104c6097c7114eef9e56097c79b4ee59dca09b41338f1e9dcb3c841308f2c9d9718847808f1504da09bc711cefb2c523bfa310c61b0c3e06cc03881a1032a18847118221298a582c2df8ecb27623afc1668f109dc33b844dc820b12d53b860f981ff13093b46279943c9d970fe41f981b30dd6095c39f874d1d5650ec1734e2380e206540d0861b0c3e388c76586bf2c0a4f2a765c6211c4611a4b068071034206cc7688ee11dca3b2ca799395059a12cc762cec5019e3b8a773c99b03e62712772c62112413b867b28f289d973c8c7974e238c424e543108e2300d600bc3a68eae9c4701c476881950c36187c0d085bd0c4206d40db81b31c460b3475f8eb727ae05147928f6509523d4a310c071032a06840d9805100aa015c3108ed11d960b32768d5e72c4e58a477d4ecb80e206840ca805100aa015c31080030336185430f96071d7e3b44ac2845d0b01388e0d98efd1e6e3cc479a84ad0599188630d861f0b7a0fe41f983f703661afc39f94e505d60e3c76586211dfa3cec76a8f311e7214448cf46218c423b747b08f5f1eb60b241b1858f1b0d188630d86210c2a187c0d98e231ece3c5c77283630b2e07646374e2383663bb47708ee70b1a0d8c6c38e170e66388a776c2c90a2249f46294ecb8c360fe41f982eb0c3e16f47798ecb1dda3bbc77b8ef90b160b2499955e185665782b07d60f1eb958a601995949da33b447a9962701ae3b8c1308ed49da301bc76880d71df53d967b282611e69589e77e82611e293d4e79982611ec53c967ae82611e493c8e79182611ea556561569594821f1aec196810eabf71b34afd562587f20fb40d881b7014a02a401c82b680c706d40db822100c6007ab11c02f0149586616c9618ac1b06d40db960cac4317bc24c54dda9ba4f0ab0fd61f18f207c45a9561f840e07d457e561d8cb60782b0cc1b70366016c066560999de1f4c68756079d6e)) (q (ReplayFast.packedGroup 6 0x144a25562b9f9a097c7e55619aada4e1aaebc2452c554efe330927c908b02ec0f348039b2e31fc058841316b24efc12196192bae0c5c40188451f15575e6778dff0742572a9dfcb5908264efc18b83852b1e3e2c74883fb00b209ec061558f8826014cac78066a77f33bc6cb8dff2bae4efab1ace4126a71ccc32b82d126a61f3a8f7c26d23dd200e20988032b1f08ccac755d196b257446ff5619ac323b32af3c02f056950de0228806908b21141fd4d9d88260fecaf3811f286d08d611a8d9cac6723544085631800e05a2b17c24f05c558b602a91fa8e730154a66431b9e6a1ce439d831aac570e8c9045627801a029279ac7211e69585609a81ee85a31ccc1685611826e0da2b07c917121958362f3818c9ecf18fc7b3560b8cb65012168c0b505a1581eaa0960580e23f42ac7c03106995426a8e958ea7f32144415528b988a124468e4f4d88023d3238cc347056d1c5ea8081c08d0f1c64343871682431f4c0904f538e4e0ae27a6c34d07f6089c13a82969e8b4554305c0b326ed181e29783d282430ba409042cba68e02c4165860703c114f6a6187bc84fb4dbc099421d880639dc7a995010f790486b0283bd02423d146108d6d082e24c404780a921360ed46874121ac0a0c5c1ac8323235a09f420b8121126230846dd8d6d1d0a39dc0d6840327f2108c04782770c5e3af440c881f103a0ed43da87ab10a2235c14b829d044e1adc1a680ff0abe1594305853d0a7e00b438a821d251509f68d69605062e104c39287c50ee61ddc13e950918423d3468784030ffa0ed4af64f45860a201c7a28efe84fb06cc0a68e8d087a0fec1c486f504fa3b8412b56059c4a1084b028417126230846b68e77073e100c17e8ebcac0b10842098c211e9a0e7c20187fd111a3d142265603889a3a742018bbea7f3100c99987bd1d32356a7a6cc210e4a4fe42018f4c99eb02bc67a5601999602c461855ff80a201640d255fd833207aaafcc42522a957dea4885c0abe31fec448844ca693183cac342cb835e4d1c42b82cb0e29124632d93488297052c24855e9973202c45e755e788260fec1a68233286d4dde9bb882aabc314a42468514abbf032489b55db835649840d355d9885e07829b3c1b506324d9aa30c0c128c1575e6cb8dff19de56e4ae8c3a12b3d3d86058842f1ec1572e89c95b92411567e1229208ab334d54ac8c851103d563e064932f227155f6119943eaae34ff40018792aacb045c091801e8fcb0c1479a87e4aa8702a47088c0d073e023c84d5541876e0e7c5a6553d96460edc84d551d876a0edc58955098846109462c54dda2d207aaa6bc13b030d52f6122839b252151b61fa83eb07f246faa30c0bf003d24e60f5893902d150f61a78351007a08f23f2c27908264e44173928f056e088403b805b2c4a08cc3f293670d3250d618c801e8637104c9b3938106361a9aa18cee91c8d0d865a5842f2b310b2e165836103b5509e711835491270bfc17e8cba8fdf1fbc449541da26a44cc1309142a37f4e048df83faa81b10942108c70a80f0bdc17e8d1ca33700e48cd539d88464e72a00c05b29994fde0e99335006e1e4a9f2c24505ea481a9e7c0b3227d4efe1229134a77744cc8a182611f16456c89a53b1a81a426490c80d3226d4e762108d88a6970c6c1fd53498162078299dd14322921e8c8a0533398361ef47384f419e820d528a8c41322a14cbe9978daf01663162997c0b1016a327293ec1eb269e016406351f5a69211328f6c03b091147ae00a8168a35b0bfc17b8ccaa33f3f3c903915b80aa094a8aac0b30cb207828a8c2b722430cec1fd4f67824e07527b2c5252b3d3d8e04980e89ec319540f04f5f884a07827aec3050ea93d6e21e83fa9eb309f43874f53884610846dd88071c493ba620a8ee89e9f04fc32a81de9e9b1ef473b4f4585fe343a7a0c3f505793cfe14e8f3d89be3cee45b88529e73105499a4f3588263cd279bc5251e613cd618282351e6709e415b4f3181260f4a797c7390e761a9a796c42b23d93cae21794069daf190476b41258c7e0492794c4092a393c96313958e9e470014a30429f8d9a0a7a67bc54119ed3c8629195ca9e3f0824ae84f178caa576a788c6412ac93c3e20d94bc9dfb101caa1492b8056448207cc0f922a10c56023892a843b087418a4ec388123b0a77dc02d28613be602794d69de70184afb4ef18d9e576235cc02b0d713ba631f953c9dcb099499d4ee388d251b276fc439229913d620781d086831b2c27a40f5868203d2456c6cd1159050602081409dbb10449fb4ed98082455276bc4ef09ca509c3e44ed5887255ba768d591052d3b0e31895d69d7b18c4a8095d69d53197c2f8867e9d4f1edc40582b49d4b074cae780a6824b388c365823f024a0752090c41702421de41a84e9f8c6a14d433d4e9d88020bf4226429f8902190c14f4e998c5e552a3dec6310f7916ce37985b327653a5ea0081de9d2b0784a7180ea9d27195409c81de9d1f12fc316860c9d1b053421e83849d134d3c1664d9d882655041a74cf58a3e03a2543cbed0122389a3dfc72b27f11ef604881c689eb00e4159824086db13a427a862286d70db41ec836a87c71ef43df87dc87c30f8c1f088ea87ab0f5c1ea88ea924b194429d957d0b3503d607a83208fbf4e9c41987de915b00fc8ad48a5805a1af423d46d380a6) (q (ReplayFast.packedGroup 6 0x56ea41ac83516be3d365fb87d318413c060a480a91a8a356c09080912a792d7e3bc8417106a0524b039627011e0bccb1a95432c7e108caa0831716be580c780909b22724ff4446945b087a213401b8f4c96bf58fc047964116be3a62b20c3b716f158fe047840916b2391c5af82b2aa87581c05a8e410fa639faaa0c4092a823af44989542ac7b1f4c6555635811e1de40908e471d32595c5af5627829235143e98d6cac0f365ca07c7d31b754ff684d913927fa000ca2d4b5f85e6503c40f42cf886202d4167483596be20d2af4c4d31df557461dc818aab9719840af81ee96bf10e45af53e5885210c471253bf8a4a23d241ad3bf106a1de42058fe505e624c49f28c21173257a4606951d8922024ca84c82b281f1fec07153e592620bcc0479333103e1fec99780e2a667102474c9332906b4efc3bc8db3179e3a6440c934718b236ec21988348b3b1e0c29d85cd027e16729dfc149177e052420589311ab63474622842f1ada124441587fb0292347462280b10fca598a165c2cb10314a5eac88296a2af09b494b5061ac820e227f2c42f086232aa7c4cff71fca09b47fe4eff988a023c5cc4e9784ee214414b4835a65e58723f2c7e505e60bd465d47e599960bec68e42a3966636cc2f1818c81d3149405a80e885431e0c29d821d8caa3a5a0a4c14905460a84392821c8543104c3cd834905410ac65ac82b117ed0876151830504391c662159652843b104c10e87c48d0f54540c6421d88261efc10e42b38c5e574210ed66102920a8c15983490ef21a1c176839108261f2430a821c8d0f2d645fb8e47020a01c47d442b3acc204840a483bd054633bc6cb8dff048a10a41768e4f0f0258d2151c2b305460524b30804522ad0ace0a482b306771e6c1a492f085670524b3082a3235a0acc395833b1dfe0e4410e433b97ee38e40488fcf21320c6e479802f2c4d0ace20987c52cc246b40a4834705720cec0178fce8563041472342a38e4a59840908149077a367413c8718854319149c982b10f9505260a4830502925984209828706461c9418d82b30fca06cc41a831707f60a8cb2e82a1069e577c9178687213520d63f282b32cc205241768803106a3e246774835acc2052415988030fca0bb441a8f8983661c9420987bf233a087241acd9727ca37fc8ad959e90075504b2d8cee8d0f47cc01286b7046220d443786870996135c45692248fcb59840a482b30636542440142b3863659840a482ed024233bc6cb82b32ade41847258dff0f060e8c12293bf24110aceb30812105d22fdc0a48d9706361c942098c7f01620acc18b87bf0f9238e430a809107f60a8c833940f1ed90c6e0a48f0f2cc2052418d87e51f12547417695caabeb18bc20195d1820a07127c4c43d19de365c7c495d0abaf098490455cb87e6104c3df821d8fa6087461047e5acc20c6ca848cef16b2365cb1e8c7e863759840908cef1b2e0c6c63f8f89087a575c6ff431bacc204841748bf70292365c20f84130162393c248882b0ff60c6c3df8e3886370bb4b3142b39b2e33bcae58dfe82930524159831b0fca57d47488806abeb0524159831b0fca5984b0393e599de2d64b1f8dfe8fcb09e4afa83a180a20154170431b829250dcb30812114fa052415983a1070e1c943f2928f2c4a0c6a1d0d66127c90ace0a4966107de10fc21d82b30742550490982ff2c110e86b308cef16b237fc1d08c7ea7cb4f9467742b3829210ec1f79661082604841748cef1bfe2fdc9f28387069e38e404883a321360acc3e253e59c9e37fc3b983a30f02484c918878d0dce1bd49168265241105460a8955e829359848d693e50292484c090951c867f0fd419f82b6a7cb59848d6921327ca577ea8e8cef07722d629f2d661235a484c9f2843d0242365c63f80b12bbd598e04880e2a7cb367409095409b3b46b46778d971bfe36749f251ada35a33bc17a8d96a2a3104c8a882b70c2a0d1c3e556618612598219dc4130f7e46743e2834728890a9e209833b054d59869d6957507e21c9438cc4130e321f12b2fc3a519c1597620983fb05420d32b2dc3a307722d320aec66102ba07ba830c31720c23a323bbc4130eee1ca43e255cb848a0e8cae5558f8122070a1d0c1370742470cac78fd0aca720649a396528107186404b8082ac93592441456598e66451a7c4c2431b2e10f46ff93452b72094c8ad805f1f12595e05a8e409f931e1409d8fc8acab14ec74b5653a2aa3902afac41311e657d2b28c77f1c41593e2539032abeb57d4033564d862e0e12b25c5e703155926409818a854f0a9c1fd4ef59dea0ad2b23c1eb00b24d3ab22c06711e600c40e65255a40e44dc1649220a33f10c49a941498292104c2298d9714fa33bc17a8eff1b3a0c5c1fd919f07121bd412b805b2ace44dc0588c7ea33f484c6ce831700be095c375921d04da47c47e7823324aa563a6cec243233d052620984531b2e104c2298a7d19de0bd49f28eff1bfe0c5c1c28fcf00a6563c0a48d9ca77f365c6ff8429048658d47274845908a20240298005000e4efc0b456439f1a3e4c1368f9c902b1fec40a5061862e41841c481e72c831bd402d8256a0c306cc18b8413029a056cac793e920c251a2b1fc3a11fa13e267c495cb06be4522b1ec0b1077244e47e8963780a258dc033563b8dce1e32b1cc05100d658de00280c2a897) (ReplayFast.packedGroup 6 0x37fab54d56f0f1d59463c09650ad4f005405256a5872e0cba3dfc41b0f7d5a8e3b68336a98f194ca6356a1820e306ab4fc81b2c69146625f85250a313c060848f00ad3b04b408291a2ad371c8c3e156998842109c7124f1188ce11acb328f10ad2f0fac77756958212420a78bc0b31e2d5a4e08181c0ad2318c47b2568f8c7a1f1ab46d39903815a2e12782eaad13032483356878fa637cab42c1090ede0ccab41c3e907115a061cf8dc2acff0eac22655cb887a572a9dfc0b5277d59de3b095b30f1921fe434887eaceb104422b4fe59fca2072a77c4211d390c961ef8325052d0f960a694ee85130a241f25061ab4a05348308e8c85a70adc01c86c5047d022e169808aace700cc11f566d8d8a0ae2b35c6c129c9550611495408663219c19856538dd65002b1ac4070c5e04240e25609806204a27a7c42b1e9d575e13a82ba8fc301043f0557b903a21a419754c1827e19541b4957b03bd3c069cc83328e33001c007806685630aec15b82a380724bba0a4c01700120292090c1210676052420b812105461c649c982e90562577cb3942d7abae48b2158c43b2665048609082a32c821c6418b8417029224c40548f011d665304b1a909905ae425ca058417056258248418349068a1f1484a874d2b8b098485254c182920a8c090841712625904aef965282430a8cb20812102921c641de967714f229f421d8317082e24c405496531d661ecca6087ab0f42429485595c521594cce20b833b08ad1c6615196410e320ba44019393082e052419d96728e3359b438c88032cd6105c0a489311e0259d2158c2b10fa64cca38cd66d2cd60a8c38c843f029255bc0908e4b0f1e37fcb3b87832159571637395c4acfb59ecb288e24acf71e043c18e86aceb0f2c84d4719908a1c64b3688032cea4e4c0a483cb2ca559e6a618ec2acef35140478bf6aceb59b438c84170292200c1e59673926251ac7e85671a14a428e3d890a2acdf10dca64566d8546590621b830727591c661749641024231fc5fb81491a8a37fc4228e390e323b0ab35c149108a02a2b18d6672c62029a56ec7d315b943b6200829ca1d743ac3d890ecacd3000c0954eef85ce3bbc1715667801a000c05356658032002c05156638cb610cc0ef5661882e1de431e87caacbf530c74c561d88665872b2ec40b10d5596e21f965a8a0718ec281861d0b09596eb2280c100a6079a367c6cf00660d32b2bc40b2cab0eec22b4e5facaa179c2f18e5eacab2de42ef8b62aca702a4780909aac830a8c21b95baac7f108422656378ff60f4ab1ac8932c2b58546a2415b82b6557ab0ac2fb19dd580602f82e4aba7088c11082e2aa3b0934aaf805905c90d96abd8364aa2b0314ae946cf869a1b3c11e54c78f0a1f3aa5bc2db28ad05560ad8155003d51063f2805f05c1501e2159154a7ab1e0487747e585ce0b843bec6f129990a8e0a4877d05460eec18587e4a77718ec9ea4eff9fb63f341308fca9b3b000c06347e582921df43f2833b108a02a47809098908b105c49842a385463674a0342a38efa0f0420b81490fca502c19d83910546510477f844f12622114780d3bb177e02446ad484587220a8c7b6884522b6425cb1b906701623c04b004eff88b23f3c84c84391dfe02c4b1b9136a88324c4054540787961df26cec14902420c2c6ce4e818bc63a029ddc08f28814e2e057961485472f3c68e8b331b66041474c951505454cce6108b81020a3a12959c5490c454a2e4148fe59026061a7b1c6cf296e0d32367c34d0d9e0d4241ac5250a5e396a3bec149106a1df420a919d0e223d8c7278dbb1ada04842118b81076e3a74446884d26aa024c4988e769ec71f4c41a8d970292351413b877d1aca10544988e391c8235ce21880b50e66195c29284bf1ae53d6e45e88d509b618242ad4e23862e3d6a6b2d4072666365a4e2c5251ec520d63be841528a220d497887730c8a4d8c8ce940b036205244988d6508ae0bcc8ce84351fca27146558b011392325463887812b92024c1d2909b2ae2388c95a916b27164a2a711c74d186251ac7119468a5174acc95a82c90dea4a427f2c4351fca467497880b12516116c3a6879b27260d2cab893bb2cbe44e2945c0b105e62e04a8e8b6a9acb3f943638c451ada2c8c6b2928b0bc620ac414885b102658d421a94c708aa09d417682cf1ac158d65918d37026e589e1d2818a906b1df4322936328161054a2881491a3a31645998dbb1b66178cb13845505da316421989311b52024c41a5627886a362409b960b074a20a44098187287b03fc3cd53538caa173cb2a49dd8cae27720c2c82910260612997c9370f9d3c061228c70906b31646d7932f2a1245523bec835082e1f1438f81491e022efc3e38641181a024c0548bcf05e630845d4943d062e2fa4122877d0f020e8c877477d88621df49a98c14ac0f1904b1a533385ee0bcc6a24f01ac0e589c20b883528161f143e387110c824ccc78056358e461f2ab13c417106a502c3e289310e22581cb1393338812023c179827726665646ac8829cac4f581c41a84170f8e18943e28711126205246b684312c4e209ca28928aac4f05246ad8091117a3d946b05607906a105c3e386250f8a1c44498940b029234746d4808f2666207c4608f651b5d580e02c8162aa870ee40c65541811e54f613b8296a7fb19840f74b5f8872))))) (q (q (q (ReplayFast.packedGroup 6 0x342b38f270c455e1e3d890deaf0b19e4a4957838d9a4d32bc0c7b121fd5dfe33b81e9059a4262bbec53501523db429a80a90e923dcc06a8f6929763de422587411f021d147bf86ab0ade3dc4132804f2efa0a441798f6f00c61edc2538f76aefb197c5ce8cb319620814256843908b62c14afe8f7c80c71b5c031577b8cb610c45a58733105a4cbabbcc1051fca0acabbbc40d06121162bbac20b0f795dce393875890c307ac16646bb8cbe10e40f5423180521aec11842a3868e0a8a2c3c0530062161a180c04f058a170c4308300a337275c4ec839313a90aae155919aa85f1b8ca175771852a3f72b4fd69f08995dbe32e8b5caedb5d54a79463b8c7615f2bb5c03124ed5da602a8256acd3003cb3457678386540e9d186748e6b10443e246d98db21cd29c3c6270c924e1ca818674a9bb10e4a6e57658c7207529a6c6330bd64d32aacc317077a5562bb1c6e909314fa602d93e8aeaf10cc0f154b384aa094c34594b287cb0efc1f2459d8caa167241ac5311069563e318958ea76345b49d84f2383623c8ab99c1fb2ead5c162159704ae17103ca284ea98c663aa278fc4071e3d560632b9580a90f00b4a434ed1880a3b42443c42d110d164e2198592a7df04d49f74ebd88123af2966d733201508d63608234a54340a4258904aa52b1794b85434f869e4f641a6516fa52a459c8ca82c522dd4a5695092cd25295d8600a812aaebf10240e3575d87ce0e222dcc2210b715d6e326864f0c9232a2bacc0d71f495d5e2128e92abb302c4aec5755801a000c05157299f9e5ca47c5575380761212ba6d00b2e9a3e6a8f6c4f923d93b167628f8a85070a0c3874d139a263e6aba8d013094e4052020c04109055cfe814973f20955d3e8069005094e401ab98d7310b095d360688f7cae970bcc6a3574985ee0bf468f5747802a001c0535741843e5d02abec413056e55f415d57458c8a1f2a7b3c4151ecd388e0d98e22ae871c94b30574184460adab9fc4a720695c5631486271c695c36b8682ff2e295cf632293f68247048c24156078692581ab9dcbf9012238ea7a0c62b0c52189c604404180823d025f3c78117cd5ce62e885db19415cde7ba900301be405a19fc413067d5c6e20482f91d795bce2e885db1d05048e20a8123007607327fecffd01bb5bcc06e80e11ee53ff6b8d8fce84df3ff4132826f1fed3ff67fe826320355cd632084faae673fec12e8feeae631edc1a9572f81222e12b96c2fd05ee27aa762cfcf01b23f5a16bc2d723e508568f98295245d080e1018ec504062bdc1048b8c840708541014ec583fa3b12b95c6c9090147b636491ecae5303447b65727ac4a3abab92cf8b2e463f5a5bbc5e516ed5c8e0698f6cae4300cc035571f904a077a890c093011e2e425bbc5d10bb62dda7f8c03327090d0e1a19120868b06941a281a896172c2c1cf8b0c9f133fc4b8f8fe904c23e22b8fcff104ce3e227f8cff12036097c7c4571da0963fbc1308ffa9e83104c01d803f1e815c6e7eb80df1ed95c662e885db1c890c6634b854c81fb0c6408a80fcae2f1b14a72564d80b2016cb26571585fa308ab89c25f23e15c460488bb2997f0bcc6ca4cad995a32faa1ac4150362483e9c0943507f50b1e16382c3241d344e06c9040997f32fc17a82f3196132fe68982fb197d4a8616382c325414b3616492ccae1f5c3c17b82ff18495c3e62682f518515c3661482fb18713be61328ef8aac310a4ab0570b8ba22c82656c2fd05ee0bfc65657098c9216628f5c00d23d55c1e007800302615c1632a813f03c55c0e35186910ef55c062138425195521c64388332adff0e4422b56fd8d1e1e32b7dc76f1e015be62ec813925163a4ab7bc1ff18c9514ea33950703990dbe1fd836f05c133de31f8cf6a2f345e43da9452adeb01640b256e7adce580a08cc09b02320732b79cf7b01b6402253cc99b041629e2b78c99f041629f2b77d2ef047e1b2c3e256ed805e50fa6cec0051b395bae0ca81eaadd3001400180c4adcf005400780c2ad7f2f741058dd09b3f54646cf87c2a98310aca605637ac6e207aa63c657016a5afaa27c42d0f0a531ca279560adcb18f43e45525880e5492b64c79b02265b24ad256e3845233baa92c62f2a495b860d681af17315b7eb6f820b03fe2e62b6fcbf703e631fab6ecc5903e62f3aa6ec66129b9375e1e0811b1bae56ec1f78f62adb74cfc6f156d99e1e5b02b6bc42d298d5a860588e94892310c4248559f82065a82a46c3952b3d3b66330948c8a0754646cf94671db2541c28156d5aa32367c3e256d3810a4e4a0c2c42d0cb604dc0c281deada3426ca3391f2ad9f3a3416c95a4ad9b0ffc19956cb87fe100469456c9ab9e5182b63c03b0f255b1629780ecac23582c41488750f025842b61c42b08663892b60c40f26e5584618783972c215afe3998518a92b1a5ca4a56bd800a005409756bb8f36573c0974327909a1f6c19382988a7b14f48aa5515802e0044a8a56b988360feab5bd33701d1575e04295d69e03101c7809634ad6b005c00880c2ad67005400780c6922b11e448a4369872e0da2a95c4292a55535e2ec94d6ad63101c0d6886510da1c5441085ff1df921fe0818407035a55ec19785ff10fd5abe9cc8efcaaf7101c081957b1df95ab620d872b05620e1ab55c72505621f12b40d6ab2d023742b55c3ab0732) (ReplayFast.packedGroup 6 0x2624542809513f526664a08999027225aa88dc209020a5d9a88bc20d0ce944563e989a492eb56244ba490588d6119c482510784162692881d10312aa07c44c2510383f607d44a046b78d221adc34c8700a1f7186c33f50938c6e11ac2369092819f3e0c0678fa0a1f3246c1664593897e14942c950e7a01e036c7c050d9819e3e021fbd39507ee3a2a869c3032735424e0d990928d6f41ec3418535150a434c35b80910126262442089faa1a71a0c29a800b0032562405346b7a0f61adc530967120f60b34105865f216a2622868c0b520cd1ade83d86990d22004c00586b708b60c24183823d04ae277c865c06b1f1128ae0f990669437273c0588a2a8d6f1adc227845120f6286a800c65f152718dc33f4a1b8d321a44009800b003221acbbb8a8b13be286c12b80c7047a02d476f82cd28392a3e37f91ca949719742de46b7a0f61a6434880130016292c1e083bf13be08fca669419059a197c76a84390d765bac54981912e3a173435b8a8e949741ec34c80130d46432c4ef90d1268653345258a9d0f1a1e0482d9001202143461e490cf886a4eb2865c013001601a2864c439296929b632e8a6d14e943062238449242d42f632f90b58c7219fa35bc46708da449a287c6b70a1d428e31b94729def0a4477b50938cbe188a848c43f2add29c6533847114e1423e3079334a10f098c94f507b8016004c035907aa0ff1a643488700a0f71a64348907f0e0241ea83fc6990d221c0483f507b88d2119c83d9085894a12b48154a6d891a29b283fc46908ce5cfa55dc48d157541ee8128f85896640da7a8c43f269d3be631a95cc9d9311a42338ec9246612ac91c4ec9894612c49204ec7820a469a75dc305251d3a262a988849b0f02ccb0e4d4b887e07aa613c0912a512b1640e88d70ab929760908a3c94a3174456246d78a0e1b5a1bac55908f9042e1ba810a9257103c435491b8cbe19fa483d00b1fb2228e06a8f9a90871de4aac4737aa9a5aa226ac4d51ea11bfe37f91c70b1e491237fc58d0b16473a378c57f2af2160236bc4a3295657a236ac7030e6d11ee016847a80c718dc03146d3832e508a357c3590b121b4a355c2130ce916de61380b319b911e623c824a8a1b39343998d9489271e6401343e3908650ba1b9cd870efe362a16fca5d0efe294212dd3a12dbd08ae0f580c882871a2c3c5406388221f1a023c5350e921d14054804721c2018c83c80d52149018e3a280470a6a02a47bf810d22021d243a082df21a2013c3718051124243dc870911b00c60a447f890ba80c73fc4868805121c242ec035825d000a49d477b40478a6a02a40a1804700c608ac7b494bb1ef2129c2568f771efa57ec3d38f84845703547b640638a6a02a40238063059a3db2031d77d008f14d405481430e821d24086825b008e014449080630456440c86990f904ca1abc1f1422b8d5602a40318051124208ac1b987b1219d0dce02880a904ca1b5c37f8909120e4e9c249837321e243fc49585b7210d0dce132805106e5124e48180a908b65e0477c90a308961432115c6ab0152018c28f822b04ca0f8ca5887b321cd0f8e02886d50dfe241c1b9d285000a4e12115c0a907c63fc4857406380a22484031822b2196129c864422b80a208ac043849321e2421c01586f12962439c1b9942b21251bc613286ab107e20cc3d387b3220e439c22e850f216d124e13286ab00a2129c249883f10661e9c3d990fb21ca068422e8069216a0084287c291282d124e36b826500a23be416080c7000a01a424f81a121224c94872422b8456129c25690f4845743c425990fe80c7440c25384ad21f21bc488a404784b6043429a80a902861d040238063092600d424286cd04561e9c88f422b821a124c01a84850d9a1edc11587a72181124e48d84a7092508ae086826b0522143c8658ee5107e20cc77b90f10f6208aa287c4a7095a08ac249c0d5213908ae01a84850d9a3aec01a84830c66121436686770de2159c0068f270f4e3b243114063a0e6129c256907120ee57ec3d3907e808f14d4054851f00c609ac35883e30dae011c37f907b12120a44419822a87c71ac413590d321960a4436a88a30455018e29a806321a641ec85e80470f6e1abc87c40638d56018c8659073008f011c1f140638d56124c8358265009e018c833844b059a3b7c286c2f31a75124e355804907c6035484b43e384ca0b0c031425b821a14d405481430e820b7c43090851d12096c83480d52129096e36a84610152147c10c826b0d621bfc4848907274e20cca0d83e304560a44763907b00924cf4249850d0a1e096c016847b28f23bea12dc25b0f624452115cd49176a352c11594171dee12fc31884070052548426d50858f623a24253825b21ea00d424286cd1d771e9c88b4e89a0e6246e06a909e90c30154b90425b90c200d412d486180aa01a42f8848304b7427406a907082871d2429a8f73021a436c0a190c500aa096c25384ad21b2437c378c03500d217c4241425b8e9214d40a190c505be1bc402a87b121be19dc84c82cd04b63a2216fc05512360b74064954d2a1d050e08690db0dae3aecbc387b121be19dc0439099210a0b340eb9789211e5dfc430817101de0b7c21e81430b12165ca4b90e2af1350ac86f578780a60144bbf97869d77043486d8ebb094e12b486c90df006a19dc33c806b0906)) (q (ReplayFast.packedGroup 6 0x495211fc4392eed08f621a9776819b0334184800b15761c946358735146a1034a22834708b50336066858515762664066823d0be603342c2823f0a3e2aec11e852718d62b74348867511f61ff4aa589492bba27c488d897b2816280a348c5850c9a4d922f9c5850fa217944b24527842608344a0446d88120aca16fc4331d2503e607c83fa84d3247c16f826904d6097494e42df9516097c8ab423d8d32004c35189431daa08f412b878b0a4d08f64a18ed50d321a8c11e878b134908f64a18ed50d3225d40058691047a03342c2801308da0b7c27a85f30e02432a2f9c20d12e10b7e2c285f313be0b7c34c86a30f2a4bac94692a304be2622236c6990d46250c76a879505be11b400c80132c82031a236ced5087203342c2800b08ce11b4731934f033220240c8860f0afe414c4efc5db14a125d64a18ed500161a4411e80cd0b0a1a6400986a312ea02bc73195a5299a1e5416f8989240a484412f923110123f8a4bac9431daa002c348823d047e03342c286990d4625d43c58527134a0b7c90292111312097413092230ea2494a4d2c3bf029a0e2a293c4390d32004ca6683bf2b4a053416c852692eb3b5434c80130d46006406395a50f2a0b7c8a4494392ea03342c2894313331f444d24943819a16149428999047e147cb2089430c5627b447a87d114352666066858513131f444f4497589ea103c11f800b00324e4c32282e9014e13ccb8187ca847f31ac11f45098a1225d49248511227d142623589750a0e14248a34527ad06480211fc0cd0b0a149c11f45b9acf2587211fc6990d221c0400e8013001600644cc823f060e2aecaca80a700d616e403791b313be26244ff4999933211a4233930f25f64c7c2538a8513f6002c00c80a72219266683f846b0e221d4a4a1c7d1142108fe235875a819b18dc4cc90931dba2aec009800b003208fcb208c6b2b121d3406680ab276108fe533865d12860b7c34c86a30f1608fc4cc90930026002c166806b08ce49d48d984a3095640aa4a1c23f14ce19744cc806321262aec34c801d0026002cae18165059a520c03691b31542250c7e24aa188d2119c2588a718956409211fca670cba186c4cc80630822424c34c86910026002c5508a712b8610d41dd93ad047e5414a41806d1d923bfc4ef4a718d321a8c3c582df2c8229c2550ca670cba104484986990d46115c21b84350f2a0b7c538c01d002605b434c93b9003203342358469239e491492b91491dda4842533c68113333b7435b867726de26163a7804492eb11ac234923d227a142c9214943933208140f9894292ab197c34fc43d03d511ae99e858508d618e400c84fdab1210744988ea488d74cf42c2869f0a6a3be4393846708d618d4b3284fc8d3f1a7c99e8585001600644ba8a67130a02940488aa112aa29c42978a6095432a0435b86990d46119c2f785f114ea1e2c296877f21f92a2e9488261255d27fe86682612215263e224844b255525d699e85850016006405287d3220e263c4ba8a70931f1f4c5578525158125d699e858512ea263c047958913fd25d699e85850122024c4ba4a718d6e428433c86771d664dba296ca7114c1149e2938aa10a5a2a2a293c5230a4e2a129b2c64b15814cf634f9102a61b177488d51038fae1f44540469f8d3e1a64b20873c95b30bec11490b093734bc42ba879a92d7440c4dc896a92ab08144aa42df85be1e043c18ad8a5e711e4457528f885e07869bb81e0a50b0834100896a88a7103c2294ec99d9211a42339235247a129c92351b388ce46cc82184a7204d49d6234903ea36711a423392f32c9e4c32893c2b3020a1a1a55ac76d1551256655a813912b128d620d8aa90e4a5b94b8149f18412449a4bdca3513e23b0c4bd51b18c56083447a49ed85f60bd44f651af8e464672893c67527463c7a412c8250ce93cce081818695bb18ac314898e94fb10bcb50499fa68e57622c2cadd14fa16144cf8abb95764e4a788c62f15ab1dbc9b54acb8c8a10748ce8a0b9262282a554c41b0e4a1f1252ec41b2aa5295e211844c947b1efc78849058c822412505c7251d492796b1a956d0abd257eba8901a86c309dc05e83608f2308a417d91f08b0b2aa44af81b9003a002c2c28129033e449a2c2ca0b14ba59044af8a3d0f221a6434880130016279411f82570b0a295c8d991b104ba46ba52bc6910d461dec513c63d2aad282e52e8aa92c82257c0dc8a0a8b0b119c236876d0ede16145654a0b8d22002c1208a0b144e28f43c88699003a004c4f2825704520bbc92d91ab048a04a41df8a569553116c52ec2ed2c82289c4af8a3d080e1e441848c6b13ca282c5549541011e18c49b249c98e4a3cca4afc40b0646297410289c912bd2aee005801918d6029c54bc72523391e463c8943d133d1e463c8895f0206081452e435188160d422c2c63d0b091e4607f91270f222aec93a81a113ca1a643488a970e021bf47ed4abb8f2203fc55d927514b92aee3c88a7d224e03fc23483ab24ea489c3cd899f02122b2c2f68a9715762b5293ac79b2de11e4607f869900261e6c2088c6b2c8253a451393b914ae2aa44cf91270d32002c3518019014a02444e48109159617b456a87910f06435412289e4939328f452e83c103e62722893d07b152d447e31e857e939351444e44351862e0eec1a849b9a20626e410389429313) (q (ReplayFast.packedGroup 6 0x114e4e882210012088c008821f002e1ffc05180a70c86114c16b8fd115ba2c247ef875112421d3418584fb08761d1c9e382ea88a7002400b80a3014e27441108011043e58ac55088f313ea4df41d389ee81972a7411182250cda032c759845313b210d420883fa88a72a7436b80cb21363acc336869b0d261a94112844305fa4264185843b12d6105c56040cb8cda1b5c34d869300121a941128017014606c406584531fbe0c2c21d841d12d5114e90982fd13b210d422940cb8012005c05181b10cda1b5c34d8693044600443528225043e2a844ec82fd157647c4764907b019610ec4b589850396275419491a0a0f700241118011002e10f40a68985128a0ea44ea4ec9844208941c29457087a032e4e996b50196269a55dc009002e028c55089d9061606c455d841515830eac4ea4abb88764e02550c4352a9119b636b8a9d0012005c17d87ff014606c455d8aa10cd92aee55d8adc8cdb00241108011044a087c185843b28ae19b456091f28cdb002400b80a30442004410f82290cda58ac12f88f3032e1ed4905466d844200241118011043e005c16b8fd1130a1d44479819724521a0c915866d14711ffe110821f212a425c12f909a8daf2a7411080090022087c83d9095212e3b2417d8d1904c242947b687ff12421d443a68747213e427485090a70dae42a2764ca9d20f63acc764869b0d261a9411289d3087625ac208907f93b21f4c4f3507b8012005c051841d0012005c0518fdf03621a6c34986a5044a41fc17d8d1920f60c2a83fc1b11d921a6c34986a5044a274c83dc43b12d53f7e0d88aa09d932a740048223044a005c16082f31d92028c0d88fdf086a103c1fd4fdf85820bcc1858d189d933acc84c8ec906152a760428a9d272657ba797c2f301952b46327865b0cb239fa4c8c6a10d361cf4b5a899115a22684b2c89769df30a4c8ff828f243d0a4e14a829323e13bb6391939313153b2e3a7806e95a3259c0598990953b2b4454e4aa1886a103c9c04a9d953a0bec5508d18961308840048011044a2c22550ca9d15420024008806a9543088410f8eff1f961d34bb84a9d810a002400883e50a0e26a45508ec700ce3a4476489f5153a0f32764c43508a24e02763c2ed077a0efc4f789f5084a0ffc226888b268e45545004b099fa23a340334507887a56f434d82210d4a0894283814d0f160e3a283c69b04420024008821f00ce3bfc3a88747276628047eb8fdf0a0e3f521f2c2210012088c008821f2832346417f82f5161227d44f5843d07ca0b8c03387451ff93466004801100d63f3a584c2ff05ea27d44f584372a292b76110821f23e6482412e921295a30024008821f04422b06035962a9577088410f9713240d2abe21d82ea95430024008806b1fa12a7622182ff001200440338fcf1d220c2c21d841727010da618783689517024c0488bc0950b42148124a8185ce574c4b84a75801a000c05240f98872197cb2386bb1dbe06cc2088edd275a115c15280f894db04fc1cc878308564d72150c5cd0541299e24695348c13136c304855c94c310fc8a6460ba2aa14ac305400b887e002a528c0691fa107660ec917e8b2706bc2c94a3d881e18e4a7b93350d7627ec76f4a35811e5644ad447ef8fde03b2005c65f229a002c0f54a1b83f61094508d28b03bd280e20b87c693cb18bc08489e493ff04e49a9435f86be0d6c94d435da3ba0d748eb49fb80ee00dc00549f1a69e0f9c0e947058c6e197c20e933529ee573c8a681eb00ee002a2aac6ed0f921c14099447b8d7a155423d49ed80ba4f124f4d7592091277e0719337038d273e1048ec68937197424d49c18c9e5c7c33a4489807647b424486cd0f952696383807b0991002e00593509333002ca6e49898016483a4c2c00b286925ee005956482ab002c0aa414b8016052a4bac00b2d9125c6005946092d7002c8df4959801651b238ec00b0e3925260058f2e9283002c8b4491f801657222fec00b0bf904ce00581328d4f002c353401f8016007a482d3c30d2a13223efd361169e08145f64739806a120a35bd1fb0712094a351c0f3031e00c43ef46998dd61ce22c2cd19016630d2296c9a713560bbc4d4446b87ce4cd2234c5410bd615f20e1c10503850a6e114829a88cf3f447d681711f810e361c68b0d07562c221c6c3b1076e33420fac00b071a3aba066c00728f902ae3e887d71c75007604a96948033165c91f401384321af401695548017250400986b70be20334234800b08ce00642358ad1153a007488a9589147a02ac50881f5155d11ae3e9846883eb11c404a909c822310f40a683bd022103364a086b7003a11a406691030b0a44540fa90930fa6273a234c0cd14c241ec00989490b0a17bc53a85f108d61a6423486a308ce2a043c58a3d0efe18dc2968f5525f229b49b7446b819a11aa284c8d7117d11ae83d891f003b004c5f186390be25c0c93f4013819a247c06680131d961adc31b909326de25ac33b841d0c6e0064ac489051d49004e35b801d0026002c00c90930a1219dc32e80c502ca11ac4e089592b1224148e49125014e034c84645098c6e4dbc34083ed130a1f22235c46b0a1125960498f209293033488149438f36564c9784941819a247e8818584858f02bc16347958b2e485a348d5fd28a117ce908925705924522293d17325360b2496942c7858e) (ReplayFast.packedGroup 6 0x4411182bd016a285c3ea8a28857b29a43ea8abc8447288c05a8ab68023088c0088017057a03ec0639066857b088c350869b0022087c00b8723018e45148999067052a1cf450689eb2cb22802111c223043e106c39282bc844b006c0048223044a005c20889cf18d65904b5a896b153a029416180fb05da259c759906707f626ac22787ff13c2274c35289a692cf259c773496b98d6104432295571d49259e106820112cd254604889c8927b46740a446a58a622722349d0d721d21d4487544fd85e602d48d84453880e1ef21f2c9e113b21f544f3401b802e18dc27e801a86bb0d241e34215811e02444fa87bf14c503ee4d68972819f023cb4940c38a9a545a033c5672171006e31b86a10d4a005c061801b12d626d40d9865f12a219fc34085350992188c85c85f11279006e06195890292002400d821f0196033c033898902520d741e3909b23460f94047821501263bb2033c6370012004400b83e70f9203ec340865f018a019cb9240fb8442087c3a7874b283241fa067c0c32b12052431b8011002e033c34987c70f861c8c22986810d06197c06280fa88a708841118011002e1d043a782e3018e07b422946938292030c06789892b121a4c11080110d4a005c3bd85f11d521a0c4c280c513425454229c991135a425c84c845320cd26860088017018a0884111874905d60c2a4c4d5890c6e00241118011002e105c4c487c90c3634643a78680819f562406586370d420884008801707ce1f243e389310992033c21f80c506521a0407d868286531d043a782e481f70024008867700d65c92067c3f30022005c063844127ce563432f8ea901f5030eac481490c6e1a6c00480110d4a005c2088c6b1dba59044e789cb0e861d3c06186810d06186c32e93810f16113c06789912e4a26b4033819d0651033e0048011134201ac4f487cd019d272e111821f08220ad416149a1939607cc4d049cf8366273a4e4cacd01624dda4dec4030c6207124d8c2bd0e9e0ad24d6c08f13f926ae50e80b1137926a630a90fa92fb14ec4f24977835a222c44687150ffa0a2cbaf42939df2429c1499095052242624b0c2f108990a8609f82a0929f04d42cd494b8c825a6a4a3c2f11d7925162ec89c88e7f023c0e0428990420a22336c64b0d5514b63eb939c86bf19140e7435d8cda28b452183a9129d0b0e39f89771d8e10dc21a84390d36004400d86a50f1a0b0c50689cb14520bcc1ae958b02c50d76110835d0782279c4d4896085871a9476384350d361e3439f8977086e10e420f82210022006c22d83c102c60d7c296865b128e274c4a28781026e476416182c5168d251e110821f0f02251c4a5813723aa09748ec494784420bbc1228947026e47621afc35f0f0225f24d4c245026e475a4bec2212536477412289ab026e252a1afc9a7128a1e0409b91dc86bb25f41af835d23b50d7e1b1835f252125f695a835f23b91cfe4bb8ec7086a27cc4eb8435086e28541778a590e7e25f40318a528e7f10d4352869b0f1a296410f9273043e294c3ce87cd1dba49b439f926e92fb10d421b8a1505de2964110800914a63b743bc8723149e5614526897d252611c4523497d84be116c21a8779149e10e44d883c10692253c3cd85e312fa10240f8912692ef3b1c21b8435087225dc4d489ad136226ac4f789a692ef3b1c21b843512ee28fc5068a591452279c4f7c221043e0bbc122822924b525de5638ec7086e284c4f7897713d527be509801b1d8e10d4008843902c610dc00b80c3083e1a6c352878d13de27cc4a782f3016207e489b49ef844202c476482f313de251c0fc96109d9345848b983632251284e5098ec7086e004400b843901862b1c21a86930d4a3b244f982f3016244dc8b881f30ef613d44be4ec98d4a3b1c21a869b0f1a284c21b8011002e10e406180b11d920bcc17a89d09d931e048b94a139d8e10dc00880170872030c4f58a13086a10dc50a869b0d4a087c3c687811d9208a44e94ec9a2be49cc06a920492ef10d421b8a1514260c3c20f894b026e0e5c4bb88732aa125de21a8437142a0e5c187840510ce0ccc07f81030f3625da529c7d114a52b3632782012bb12b1e763876d00c60f9c56387c70c7a1f4451f876f15992b1e3b68a390ede5a3c5634ec784460894208804507f534660048011002e06c40518eae939f10e468c45dd8bba273a68cc41127012c263a7868295bb05f47d34ac1958205fc0c18fac958340640be8fb482f305e47da81711f8505e60bf81791f4d2aee0629728954310bc29e4a9d881a0024111821f002e0c2477a974092a3197c008801727ce07ac21f80c6927b24f44a849b5842208144c0493d841624f24b5c96b136a082c4b34a2fa1b23e7a1b4c78506d1286e3b683329393195409c8a1a931706bc32c86d692e725cc049898a8293002400b80a30f7e05224c2c6371d3e14d4391958692d707fc0f98980929b18b436bc4bf28ed19b6336839707262542336c94d073a28ba321c3051391141e0d8841d27010ca6b5a8009044a087c00b834d0f36028c84a909b20ce420c19489ad0162284a229d72d0586285a1f2c9ef128e040c4b940cb953a002400880170196274422983910c86028c1f285071eda26a476380668c872a7406584530722274400482230022005c7ef89f505fe3464283830b135210ec76389850799)))) (q (q (ReplayFast.packedGroup 6 0xcc48e924501be493c07791a901e2068422e806d0e02496402886e50d7245248ae925681e33f8c06f924f2656473c9f580d300524844918838b06b63364131922306120ed46fa40ef9fc6037c44f924e81bf3f8c48e92450066034c0149211004648ec06f945d08ba46a492c86b91132506ca1788090dfd037e3da923081a73f8c011923b01a6493c252891d2489034e06992050d8a04340149211009248c47f180d3240a4cac8e7835b00964fac1438033004648ec25186e324961d149c292570be64524288824b107e243c06f826324460aacb1490ad293e009a06fc0291fc64844918932b239e0d6c1c58cdc81a7012491880292422008c91d801b2446021c92284a30459021e011923b005a00a4908825f1fc6015c37493a5010e520c8e791a924b205cc0778559021d00a67f18505215a00a48a480df01a6492a06fc75101a2488a014c505215a008c91d8f1b237a481435e86eb005246a4400856f2446495c06f924b0e96009c26b94a912264f44a41837524b100a6bb58fe2804700a4929802329da4842011c0230052494c43e924f1fc60a3c9228243009e1b8c2c391cf0dfe0c5491180f10e8e452492b85f300e214440cd8495246222bc1ad8478862b0a3c011802924a621f49278fe30b0e1bfc2e091cf00364814a2e923104c60f92147cfe3123a00a4929426b8d86092601f84848053008c9ec92590f5e48c47f194a7004700a49188023048f1ecc929402980523f8a03ac6cd0ae2121a014d4b100510126a588fe28053493c01187b124a5008e011922300524524024924b28f6034485640498052452401180d92445008e014914900463f8c48e88ab29da1d1ca449245099617cc92b925900921d3401340498e061acc36a960f0e25008e01491492352493c7f1891d006a1d1c922925708c2012436d8511048e51ec93b90ad242201ac01180750436014c8e786ff01de1f9a123d149123a49143a39257249612a436f88a91232091c06990ac848f495c8a4880b0a0a009c2f986d4845b1d44925410da7ea4912014c0f11fc5006e00d923b1fc600a4a12924481e300d49c2401b81e2006c92540f181e245240149245021a52ec92b410d81e245247f1825d0dba043426a90ad005e4d7c1f19252821b00a49228fe300ae12c49e69252803703c48a4802d1fc600a4922825d285204349299257045a225c41888331206242400d94d1239e12cc98e924e845b0a1c148828f004e42b4279948481e300a49228fe300ae0344a7990ac80533f8c078826b0dc6013c12e8029247600b425184a52496493ca589231045a20fc419850f0e96009a116c247062a4c941609149239e0144a86849e805309ac36180f1006a121c2a7825d045a492c254924f093e52c4a44887d239e48c492c91a9005203bc0b9810e845b09ac027825d045903c6135804f04ba3f8c2c8924b01e248ec116ceb728f6009c856822d0b2a20c2078cfe30916097407882490af248c22cac9030b861d1492b426b9fc6494c35186e30b22492c13585948d47494c371825d0956129c7f1924b2476165401a806b29420144418914912060c522cad253215a165425384ad1fc648ec927802f09e201ac53a9667294618fc20c8573266916568568fe30d621b8c12e94af12064f8477291488b230974891914900a2037c856802f27c220c444c9487124248ea124c24923523afc3f488311072493ca0d93d1285e22942c4854f032e17da124c6e3009e1a8c41f88a704921abca1743e3923a4984078d24504ba03c4a58924f0b821bfc67c40f1a39e1af412e8f191e3a48c4078928906b620fc1f193a7106616442ca88a51df63bdca6c8525129926963c995cf015126863d8924e9337000c9e2499180f6139c7934989860a4dfa4c2c63d12ed260620e974492ef1b0435f87c292e70efc3c7496d8ace188a4b3c007000605a2135c26b2c2d13fe15c87e109fd152e2f7819d0a961e2a27ec52b09f90a8621582a0838718bc0e1495982123c421bac02b06e91c16258964e8447193c111449b8bd6126a283c5070e0924f610395f488d318cc2344843882e210a49cc4032ee908c61968230910f196cbab47ff87e22562276c4ed13491a963629672864f101419346a1ac8e24e21b7c43b06dd1a6e2ea95808c8747acb1846078ca6221a1f2c24327dd0106b958040864b10acb0842d1874a535a163c3d106490b0e32895e0857b024c303423588620b42112c43113b9088e1008f2a82473ba409142218d7e08d210fc0d72e45085610a8c6b0c5646bc3eb8ba0842b18a43e88d0081f7202c1af40cb858e49548a382c52269006e02585c324ae520492840178e224672004c01700124e4c49e841d0c8a282a008c393061e5b32004c01b044a002453c821727110026112801b0012087c00b80110292028c11180cb01f60854110853114c61f545554221a132087c84a8221212e42841f287512b89085610f8009002e028c07d9095042a0bf41488a6313023ca4534421593ea1f5450640cb8196089415e821513010af610f80110292006c3eb82228197087c00881490e46190400d822504464ea410f8009002e028c84a8eb501960af41e287fe857b27644b689d113ae27548cd84030c561084187897729dd088e00480170146087c4cd81211472281c0479095045227820a4c41b0c8500460a482250036) (q (ReplayFast.packedGroup 6 0x1eec40a845f08ca118c54889c30cb623ac4608ab30a42136a4ecc631035a1eec40a846508c6171c4f989fd1586270c2f8865b12b618340f889d893fb1eec232846108c6194c3bf94e093e7171c31881ad0d7604d44f989fb8f76194c48949f3902a2b0c2f880f893d710d4b2a489f8c5a136c284855c902b205444f85eb0b8e117c4fa89eb13fa27ec55184b7116623544f9863700c626348fb876d01fe15824fdc9fd13d6205444f85eb0b8e117c4fd84b7116622f4500899529f2021426e8a078e223b72500c45f08c6024431884da93f727ac4fd49fd93d627d444f85eb15062a344fdc62d102a227c2e3845f08ca118c76e80630e221db44cc49eb93ea27ec4f58a8293f727d42978529153d27d631a80df8cba037a4f9c62f102a227c2e3845f08ca275e3f3855a90df1964437483990722a2240ac89714be275c40a49ef912e297c4ebc52914d5205644b881514d5233627795fb0f85205644b89d7136e227c2f789530bd629bc2e395bd148a205432b8a7e902b225c22f846508c2118c466914d015e1454464850711aa2052466c46108c6107c21f8a7f14321e0439988cc93af227c2f7889712a607e444b89d714fd20e6232846108c62294059865907ba20e24f5c5251511278646289d990463b0a356c3630d59275e21988a49173117c230816f0bce22e244fc65d1525225e3e9889713c2082c4d148978fa627bc4ec846115ae175444b923f27a63f6244bc89f0a6a2b5c31a89eb0c32197c4e6889712c617c439189d72691244e2328461122527be32e89eb913e279e31a80de9233246456b49e58d9a0dda4f0d1af113d27763b78560913f227c3e98aac93b31f4c54d40878cba021a4ebd7350f86275601d935893a3258c55f8a5b153656f421e8ad70ca227424e9c8b5096d2746232846108c6175c25b88b1118e237428a938b0b35273e22f8461247e48dc4e5c499278a1a2c00184849393121423448a780c24f0a44fc89f0d061f4c44f89c9217a229a4e4c9cd0a3e07fc4e448a7914e2a6a4e4c9cd157e109445249b58baa179c4ad48418b7a026e3798356801710644208097266a026c00548a7914e268a4d0c003254922e67ec9237134248fa452c0b31149227e22f846508c6171c3e9889f15ae26d44d188b9159e18b44e489cd12f6258c5f18a410ede156c8ce939311b21c44042890e93931f4c45c89b51346227c265865f15ae117c2fb8be326b61e6cad88a4114b61e3c0cf83ab0f064b7245cc7d3136a268c31c889f15ae2a6c2e385f112c625ec1db89cd0cbe14bc10884b71172205cb25960d026a03fc23581ea936b1f4c4538a9a92431b7ca5248a78a5e229a25bc45f08c212da44fc7d30bde258c2f587d30b8e117c230846315362b3c297862d124212dc4d188b3113e46724d6c657156524561ac891493571204b9586cd0f85269e984855c934300d44cdc05700d1266626c85090ab525ee32a87e927fe5cca4bac99b090525c620183a92a023bf244fc711113d2536ad09334929306b444049418c7210644208009266924f63b789e49243117c232862f020a2b1449e491fab46113248cca5b0f1e092a48ac78f0f0a006a489c6df11be166a454c77f11521582487c8c109c12426469855a920727342ca89a2915f18dc34048a98b32237446948a788be118c49c8631184d229623084630cb24ef48aa45a188ca11843bf85a0913f22f426c489d88c2118c29285149133119423087850b41225e32a97330bb220a43f587e890fb100c29e486f88c2118c0598514907353fc4754815930618bc082855c9013117c031876d0ac203fca98880198d626323f4c46508c204e42cd47e78eda018a3d7c66116b91d1e1d6818c8acb102ca1645618ac217ec2b2471d8ab207ba389c18b102a03b2370d6610ef2509a18ec27907d20c7415b89890072007a36fc46308ca220236ac5fb0bf21dfc2cc439f873e0e941cc8b388d8b00dcb53812a8d73197c0aa81ea89df13bcb9546b38e4e434a357c41d2e791a9e13b82f31ae51a8e105863111e919f60908ddc8c83013c9798fec8bfb17f43208ae702122d82320c103020e2ffa2fecbd3167604146ec45f38b862454a544009801227ea2aac0090aa9002e004800a8b2b002451e4591801226622bcc00912f505560048154829700240a5456f801225d22acc00912e109f6004827c8a0b002438e44d58012252224ac009128111ee004891e88f300242fe4133801204ca22ec0090d4d007e004801e8097012c37043e5a9a61f1a1f1c4bf05850dd617b820b15c50d863998360862b05d47df42bf8cbe3682155c6390cf90a3e058906684971e0c00d42479fe641541308ffe84871d348ce422d84520ce2087c3a72e35043604a95991d8503c62468fea81df1e0400d40df8a6a1a02069c5350d05021e2a085eb0b7d01b621f96b8809305ec7ec40298c821f2a011d08f03d5006e7f1801b24a6268401194b12461008e123801b9fc6006c8d494a700da481401492112462097c00d91a901a63f8c2c39403239d006e014921100da481400d922301a6008c91d80492462097c75f87e91062493ca0d80870e8e1d449229257057e492a024c0d300da4814011923b0092493c23d889d10de00a4908806d240a006c911802324761af43a887470e9a492c92b802709a61c0c389406d81a63f8c011923b0d8a) (ReplayFast.packedGroup 6 0x296a25bc0cf0c5e06f422f846508c2166c46f88d513ad0d462e680ce8587033c1a889bb0b9a0b0a1a8c0cf037e172c4e682c3837e16640de80cf08c2118c76f86bb015e04d44928abe837f06f4067845f08ca1eec2898653058606b431784b711a606fc26c85cb13f621ec2ae855b026a1e1407f81090eda1aec4d98351135d136632987bb0dbe237c0de80cf13761aec09a89fb1132173c524954d12ad06fe28986530f76033c161862f035a1b7c41384b7103206f40eb8433037e136416689571e9e58d45249597146513661618513019e18bc0d685cb13f90b0e2898653019e147426c89871326172c34d8987037a118c4b485611dbe238c05787ed0585136626c86350a3a144c2cc81bd019e117c232859523ee03fc2d089bb0b9615744e988d88b4306f426c863523ee03fc28e85130b32033c22f8465035e12dc469855d0b8e172c87c883889b3147426c4561837a033c2328461130e25a42e5894f0d75136628986530f7616640de80cf0a9e117c23284630c6e3b74388972b09b2171c2e590f915063c14a3a44d9837a018c3b68edd0e22194c067845f08ca1184231855b11a6236446e84b71182166c0d784d9026a1aec4df451d8a261584067862d0ca606f423084630b421b544c68595125620244df8a1f11a602f439988c70a391b5663581bc8b4331ac54f4561819e18b42e385cb0d06261c5d18a828a271eec2cc81bd019e205422f8513132e1cdc31c859523ee270c07f85a10c5a2a945d1806315661a0c437876d0b8e232446a85608b4320540de8595138606bc2cc86df119221bc55945138f7616640de80cf102a118423181ad0c5e168436f88c91566145428980af0e5a1ccc510843710d60c1c9da45a1902a26b22ccc599019e18bc31681bd100206f4031876d0822147c2cc86250d06171c2d080cf0c5a205422f846123ee03fc2b088d311ba24c436a8aa48b431664067862f0c5a2ab48d789a28b33147c40a86830b8e16645488a9b0c6e1a0432f869b137516660de8599157e14846358aac8b33147c31b86810cbe191c34185c7019e153c40a85a10bee16643dc81ad13f91ee64b4869b835e27f22ccc1bd019e117c232846123ee103c07f94e90aba234c46e84b70b3206bc3c289b28b4306f440a8ab30a4231ac55241bd819e205444b846508c2118c52f8a730b9606f44a98a7f0f76194c2d089b70cbe553452287850b32237c34d851f057e1a044c1862512911a6e44b8a6b112e29fc40a8a73037a254c2d089b72a9a29140678a5f0b96119423086530f0a16643f589332dae238c3f684630a2a1ccc0578a61143116864f7889714d620545398a7f14be119423180b30d3512de23284630f76194c44241bd819e205444b8a7314be172c0de88e3116a27bc25b41bd902a225c5398a7f0ca6033c52f85cb08ca11843f4859b136e04d409d865f0379033e067889714fe033c2d087b91346205422f88b10d0617c44b1806301f2502c2ba8571139a29040f88103234922c654d881515ae18cc45889630be21754ae1891b0f1e296c4e68abf0f0604fc53394eb23cd22c64588a9b040a22e2458c81502de147c33b88e11162231c102891906b2274455f886f1399238654d881515ae175c28f84b690f7119423089208f73033c56745a1819e168456784f50c7206e44dc867f0d06240c4b18a9b0c8e147c2eb87e913a6238a2d0c0cf09bb205456b40cf902a168447087b9019e2a4456189c309ea26d440a84f512b626e48d781f9139d033e2d087b929f20214067873708be1194230887b151a1dfc2ea859911be22f476e91af0e222a8c558852109b921eea7c89b90d062e8c3418edd1016205422f84610efe56243a79667275a4f1421a878f25f11ee647080cf0b421cdc40a846508c226544c3899712d217543bf859911ce237443d892300c6502c3b6897914da25fcae1893f07621ee437e896e91c3033c2d088150b2a265475480f88b43033c44b8a6f1306225c2d089b7137242f22d0c815112e29cc329846508c2297c2ea877f0b32237c45e845f0b424674ac48a650e2227dc297809309b922960fc88a48e6f2054329865b132e16544e141bd8d3e2912067c89708ca118447089d90ca61dfc0de8a5f14de29942ea859911be1ff42d089b7112e24c4ac48ea928160ff44fb89531462081406745a18ca61194230877f112e297c2ea859911ba248c3f589330c6610cc3e7872d281628c429a87230f861d4c3b686fb0f720ebc4ed41bd837a27643bf865311c2119423085a10baa16643f5893318d626fc21987cf2c82287c3998a9e8b4323846358a8289f310cc0dfc1f11d2506f64ec877f11c206b440a86bb026a168480080f908721aec22f8737003606fc0de85f103262a8c84591b909f23b724ecc81511c22a9440a889718d629ca475c4352cad23860d6863113b22384475840d13f2280440a81ad0c62276447088eb081a27e456186330cbe27cc33f4a01902a2a4431881ad0f76119423084631386196c4408ab31192148428a8513015e02f439684e3144127e64ec881513fa16842ea85d9026a255c35d82cd122a53a452448eb902a281447589f893b3205444b8a5f14e623ae2ea89fc91c3276480088ea8b431eec23284630ca623842d048eb812a18c40d687bb08ca118c475865313fa18342ea8823059a3b0a475c631035a))) (q (ReplayFast.packedGroup 6 0x555a1f0c4bf169602f4399935681f3197c21c841101f21a4454943dd8c6a14d4138436b8f36044c9c995cf03ba02640a5432ba8a647c20d3c78f01dd03ee20d87bf09025cac36687c4819f1b342404017834e31ac06787d1155a005c07d95bf0c7a0dac1954017819e083400b40fb802e033c315845f08c61c4439280fa8657033c3e881a718d61cd4adf876d0c7a0f7456783092eee0cac22d83f114820d1c9a0436b86d6033a1eec017019e18ac22f8465155a2b3c507855b2ada3b0a1b5c5db0fa22b3a0d3c3dd019d03ee50780951d86243c40f40cf819e03ec53d87d315b503ee067801701f618c46358aa681f7033c56d87bb002e06b4232846306d6221444186df103224dc43c88df01f625741f08ad308c207cc4e38439157208fc5048409011e072407f95bb1476122452a842d0f0a5b5c187889910f61cb439987a5026a171c5128275034e0c1c17183912afd122621c83bf2b4a0534a74845b03460fa418380510d6e3a32230c0cf08c6119456d87bb002e06b41b588851032552c5048461047e271a230c46308ca033c56d87bb002e06b41b588851032048451d8407038e02142298aa72a962824306882f09221acc51243e1819e118c2328adb0f76005c0d6836b110a206407d895d0c1a20bc76a89c703e6122207dc017019e081407d436b819e0f8456d432b802e119449e427d84fa188c38387c8853f040c1d8936c81f73bf426e4017819e0a7c56d829f019e267400b80fb138e107419581d112ba176425b8ad28657033c14f899d25e2467436380fb138e005c2e38ac90bc617344ae8ad305d256f43bd96770ec651c207dc0cf053e0cac4ae899d002e467454a85d50bbe2b4c5648cf7023a03ea195c29f019e1364067829f18d62a9c067829f0866136a14fc36b0fa213ac2308016837f10740df829f06560d7a2aec099013a007a28ec6c10d7e2602289c1d107ce55ba275c0170fa256ac2f2896289c300eca2644618bb62b3a1a8c077034a57fc017801e83ab19842a0863f036207a44f894d5092906fe01f93d92b0a260200bc0170fa2075200bc1d5037e005c0678ad308c213844ae835114f607fc4e3958d272601dc5654351819e06fc0ea801715a6118406784e112ba3b544e3865b035e13d43dd879b01fe31ac1a844e1819e13841088a7a89c3033c1ea81f9138d0d46067845f08ca118c5648351134d11860678ad308c213844ae83b109b913863228461019e13849b18a3a89c3033c1d789e288c3033c23084d98fa629ea244cd871571118606781b108be103c26c895d09ea19143cd939308c248dc8f6919c88c3117c230819f244e48942d185a909ee122226ec1211475136606784d9138e10cc6358aa709b72ae429288a489b3033c25bc7d307aa29ea1f0c65715710cae8f6898083ab033c56d81d5037e1f5c195863f08be29fc97883d509ea31ac4e6896303fa47dc4dc88ad246d0cae3eb81d5037e117c232846314fe2b3c97883d50c4e1db44e6832b0ab606bc32788d3110a19140d8845f08c24e4c3cd8f131e123c342b9949309d624a21eac661219210e49c9879b001207aa195c32b0426258a195ced5040227320eacad7002f005c0dfc0cf06d6267200bc1bf235e0f5400b95ab06a1005e0678aa708ca118400b88c711ba2ae4328889d0b3602bc05980b5026a271c1958a24802f191422f84631176234c1f081d5002d0f86067845f08ca03fc08e855d15910f560df91af07aa1e6c324845f08ca118407f811d06a22a8c2ae88d311aa237447d859b026a136433a8217040229944df96d90d5e398a1eac1bf0c92117c232846108c614c4314879b01fe047408d9393010a136c25b88bb117e230451b88dd10d20f541f0970925e21db43d0833283ab033c042809303aa106450444d98a562a7a1a8c0cf06a22b243168aa686a3189c3148aa2802f005c27041dd887e15640f341bf837e258c06787d112b906fe1a8836b037e0d440ee83dd8fae13620eec13502720f7421c81e703d6183c9cf807712d506fe1a8864908ca11842cd88e7102e07741b581bf07ba5c2c1c8879b01fe06221eec7d1139906fe0df835106d6084c1ee44d98fa229fa1eec45f0f360f749788a6f137215ec91b43dd88c21194324859b11ce205c3cd80ff030e573c8ce92f1083a117c22391af289a3c24782921512261d3c334923486d71f444d141dd88c21194324859b11ce205c41781af12f607f40ef83dd1226189431481dd1002260a0eec1fd03be107c0ee81fd016629ac8fb840f01fe5bfc0c34351837e033c4ce8ac915b61dfc3cd841d0c7e117c23089b925e21f243b8857b08f64bd43799302837f033c0df836b133a0d44329854f08be11942308645083a56c499a939301fe47b4014876d11510d46067836b133a117c230835125ea40a402b841d2c890d462c4854f06a10dae3e881be86a3033c2fa41bf837e268a161c24506d506fe22f84650c8a10740df8627129a2364460919d0e220b0c8d78aac8587117c23196d309c106fe0678ada837b041c4ee40cf902a06fc56b8351058606fc2cc81bd019e11842318a9b1346240c2078abf01663cb44928a5b027253a44b144b788be1194231889e86a306fc06783510b962a6a161c2c306a306fc26e42c3837e0b0c32a8351096e136409c896289b306f40df82c306a2195425b813f2b86) (q (ReplayFast.packedGroup 6 0x198429f45b9ab7a0ba41e245618236068c7f8834c8a7f06cc3229393233a4bc42768729282914362868519842e083428ac7d117f1143676a84dd841a084c1b8c7d115e10d0600984110e4a2aa41a0898922960a8c0a443418f7e0d0400b83710fa239d46548db91a1a0bd443c43718fa2307a1a0c23f0025005e00984110362191400b837109ea4d8c9cf879b010a03fcadf92f129d21c441a086c701ea56cc3bd87612c8231acaab82a90d5e136c12a83fb09ba1a6c28685150336067c22789070f3e45ca28ac45b0e9e1d34341819d1f1204644f4450d80260dc4b2080170c8a4d8c9cf879b082253a4adf92f10d8e13d43bd876118d6555c0d880f505520fec34d869d2b661cf420f84db0d5e006c48187cd228d137626d850d09ba08046f78d691c4255ac685450d985e31bc621956b18c513762cc801b09ba0774404822310010dc600b86450362004c208939f0f365904635955715961abcadf92f100f21c7c1a5850d086a4f8c22c845728d6539c3a7874d28b2042c34185150ab60dc228aceff267630bc0588cc88a1b191400995570f364bc41a58017273e31acb338acb00f256fc35796410362104407a83fb09b651ac129869b0a1a3e443c7874f089e1d344f48f8909ba07e4588450d8026590434d8f8a89f710d419d83c886e32df40fc8ca6834f042c9f184d505c5064e0078003025d020e56680b12a1101365bb8e8116f9005e3228013273e47dc21c81b1082231acaab8acb0d5e599c22b80791cc60fec1b893da8027005c041801311062fd40f98c7c8027020c00b88b90f364e4c04281a7159646bc8ce92f100e601dc03c87110696004c0ff82111886326c6498aff05fa2f8cad58c63194218b47b288c510aa0a6c6174013a33a1c6c38f8711083a4bc4ae791af289a4e4c04281b10c6e31f471f8e37035e07e429280b30cb212fc5ab8be32b5639143168f6511764d1c46385190a2a1b6cad9877b1c9a1434099875f07ca1eec443872f087651dc02688970a7e460c009915e8107005c45c86370cbe069c0c980832a9a2a4c3408ea90a6a02a43f488cd09f6082c46f44fb8f1e38dc7168e45112e11c487e4193a726064c04cc0991595064e0c988b8834f562445c40838106082c1088aec81072fd41028b5680eb597c6c340179172005c31b87230f8614d434186810c324d2427d803b00e9005e45c9589034e020c2b085b905fa005c6ac8bbd188621f46af45b998fa38fc05985b88ac3020c45c9589034e1fa44878e3718fa239c71f4083834e22e4ac480830ac2553444c4561ab122444ac487e90c6e38dc6a18bf51c7e2d5c20486311d86207c40e88c110d23d9438882910f861f243b684171b9e040c1d88338810722e432f9589034e1fa4054863701061584aa68ea921321a043c7874f008e006c3e490a903ba0ff420b87cd0fc51586ac48637113e158433d47e3983e37c44708e828ac324643f485f711be502c49c88dd0fc6207c75e87fb084e158244fd5890c6e147c490889f123124863f480a9082e502c3e485f70e9e1d2c86f87b121c1227e3f4889f1272232640f87fb01d9227e44f8bdb15da307c60083a9084e57c4b6247e39ad62ef45908d27084e2322041ce371a862fd471f80830c6214943f188f48b7338dc6a18bf518fa16e472649198fa639d2489d10f0f9a4442041c0831c6e350c5fa8d951c7e18c49df41a7917256240d38193121e244617e87d31ad5243e00b87d3120739d473e8ca91ad6024c2928f448327562485e84890f361abc0c993e68ac339d4b628e64834f22e4ac48e371a86024c71f81a718fa239c2b08cec91cf1f7472648e397461a0a38bc3a902061c5a470c3ab1d325bec3fe83d92bd9069e7268507087a069a46fc7d3183d23761db83ab167d236621f8506919318c44b845398a7251da45cc8b91c961f4c74348bfa7f21242190c3fb06424bc245cc7d7115122d648882e491635adc49c48a98fa23932452c3870292106c391898900721684977489f88060ffc5ed489da8c6468a44cc78f0036077417e88979c9a1e046fe456185fe0bec6a140838ac2020a441c20b03fe2e5a41cc30f07325bea0eec8391ad5052e100820d172d051e40482f50233337c3c08d0c8107346c17b8d42804710fc13c84190232008c0ee85590296020c9a74023828e044c011487b880e071a43cc2010a622542437ca7528751cde122919e834f069c6fe411988320462344c7370d1120e63c08d34902f2f9c60f469b8d36315c05a8c9a902b5764a6195a8901336e43c0837289bb137465448019cea1e0470747e98fd2024c0488bbc8fd335640478c0a8fc702bc53047dd8a4a02cc2d447b980e23e2200bc427084a32a2005c6390015004e00b80128003005c0004689802e1a223d2c0170fb91cde00b87e28e0f1e0470b46df8832119236ad55d1cc91ade13b82f305391ace5a58e3e8b4310fc0d98727082609e41828f351d764d2c04f85a08d3702c40598dac8d235874a7180e48b534ddcb0e45a189aa4d9c540459b861e55822ccce210f1e59ec00d457b8a6219d22b0c2fd197d156e100821315fd13ae058842f05ea3a5226ec78118dd136e26d8d1b05f6332226dc2f305ea32e226cc3172d9d12deadc825300be398a244c65f12862a4a232c63929ee4cd401b8463887a1ae403b914c88c3141418e445f8c8a) (ReplayFast.packedGroup 6 0x284e3eb8cf0929b0f344a68fd128d6426a507c7d10fae351a506d6410429282e0969082941310eca164a0581262ec2500c28105c527f631e89a693f71f443eb8c8088eb11d45fc49f98fae390a4fbc7d717f1274e1c6894d875a5192488c72522a107f610481fd17351b2e77e8ec31a55069e13c80450d96069a26ec79b081e06c421a8565129a5aea263c7d11669085610a8911098e0f5426e49cd841a2bc2263c215139a1f4426349cd84260852263c2011605085610a89190c52131a48cc7d11b55131e10a89110a1a1f4459a89cd1a3e14c4049891917a2467438884c71e62333248cc0930a6210447618965103e1ff46da88c111f618f435587c90c0a551210ac9190c5224444e983d50cd217e43e88b6d192e13ac10a49d38c5218ac4e7c7d1181d26be3e88d5c92cb14c40488923820a25c40e186050c06207c40e88c111ae137c4e9855e92331f4428689651aba2444491872904ee0bcc4a48c9707aa303caa589af103a1ff438888d711f656fc39a86750c7a1db43018e731232157a4b2c7d1122227dc11189f912ca2c0c1ea8af092cb24443e889f7044627ec1ea89cf12ca327a4fdc9110fa227e44fb85e5182e2596298864b12c927e64fb82f304ee13f44d787112b7e1cd431e876d16ea14c476187fd11f61cbc33a8603103a235c73d81051e4927de2868b250a1a14c42f28949188e0f545e08a8b13ee27e40748d6293f30bd465e49f78fee131c3fe8711038656fc31e8d66874b04dc1d28a1093a71c444e949f39d860254ac849ef8c9619d24f1c5232a052776204912693b72b844ecc6a715d5275e12290c487c32c7c1f08af28ecb1044330843903661504a05863d0f921f1c311871b099201fc04095cb0ec9274e3b6873493a3024cb9749cf8bca2c0a4e6c5e51669256e4ad84c8938f0ec479949c38122024c5d649bf96ea2cd45a58b0292b71c341fd41bd8bc206f24a7c03f12b5252610089488107080404144eb83f213aa351c2fd0d451b8620b86e086eb08441ba46218c423e42371cac1129d0a7e203829e8c831b8c3204565886a159235cc43d0d7124562c48914809305dc0244369885a0da2490c425124126ee0ff95f88fc7106c3f143418a1a0d024dbc05111e526d62e9938686d304ec1b449b3887e2a0229ec1f30a79182e100860a935f102451a49ad8c56445a4d3c41b0e4a1f2a488c7d712221f4471d401d825a0072488c9110d13148c14144759d86351a0dec471037911ce23a84730d11251e2118af116da251c59249118fae24424cbcb171d862b8a4b2c67511fe1fec04982f301d1244605582831346192c314853f12221794355491191f622f447c88c7132e24448ce94c70e2225946a34997932e02aa4d1c7d11b31265e29f89970a1a0a0c28a864b0c52179433a88fb0ffa3b0c3e88d46932f1f5c4cb499d8fa232024cbc50d04262d44595899596322d4c3538b5a8f8b1e045a244c78c521fdc3fd88bd11fe137c3028674868f5d2c6cc42838fa2390a120c4c7050500f6120803d00720d7a0b5c6452b9e05ac0e941f584f207d2153c2a7068e1f124c9d3732dcd26363db8ea7056d143648895370a19261e3e88bd093070954abb86eb0ea914363df8911081a1434332898308b210e4064887d0a6e44fc3e8893e93070c24488497f8d1a1c02230c7d10e5d07d6126846103ea0fea230c31f049e11824bdce731bda114c60e4979816a30b24b8c62b261925be3e88d0892d7150488f46bf8d7e59b24b4c60f2931258e962908725c92576347938e92b74a049ec87ca92af014c02b8b5c92a72f7c6f2809117be070c5a149519bca1e046e0493f92a202c449f4951993e02d462d42d79f3642147cb42d385a60aea12fc2d704be099c8f7425fa3fa097c90645919b3a10e433081b303d6164403f85aa929f3ea47e881811fb10e8613c83a100d600ccaf3494d836a4f224a4c64f104a2b32132cf7f04ca3dc2365c2bb0d960ad249fc0b31b6124463df850d127e1f5c3928a5d2816467431280ab0a621f445fc8e491c86176c325867511f223ec3fe88bd122124fe20d8725155224fc13c8305056124fe3eb8725233a1434055893f0fa22fe46e98d991c8632042038aa0927f1c94286919d14ba18f4ade87d117f239246e988391c0124de2599026926717945ad492589aa08ca487c5db1c9122d64888e428827104c4878c78882702cc05a8c4c84670c1413c84131d760adcabe875514ea08cc45a404189021b3402049238bca2db2490c427084231ca48cce73020a2db2488c62b035a192c3de8091097e563c1eb8e890159243e0588d909083526c15c44ff829e1984420947080db09e4036409f813e13fa481c1b52565239e94f835b25c9237e20c933491bb1c2c45dc07f099105860b0839f873e22ea0b0c39f11b905660b08159003d23761db83ab166d22ee5a283b11b7922e61d28cd6913f18449684899862e0e3a443c7890f0e3b82441d0430e0a409a394c52b0e511c7621f871c90fb14cc29585311ca12156a4894bb2721200600a85492a2d1f8e39289888e5f176c2f28b7a8ac3189c2b047298a6239ba36dc661087e4d3c0f581570ab116e63138629192115863148e728a1b143454b820d0402144e3e88b9a8a1b144c1ea850c8a27144c10b82130a7f1f445ad4513ab1a55bc1f7814f0a1a10642dc85610a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf622a8b190fba2b94761881f0ff62c3415e8b4e8fbb115458c809316b6236457b87dd16a5115622a87d30c6e024c17e894705fa100446c8b03084a1d0c226888b268e26ec5ba49718ee611ea4a3caf11d86207c4288401162a1d0c75e83db21da25bc388822912e122a6454849891635cac450875c8e2711ec3e4410d85320434178cb510fa62db2086c713132a0bc445882f10c6e1f4c5788947021a0eac3888971a7522d0a178c2f10cbe254e31c81b1091342f42448acb27261abc03d85ab03d10bc61788b2515e6124441587ed298e2c7a178c27705e2254c5818d7315f9254e049919d0e224d544259347092226fa458c6e1163e2b8417b88b0917f58d41d3950088ab1f4c592429992c25904599896105320c242068b6b08be555c513872515de2aa43128b790eda22fc21c8455072204840488b41025a21ec2038109103a21a419c822716260ae417a8a7511e63eaa45fcb010612254c5a09343170222fc5a64953944e2de422f8aef2c6a254c40c429992c259044b88b23166609dc14c8b0105e625842028b6b162608a44b7833115dd0a665918b6b053225c60908b40917f1e04bbd8b7285332ccc202827717022c4c177822912de2bbc8ce8711117e0a624b7c095252e3b0a4b2c6a716e525865ac87d31701254e9a38b4b16e5248e3168ad4922303e42c8c5910cfd0ac620d87cb2cc20ac247fc33f056123f61e68a09079522a64f686ee8fe72a14b9f46ef8dde52441724743876a2c521c6c38d075e5192389cb2b0fa62cd2370c09301222b82365c7d71c6d17962f28efc8cd317ec3f94561ae8e599c0b242a7854e2f540838c08854f040c0828de0824b084c35186cb0e861a8c3e886cb054e158420e84c51cea174c2fd85f90c4a325c09c821d1c261b846f2866901560ec43e387c914ba1dd43b88d5d1a02049411482fb09d601bc3898dab0e9e02148a5926b29ce0d7a10ec42b0f060872153c2130d461b2c3a186a301561f443518c970d96107432287c9098a39d40d88665054e3794a058e730bea0a8470993430aca0eec183874d054a24640589178854f1f4435186cb098a39d464b81390c8a29746ae841d0f8e1db42e98649080a0ec41538d008e8702ac198c45f06611b2e10986cb0d461d0c05585d30d4613144e787d111521e3c1258e129153502c7399343061234044d783b913b91d0e36586a30e851d9638886b68e87174c4e787d11bca3c7c081881d1026550c680472f811e34ba394c7d1192d1b2e26286a30fa239d2355c3a907fe1132351c7d703f91a26200842312c119b61d48f328bcb040c7f2416182c20f1c8e145dd8452148e1778e9686370bbca9e42038a4619d20fec1fd098a080c18d8331042656dc50785e5233a1c4431485dc8c9b36641a38b2c8bbb14c4049867511f622f479082828663107432281b108725c2c99986af1d4a4e4c1e48e6300f2536a18dc21303fa080c3e884c5002e174c29886292eb619d447f87fb11fa204c35188f9268e30cc78b8d04854f08a43948675138223ec1ec83308407084c26281fd0fa20a9c2e986490c522a2c18d85dd0ba6192431482030cd90c6e32485d30c520c6c2eecbc10a621aaa18dc5d30c9218a436587fd11f61ca433a42a78c5222a46b58c1f012a3b0c2f2881f0ffa14c44b288c111f63a0c33a863d0c0a5514adf420984524252101c7fd11f615ea04bc305087a10640d98279012d07f60fe8725233a080c104823f0a29080e0fe834114ba18f4554876d0e4a467410187d117f2392408286891369080e262866514ba18f42fa8b7715521db4392919d083606cc31483090872116c3e882032686244415382790572260c18d92cd175625944b742038c5214c4324867511f61ff44bd864d12a507f652e863d0e4a4674262866516ee17d41a081fd040627ec09c91cb019a50243e88bf90bba39220feca5d0c7a131433285f516ee1c948ce86290fa207f43978b9b12ca3292397c725233a07f42628139047a059c8e543cf879e1ef2370c317024e1b847b3472184fe28220fac3df065d025e04b93e30e42141426a962e812f0c1413c843d083206c44c482b7012e07d41fd82e101820c72351cf31188e0ee409c818a8cdb3b0c0e1940b1acd193608389b48c971d0c8ce460bab9e182a291c5231c7d182ea1c879a898b085450680aa88eb1f445b642158a6208545068a19142a085610984c5042a182c32587d10126198421f862908ea467438889f91e4222f447d85e50cd911d623a89f7269e02bc351464b898a143450744c5842614343058215060e5b0426287d115161d94314872f0c9a305c32586ab8d5623fc3fd8f31175519363148ec312461ff473d88fb13dd13163058215060e5b0428687d11ac62f04545864b12e21d946b34475850e18a432684c508e924ce46e8a01099108b61d8840504591936325864d1c851d9633081b30c7a1d94adf871b1001182e499860b141a1f5c57b46c98d921b3439a460b9266285c2868b25012628345ad842505fa182c5ba4a198fae2d6a50bc933142b08543ea96410a7d090620e86451d4a09fc9c99747036210ec9c18a0927c6093cb5d92f108f6090423c4a1385f60a6a499c213126628344fd494d8fa2311a499ca0d129913163fe8933098925362868a0f012614c432786290fa2284c798894d0ff6502c47f872f0ce9) (ReplayFast.packedGroup 6 0x1f4469549fb8fa237a24f7c7d117bd276e4ed89ef081e5c2c498879b0d5e064473149ef8a66278e3eb89b493bb02440478d2493b714cc3eb89b518d604944dfc7d1168526d63e88dd2866331ac19848b580fa007a44bc77f112d14ce29987d716be26d4315820d0fa226fc28683412b6e17443df974301563924298867511f223ec3fe88bd116926fe4da8a0f09fa0a0a473c8e723c526d65af82e90a29265ea638bf08a6714cc404899706e210e49994997881624c409248098fae105c2e946658f06386a2e9c931024a14fa299c7d70a662114a0587d109fa083409284c50c5606b43328b6d16fe2d6c5bd8b25097e174c184852b162a17d447c82f51e861b82299c8450fa204945ba43d38a660f4a2e9c5d30b922dea1b9c78f00360dcc3c18808932b17442ed8c18932707743c18d389313278c761452b8a5627ba4bdc4050c6225bc1ef957a83f707ec2264961875e453a49bc93712c124061f48900926f25ec49b904292f712bc25a902a92cb410c82084ad20652586950904092b3257c1664327988a0c9c6324315a0160c547d549538c6255ea026c16f0099251e001812891970c3c46549458c7a2972158c63d05612446219877f13fd15e62bc879a8c0f101413b860691b715c44b447598c7a1f0c3ac87750ee21352334c6ef278517962ef8e2e830f040c0c386690bc9166666a830f19c10eae6dd8e25048a343a125c59907561e3c1258e248cd319a440743ab8f1e594400d432f8ede0424b1a93992b6901362ec804c838b1084200844d111a06b4081830f03890c9e1148c308517256446d837e838b219c3fe81c503820cbc19985ff052a0a2c193416b875605aa472c3b71289232e1d493710d550f461e894c0917f53d41c7485f883a514a01ecc89007916762ce93ff2e091fae27f958c8f8b56cc40646078e66181a2cfc22919c1164621e90608acb100c45f42c38f060e8c09f859d11ca0b0a1bfc4072d090b5ea92956d12b1047e3168f3c822b045408f801e853314ec2e6893c82d70ed466a410d821a0a640b5837f05ae142676f865d2c8218dc2c8437f85ae19741bf8afb03e61424574437f8aca0dfcb2095890f89159616b865d0a1318e4a7c9531216a1a04270c0372b123b7403197470e9e233c22d42d781f214242708b6715f607cc05982d715d1138607c84e12c8256243e2859e89c35624a7c85092cce165420794f91dba018c4dc87dd05ae138434180d50e9623cc16693c52e9d0b5e49585950192103ca7c95891dba018c4dc966709c21a0c3a588f3059a4f1416b45098a12159457481f301f22bea2b2c5090aca2db2284c5090b3e5904ac480f90f8b1f140f9897a8f8b276c571436f897e1ccc1b7459f81f20dfa284c0170a1215962ca892b0192005ca7c95891dba5d1c15496bb09ba0cec3c7845b0efe51ac3a789e88a1354c407f94f9010a2dec5ba862d1dba018c388876d1eca14249b543e388b610d41e4437f95e207cc581436f8c5a09063dd877f0a7654e43e7416b853204341b7958904822d6c58c816b091202a4ade8b51012619743e286371526547c3408b53169e2d5446686a708e243f459585b11a9505ae120944315ee19745a980b30c722a4c20e95cf27261e6c8ce92f10d5e05ac34097470e960d2c467964316190906ac48b511632024c5ad80130ca618dc5a986a71656090432f8489087e298454986810152011c0f580af0b8e2d3c4748135091a0f8c88288cb0f9a1fac2cf424196b62d4458c86a716561494009944315ee06c420e9393233a2b2c35780b32e8e599c03c877f02ca0dfc8c891310e8204fc1208b4486ff15543c7837f155d0dbe14c836f0219122632f958912a50dbe1b787d30cbe06cc2b286372b1212221b7c7d306dd2166316936a8dc319446df456584162bc21b7c1ff16050ab60ff8b5a85332584156843916d659045999777053108d6a63885f04690ab64b0810d0d0a2dacb20845f16660a6659189651701043614c958902190786184804504f210dc20681a710de0dba086c10d053259040f08b1d165e09dc17982ad15d22db42b28859059e2d9a2b2c409011e2134503829c855b16545b38afb06c22db20f0c1e1128e0ab42b28af30cbe3b7c31b89108acb0ab42b284110c6e3b743708af51dbe1aec138874f13251b8676e8711073627622b2cedd0e2215941cd83e115e9159656f83e1ab7a03e2156c1d70cb60f841568565132e20649a389888acb196c3708994855b196c0eb83e10cb61b8476e8711132a265c5718b07103e102415682fb10a227cc14d82750aca2c9a4cac0b105e65424aec494783c216544a3897b95e62bd43538afc928f53e431c840f1d4a01e4ba385952ae254c40f0865b128e0f8420781b1233a4bc41a580f512f60fea1f0cb17163e14941f0497b810a25ec59880b30a4a1a424bdd6670d4e3cbc22788f30e9a51a45874947a9f254c401b840f086a552422c83bb025e1f768ce89b9161107864bd81d70fba53e45ba893f010a251c5928b350a4a196420f82f303c126265989407165125ee3ee85951605251e0eb94f9081e2dd449f808508b22cd4292865905da4a3a3eecedd164a2cd457887110737102413b82f313e50af617f82bc85e31bf47bf410d8532562408642bd87361132086c299021a0af4178445587d609fc75242bd88aa2c6415e82fb1619)) (q (ReplayFast.packedGroup 6 0x24c14e832b90a622dc7b2828285f3020c50782ef09fa0a0e4fc87d505050bbe28a87d513ed0b26291881e84131f5c50a408381060824513845f15520d043b6898712fa133a104cc6b0106246429882c90646082442f919d08220bbc17d82291d960caa104c083059231ac48c89c30152104419196d504120bba164c7d11a3d020e6358083144e555c22f8aa90c4a1db41a086490a1a08fc164853105f2114c4ca89490a250be640c87fd268e23ec56697390ce90b264e7897d0fa239ca12ac2f505e6308a041cc6b024a0b2404184c506620be426385310c52088c94a894881070b248ce871f25e219140d8841106465b5463584f515961e6c9c986af29d21decad9807904aa0f94041845b0196066c3a08ec4810710e49c9808505da090c227825f0106287a164cc6b024a0b241b8840705f2114c04887d1103e2c542ee8b2485f3049423a42c998d602a420883232daa21e4164937305f2264c5108a1f05ea42c217ccacd0b36209c17a82f30ffa0be42298cb4859331ac20883232daa21e405482ed0b3628f476a878f096e006c164862b93b6205a164c2ed0c56193c298809110f6428484b82c90e9242a2327c62b135e101c0d682772a96023c40c8eb5212a54ac1148cda8b372b34327882905f2273c43a85310c52088c4a48bb10f3e166a51ec0a91326288484a4879877e4804a2882ed10f2193c4e7822314771f445e048798152264c5108a1f075e42ca327c8790c9d28e68c8912d0b2e461243dd33910f528de2158a35880e14f2519c5d112911cbe8b9874f23211ace39786b294630c149c8459b872a166a516c3ff074e295a4c4c3ff2c7d208ea339507039d19b6ad9948285f31f445d542ef8fa233320e3ca21015a0bbc4a640ad8fa231ca04ac4090c5202540e3881f1182208c0d680ac821f0be4087822907b619b2056c989015a3a3a2f6c4050bd92626315898892fb17244be4a2987d25d72512c8671435061e1d8818694471f446334a218fa2311c1148c32943f1f446194a1da1fe06ec8dd4a19970a08a45c142ef85de091492d453f8fae14fa50bc77f0f06380250ac7d119e128363e88e48929f1eeca5c455188e20b320a7c14f178102b62a880ac8b0318f42c0894f0af90d161a2934086d70c3c1b544d9877a1362412c3bd1049281e0bc8fa892df10ec66041fb884a07ea47fc3f511fd19b6204896e840f081c3364347ae920d1a502c1f91e2d11862308e5e842b162410a406d836601b2500c2a11af50876191821c82970c8c0a5412582de0492470c40311c123b620d96aa900306d4400431d860a0c7246ac2291989218eb2082a08d9331ac36484808d6728145f2463b8d6606aa304c3af04520bec76845ed84ee0bbc23c41f583ea0a5a2b7c8bd11aa182227fc0b31cdd133646b84cd11d9130e1f3969688f30c3c1ca8862829f2f7c1148baa805317b42a08661029e16f4a4786f303664eec26184790c7613fc1b693fd07ce00a21b5c395289d0c861b5843f03661e6c322856f083a044c752827f064127ceb1a8e991a5527ae3e98bc093b71dfc3c18bea936756f4009428b861e0e64145470f8fa238c21a9c7ff0e1d068e0d1880d136600cc1a949cd842627324e8c74f2339270617f82fd196d268e17f82fd1739264e4e89121187922063e88ca4904b0c5c0a887210229205602c96008e4306dc390472f81221cba404c43b049a22623f9d4212de91a8e3bf8ce28ce3281c4d6466bae7e1fcc8428f848bf7414c7e185972069176e21f944103cd174e0b98fa883ef0c8c0fb84170fae59042e9428185020b9a2adc77f13250876150853303ee084c33986710cd6252426341f782960a84299880903ee131ca058c6b0816156c4f5858916ee1924566821d1049156e3e8853116d908762c48b770bf618a410e8b48898f1f445814203881227ca0fecee300c907de4ed8808829714cc10a81f70ab60ba40a541f7868208540fb82a10a6607f41748c6b2eb6080caec88270ffa131cad487d11ad5131e5de82231815080e3e88ca883fb08540fb82a10a6631ac0fe81250406088c59042158d460a84299821528161f4428686290446359c29885db129108563e884cb042a0ba428684c68d471a8c10088810d4607dc1508c6b0a1a0ba4327c9cf0fa2193c40a8d5c91eb0bcc47a488183ee31ac26246cb85e6517a351c1f70a661a8a263cc47098e2e6a359c00903511a8e6358728898f13f464f42038d462bfa0fec12516d107de3eb86cb0c52131c42282a10a6631f432781fd05d2502c5fa971903ee1acc9a388f9040507f60fe8b568d97131c42286ca898f131c42282a1015614341118a0e898f1f5c299899c854328342638533136a0a841748201041a2e1a150c6270542502c2ed84cf8fa236d2150c2e9281631ac48c84cf0c9e1f445e885310cea23ec3fe8ec31a3e08f41a08d8b085604fc15089c10a62369a313c7d118b5133e315862717990f5e3fe84d7099e071c1eb8880843b04fc10e44c79346131c4ed8b269347131c3eb8d70898f131c4d149db98d604924d1c8450fae2802299c5330fae276c4d18a0d8fa235f24d1cb5f134522d6b5988b4940f4e8cad44a0196561a8c6c749db8a66276c263cc6b024a131a4edc533136b1f5c4d1453393b614cc3eb823f136927ee3bf87831b89276e29989db13de27fc27e89fa93ff) (q (ReplayFast.packedGroup 6 0x264185852684ab01cc100c03d064606c4322841d2b564e4c8d78a5d15964bc48ce808500f256cc388847b07ca10e41008e40827b00f409e414b807a02cc0588dae813300f4b3e407384aa02640399589029607fc3e98c5a8297032422187d3127e0d1c0a54255813201cc0fbc03d281d047e17b842303fe47d47b04099813201cc8d795892b564e4c8ce80850e220bdc06484430fa624fc0a581ff192e327c6238ca5097e149408f935482970c2c89b409980e600f404c8a97235e311464a92f1233a024c3b6871126aa213c46b814a83c718b47b2414b807a56ac3cd81f71945026617b842307fe07fc7b09347111659fa039c09900e613d420783230b12191463593930f36573cad8845f010a03fc089919d29d208e49fb96670e2205b40a58255189630940f18c3484ab16243c78255050604fc3c2820d23aa02cc46a42839b0a36046c182178166085a12ac585041a3442111c03d199634746c481e385f655aa0a5c79b081e53a49c9919d18d6117cb3381130b1205b438880ff010a13d40f182550296101413b829d1096213c42b88d7059e323c4918c98829730fc61b814b1845078e20794e90b121e3c3cd92f101ea06c49c9919d05520fec20f87110c8a31ac22f93f701fe021427a81af016208340f1840505e609dc14e884b109e215c46b82cf1c1a248c70a420d827e1e1489841e38ca634bc698836f1a6504f62cf8d3680e746bc04c95ab27261e6cad8808501fe01ccac486af25e2467409e8c77189a30e43538c78827b1c443dd841303c60c8c2c495b3101a04f20f1cd8f1b26364429d862d0a4a262a09ec13d1c6634f43bf82f304ee089209ec13d1a821a9c71e413d835e194c3dd853b0c5a164c69f877f15aa0bcc8c184cd0e5d01ce01e879b01fe4e4c04286450ca61eec53b8c7f1c72365c72381af086602c429d862d25e246745658a5d0eda1c440398d45080a0bcc13b94b9053a0c4c188884b109e4d1c42b888511ae078c36584c10ac604f4398847281330834635803d041a1074727809929ed0856058859c841b083420794e909ea46749c9879b2b621c4404280ff08be1abc10a82231c3e32946da830f073256ba111c215127e08746238c731866571c62d421d842e167470942178a761494316898b1db6154476742159a0a358c6d895c71c35084e01e8e7e841b46743888a971c8656ac9c980851c9238ec6a38525097e18b420284df1e761932100c03d1c72365c7238d450a4a12fc316840505e609dc79f41f781fe21620e3c03d1c81052e399836a825f11d41e09574824b17d48d340f784523fa2056c3b12c19025604a8b86815703dc0974095816a2e4a01ec0950fae00f204ac14b108a049405682e90a7d00f60a5803d038e02ac0568095141d02ae554872500da0c1419f4095815602b417785190296502c50688452e2a0a6c333890f0f7602520e3c7d7038d00f63eb803d0a66071e0e380ad1339071e0e38531015702b401e89e3108a02aa0e3c14b108a502c056803d015618a40e38a0f0a1a2aa43928a5d0eee0cac3b9919d0c2a252449282a0838f071c0a5820105d207da0e3c0ad05de56a440c9347038e26ec14141c7815a0bbc0a588450156024c100828701523ad4a0584ce829702b401e89e2815b31ac0e38213281600f4b2e85330b720874174814b0c920a8410a97390e5214c428981ad041a19c44d688fb129a0244554872506121db49a180ad143e260c44082f5048a14ec7ad83d72531084e0e3803d1446590429941c798d6071ca05965d043a0ba47a0803d0542052c43e8a32838f31ac092803d137e31ac01e81c72c8229741a085d1054218944a485310fa237920e3c201082231ac01e81c7042613d4978964129d259dc150801b04462542109c1c7007a27bcad48819268e2b3443141c7807a27fa0a7c3a9112a1fc4ad186aa810708a450982970e220f7cb518734807b053c01e83d3007a053c04186730646085c1008645083a4bc48ce8acb2b564e4c52e95b3293a01dc5078133133a0c84ac695a5136a004c14182f3142e02d4397403d829e020c1008213007a0cc4263403d8106053c20794e903a2080449581b106461914978919d15964e4c22f803d0d8e56cc3bd82a9001a53341f284390c4e287c0568a21038e09141ca844f24b9053e041851901060c8c0a78475041a28ea23ad77706120fc4476414f8106590423a8125041a053c4e68ae913b22b8a0a7c08308ea1044a74820d04020a1c0548323139e024c3e8841117363b5460f878f13b65b540a790c288eb020c635851887a746bc092853e84135c4469e408381060824507834115521c9452e876d233a18f43eb84c484130f4c104432bae321f54b79429b88ea0bba104c0830156024c314820905f613f48ce871106560a6a27ec08304120bec05580930a620bbc46495a8899f18a423a8667141a025604a828288eb56a43fe88fb0a560a0a1e9c0830412020c8d782ef2b522074434881f10a21fec047894b0eda08a417d8ed1074e0f4c3874083ac82020a17cc08f15b1020e04189b50fae0be41a0864901062aa43928a5d0f7e1db48ce86250c7a11d426785c912fa2fbc2bd88f9118e265a267cbf31c6a114c40c88c7298e38f2262c7d108eb2fe44be8e4886e30e4c4c442f9810626d40418a0f080a0bcc13b82f9235e467405587110c52) (ReplayFast.packedGroup 6 0x38724a8c03d1c8d253601e8db2929300f47424937807a322a49ac03d1731249601e8c94924700f46384919807a3192487c03d18fd23ee01e8b5891f300f471c48e3807a38ba46ac03d1a51232601e8de2912b00f45a04893807a37aa442c03d1ba1220601e8df290fb00f45a6487b807a2e0243cc03d15dd21d601e8b6290e300f469b4863807a311242dc03d1ac1216601e8d5a909f00f46a2482d807a2c4a40bc03d1a151ffe01e8cd48fe300f466547d7807a32ea3eac03d18611f4601e8ce08eef00f46774773807a2efa39fc03d17ed1cde01e8c208e6300f4601472f807a3032394c03d17b91c3e01e8c1a8dff00f468746cb807a341a35cc03d175119d601e8cfe8ce700f467d4671807a3052333c03d1cf1198e01e8e188c9f00f4681464d807a36a2324c03d179d18a601e8db68c4f00f46cb4615807a32722f2c03d1bcd177601e8e4e8ba300f473b45c9807a36ea2e0c03d1ad916e601e8e668b3f00f472d459b807a39522cac03d1bb9164e01e8d508aff19742f78a928af7102439f456383e6552a2a8c1eb288514fe2e791268a6702fc35c45318a622fec2948c068a6314bc2928bfc8a572e6c1058c808a4f29d4a7945238c724d8c09f42e789aa1ffc173451d905a196c99741c383e2070a28cc483294600d47bd45158a2a2e740498ba48a2b023cb09408d87ce0232289c03d1b2e082c5e7450d807a2fa41058dfe89fb00f4b5f44e1807a30841058e4e89bf00f465581f31841133e06493b0899b00f4b6e44c78c723ce2262c50323e5006637f801900351306391894b12d227549a442018046005cac682012add0c4649b831087af2b447af43418c72067e011818faab6005a09fc023002e04fc0c7851d2b564bc4ad98700832301ec053418f952e008c00b8645083a1e6c9c995ab031e067c0c892f12b6652741eb4311807a0b3477f8cfa831f56ac3cd8023002e4bc48ce86c7062206740c7834086232a5c97895ab2b6606fc9c991af2cce4f0c150895f062111d601e963c88e700f42f28e4687af04cc8d785c12cce4f0a1e9c4f129450f46a6594e50b810dae01e8892868f00f46e8876f1c8d0d06ad9877b0ec212742e0433f807a3514b718dd0865700f46b24327807a0c9a190c03d2d950c4e01e9614862300f41548e2e82d700f40b542a9807a1f4c73342a1807a05ac6e883af19dd0a0e01e8d451ba233bc71c82290a5e01ba10ed01701b23e4a10bd16b2556035c909420d807a46b46cb8dff1c82393c39b8cee83a33d6422e413f8bde197485a4113807a26ecaec8dae80470ba4039892b235e074403980230226162446c828306221e3c0ff813e83a3044c0e88d211b92024c039802311b256acad886af18be37348ce8dcb0e22085a0e8d589004504fe4fd801a823f10ec12694f502a1044e039892b022504763d393288227008c31c811d0b120a843c78113078a008c31c8073060a208c2c488d90f364e4c978919d235e090cad991ed0e9e599c1908683276606741548cd919ba336c29088828227008c2c482a10f1e01cc46c879b27264bc48ce91af2b1203fc0898085023e1db4ad9871123da1abcb33864702da4ecc0e8877f0fa6006c09f8c79062619dc53382cc827f1dfc00d821d041a04fc06a91dc843b37e46fd82171bed07462c4878f06560ffc0e88ca518e6311c64f8c970a761e0c00882fd0c5a12fc3f88f471e9218320e8c1d11c36387c059821c865732047008e491c8602cc2ce432187321e0c97687b125d6067481142a9875e2564a34411d823a17c470386830cfe185c2bf89e528dd0a860398023050710ec31c81b1083a56ac3cd95cf25e2467408986c70ef60c7c9f1827904fe115400f88e323f205420e8c30f073221c4536402380e6008c20e858903a24e4c331811f8c8a06c4978919d2b6613b4141402380460c82039c11f17c601cc10a82a909ea35e42ca8c492b8635bc150859c855301cc08f8be3042a35c43e98d7c854302cc6bb42158b12047c15080732b821e3c5f1859509ea08543bf801b2a6253e431c8edd00c65274ad982a9235e1abcb33873d04ae0c4c270874f21f217548b7431380361a0c0ce89e88553117c150421598ce37b410a8dc48543047c150829b97c60a6a150c11f17c601cc2c482a1055256ac9c992f1233a0214ad98711101a0c440ff8f61104e21349aa801b0efe34aa154c11f17c601cc15483118fa6319a154c2f7016207fc0648f0f226d0a865f18c5f1ba602c43bf82a11a420bcc13b82251b950a865f195ab1b9a317c2178655035e4cfc6e4836f1b95047e039811f05d2280208fc03d00e6047c154858927ca0264174803d1be6194c6f380b505410aa601e95a526b602bc307864726c637cc6f3877f08620a8639987cf126a216c3f686cb298e5b6c694411f80e60a8408f82e905510a8603995c105420ba414ec03d2d0d047e01e811f09ea0ba46f5411f85420ba401e8dc318ca5a0414e878307a2047a177c03d28610aa601e8dc3042a3192150c03d05d2374214ec03d2ded048601e812084ab4f9c0f5820187ce4fda039c073053a00f412a80731b761f4c100425584aa01cc14ec323053718e432f81b12b564e4cae79589057e4bc4ad6919c8507504423d425584aa01cc22182f706461624322841d2b564e4c8d78a5d25e24fdcb33949d2b66569439e81332772)))) (q (q (ReplayFast.packedGroup 6 0x1cdc4f989488b9302c42e44a4593061f4c4c346219f9e18848d04289885a04543dd828903810cde1fa94b6858f2214084884f06260cfc04781c92a4a207c40e885110d20b1c19b4965a7f64d6c12d48cf86b217743c2820c8ddf1bbc24e4887910e46042519188910f12c4255917a8ab7259444388cf206907762ad81dc94871e5c0134a41a7824f0a51fc139027631b251ec12d0ad2548a0a1c68f028522fe37687892a3a51522e6c43b117d0bc69a3888b03f507d69ad8987062617743c081f5212208320fac0130f1e1734871911921de0c2c21f95fc821f03f409f810f09fa1ffc44287292e36109c440410f827e03f40fa810f13fd0a0e3e984e0821f0bf4105810f1d7a109c37f41f589960a1c09f80a901261ddc0fa857729fa0bc447141f5850e132c09f80a906260cfc04990b10eee238c14186fd0ea242ea0e4c40503ea072251dc093011e1cba188c2870621288e1438a1f011e2fea4e4ca23139128ce2f18e60945f287c104808f17dd288e234803f26990cd619a867e8847108c31384310bb9108e21384230b91288650082f71109224e0828892943f0244049818886630bcc1984a15adaa091411490ae940f2674102887c94073ba49fd49eb85d204fa4edce3501222fca4dac7d30e6d262620185c91102252417b84232d3d25ee39b89390ba120e6442873f130e20e44a8490992122672326c8f90c9a52f44ca494d90362622484c9391329233e44384ab2095221e4b284b5095240da1c7c061071e221c4684897879a225a45cc3b71171225e4e9846686ab0d5418b83ca9107474c24347738b1616348f447058ee6220c3828a7090833bcc11146a38f061a8a0bcc179140e3f640ba8fbc8ee7220c81584a3206d1c5e30994ce8dc31b84484470787625be2290c4030e2d0af621082bc89f3041447243dd8c6e280a1ccc897142e393219ec77f0e0d0a96b958840837b354c27c8d4e83131dcc0c4852120022e120c4cbc10a422e143b9818915c23aa42f788cf129906263b98521170a27ac5d981892a3e03e20c4c7730a422e141ee8bb70d7604d42e382a51776233c08395bd17622ed41cc81bd2c660622152c97b175e14845c28773081610e476f81b32992115c0318edd067a0a941fd45218a4225ea0efc65b086659240ef494d8fa62eca290c1d70a4226d44a68ae0936b1dcc29088cf177a17c43418bb50a3e14d45dc8bb7016612fc79695c3176114863b9951f0a4125ee4f58bb2929b2e140fc8bbd02722ee4502882910261764ae88b9c919f1dcc29080f917091486b208bad085e1dcc5dd88cf15c22ed476e8c6b2b862f043888bb717622ee432d862d08e21e0439985212b0654ec3e748cf83f231ac5db8bad03ae2eec05880c9176a1b24238913a8c5310dc9d643af860e0eba2c8c86303e61dca27ac32703e61dcc1148728899b1ae415087d488a31ae40f987d483eb207c40e885110d207d21d7c309075e103c2288dd7075e103c22894e9135a13d418489cd0fe22804a298229072a13342e48a01135a25343b7878124f259dc93d44cd875e0c2405e4451875e0a844df8309139a103c3f889b503f204845009453045201c47e543af861227343f882ed0c920ebc4da820507720484500822912f631ac32643af875e0484add843909990ebe18489cd0c92023c3f88a0104520ebc2c884cd2da2114463596d5015242522c8c629135a53a41df83e90b2118a64e68649011e280476a86290fe208a41ac8783082231acb6a80a922b1045610281032d1a0452456c0ed266e070238cc6490fe226d410281211402040c1d686f5a3463f44310c7192c1113664e1808f1791113e5178fdc87ab119c56e8fbc83033f047e181811f4d0c46545808f181d03d618380f4850b14d43ae4223a8263a42085c1f9186503d621b83ed08b102f62078c6b017a136427a87dd2a9e0f2205ec79b18d6103c32287c7115a02f43e4871b10be0a840d895cf27265d1c142946b0792233c21a810b275a090c3a78310817b103c32287c90e361f1c3888c6b10be0a840d883bf27261e6c35780f5010a599c14280ff03360fec129844f017a1bfc3f886750fae1a9c32740bd8c4202f41ea822289b3103c32287c72a6253dc01b97472d76233c011867f0cba005a1eac2f51fce3e44058832685430f54150433185ea1f5a16ec78f1f910b6e3c790228543005c0118330834740747ee817d1f7105ae99f93fa822b0c3c08196a4817b179448c80bd140104463e9898281fb03f40b580fd0892048207ec9db072223ec150877702420e8c4c380fd05d2096a07ec3170b2204440a6935b2b4a56f4746815b09b2185c05f82dd0dea0b6c07e81150345284e16781c6844b09dc11281c693b705bc4ed4a0f8eee082c35c4981a49a16349204709930210743849392933318b44cc4a0d82de06e4b4e403d807a567a4ffc03d1e99166601e8598875700f41d5410d807a0432125c03d049519f601e867c93f700f4b4049f9807a5c024fbc03d2dc127be01e96c293cb00f4b4c4803807a200a4f1c03d2359276e01e95de93b300f4a0649cf807a2c8a4e6c03d1a3926fe01e8c58936b00f459949af807a39b23ecc03d0fb126b601e8d88933b00f45f44997807a370a4cac03d1c21262e01e8e08930f00f46ff4983807a38924bec03d1ce125a601e8ca292bf00f45bc4959807a) (q (ReplayFast.packedGroup 6 0x96c28690912b1a144c18595b913ad0a2663589eb0f7e31ac144825b024227ec1e2829d058e0cfc262429d851231ac12d8121044a0eac4ec89fb089a222c9a383c5129654640ea829d271a291a14ec7d51376193a144c84518d60bbc14e8289027e1efc4f289fb07560894226888d0ffa1f4c4f942ef98d621144fd813f0e4600a41e280990f1e009c3df850324f6075414a90ef2eda408a14ec28918d621144fd813f130e0b1c1e2829c858f31ac41c428998d6211409f8283108a31ac1e2813f0a1a27ec144829d8052004c04c878f119e229419f850324f50a2609f84fd0e7e101c13a83470c5e1efc16342758e1e082c4a8422586421cfc203888483ef082c0c441d58696213a0a5c14b137e02d430a41c5815210b484d411791f2082c3974111822e04420b0c7d30425045e08b82f703ed045e1b887d3111a1ff44bd404d811a0b82008c2f302c201340ea80110c8a29740b781c5130e243c42785dd04ea22140908a0305de178c3cd95cf0f02045c14482250c4d0a2636d85590f1e17d48cb42758646217c4c38397121e213c20e816f078e09d4313816f067e453c06096451fd109d64c385dd0f0208920e2c1c507520844090816f078e46bc3579138838b084408ac121148d00460ea82f302de4fec0908011022a0a7408a816f27f607144ce8871011e279429041c5822a26d40b793fb022a0dc444788130752040c05681c4822b05bc9fd8121130e213c39f8885080a023c19f8114802305bc9fd81210022261c39f8885072e040c1e186f4802305bc9fd8121053a05bc9fd8121075209d4182852d0d5622343fe8867155229743df876d0c7a242401e801084eb05bc9ba41d585e605840b782ed06ba4fec0ea828905fe0bdc1b482750fa10da609087fe84eb1084392841b04ea089c1b486b884eb0c3c21087250836052415b82750c910a26392841b02de4fec0908987121e1cfc4428397061e0a24313842906d2089c15b827584ea5ac455a829e86d30c3c1cb840710fe575c08a4289914a052447c822712a507560b793fb02420da40ea830f06d6213c39f8405035a023c08182890bb90d7654b83aa86971f4c2e041d5910a0bf446a404d85e605840268725233a05bc9fd812110060f1c0ea921301a23f4484d802f04960d2c48c86db14410d2e0b793fb049604841e388031fa2034484d802f015e0d2c33086db03d2172444e82f70c910d2e23a890e83ab048405783050e3202d42f2824b0c2a19840f486630c9e5674a46404d85e60584026816f10064fec09083c72c09071639888e30cfa262c0e28592809b013417692f10eda0d2c057816f0f36573c07e81d506ba0484774821112a217744c387810bc6160c36d85c9838e02d431345838f1e201497541d581fa1e6c0b783c703aa004c04c878f100a176497541d5ab9e19840ea860b03d10d2e431890f1246511c4ec84010f36048407f88cb123101360b7804d10c6243c4919447073a0bf40909374809b05bc1a5804d27f6092a026c04d04950da64c382fd10e10136009821101aa1e6c2ee8987109e03fc3c2804d110a0e5c1878369080a21cc51292f0809b05bc774878f009a17d496743ab86d60c4a1a5c0af02de0d2c19583ab27f6048407e93748a1f02a484c842d943e28ec42c43ab82de02bc1a586610f36573c0f480f303aa1254b5d8f23024208441b2c5dd109e071c47c86a70c4d0d2e3308f5085e705841a5812102c20d2c179845f1552555c3b6862506ca08fc49a89192d5e0a7a1b2c2f308be0c2422d83912aae18945138aa90eda31ac02296410e4a05841a58443124626544cb899d12b226b421c84530122040c2038f011032207c40e830d118e1fec46088692d720ce413d822705720294331802101d2531c7b282f50a1e1f64477883685e705841b283ab05e6248c150899c8757218c150818885e705841b2842d18d60eac179442d92320a8439443ab9476024c150892485e70d940b08c6b05e60a8421c80a9075609dc2c143ab854210141cb830f02de10b438887352b7e1db431e812d007a3ab41998eb107562192216c439080a10b435b8583875e4eb2216cc6b05421cbc202830f1096214c45b86711eca17fc30083ab8e2a10b439b42f398d65904179436598d605841a58365132a265c4388453103e1fec3318f370fa10d960dc8161069631ac1b288d510b2114c50f8631103e20744608869053e1db439a87111eca216a1b2cc6b02c20d2c1b288c91d86207c3fd87ff1e6e17921b2c40918d606e451d80a9082205bc18783970206070440e886906661db43e3863d14150d2e1a5816f06ca10444358c6b040a0bcc1508a070e5219240c480a90e5e024c26684b714290bce43189351232248c49289bf04ee0bcc0498405233a4bc43cd830f072e1c443b680ff2b4d0d2e0b78365040a0d2a1b2c45f047e1a121a5c41110d60d9449a92f115961e6c19d800d0696116c2c18253099a090c7c44365882221ac63582a10c92062439b872f064b1a9c338416182c207e41b29641024231ac1d583250f022804bbd85e4875726544d6849110561fb4a63866286cb07e4b208a45024227bc4c185c911020eac0ed830f072e0d92522c13713050586522813702de075ca24812101fa05bc0b083c728fe291c44e89ff15961e6c00693b6913b05bc0dc81031139291e14e888493e7) (ReplayFast.packedGroup 6 0x21c26581d7059a077c761881d10d210241688827086608b408683592b8615fc14443598a7a38a2116d40b03be075c16682df2a3e004c6ed806302061db41168cf8810f0b4441384cb010d0b4614381d7059a1ff476181df05a2075c16684cb0d5e167c29b8835279d0b460eb82cd0ffa3b0c0ef82d12a3e0a243ee90ce85a3075c16687fd1d86077c77487d310ce21346e3809325e21db413ec60919c9021e20e81d7059a598c09a863f036256ac08682df2c16005c14e865d0a82021c3c4827c856703fca9885fc840f39941b88b6506b2077c1cb8e3107260eb42018207137a070472b87bf011e354a103c2b31bbe0eb42dc8421191a176440e8813040e0b4409a895505390ace1d685b90c6e100c20b940b0f8e39843b6862f2c320aca1d6c103020a0eb2210c8e509f2040c1d6ce612816377a1cbc35903be39941b88b650bb20e4c2dc83ad1bbe040c20383b1072e323409c96f9138e0f6440888671436018a1d6c39311d60a221c9c37116ca0d6410281de86e30dc41cb82cd07250e5e07c85b88727570c144437186b2077c2dc8e3108060dc4144954d191a1094ac48e5d1aa614f44dd82fd1cae4d1c422888b2cfe377a1b8c20b1c610d66732802316ca0dc41ac828886e30b3410882a11c610d662dc863906b20dc471882a123ee57047328b650bb2323409c80ff059a33f403883b92ba25be47de880f085e5154030805f268e3f547e68a050c810dc62dc8e65083a1194646837100462d921b8d43d11c90dae50f8bd48187126434b869501850da662a81f317990d7650f8c09011e355a061d3c5001a003c061417982f204321a5c46707aa05dc2e9430f91022524084873685e741cc832858d20ed0bbe30c867e85970b2c1d983ad11090b2e3bb83a90ffd00f601e8879112a04244af403d807a224c39442c7990a313c6418c8d0d4e30ea15eca232bd5077e15e8b8f059a2f1c5f68c05058e23acae18bd315ce0ec41658c010bb204e40ef42cb978e2fb439882c7086a4eb431b95bf0e9e566a163c2bd171e1cc45e38bed180a10cc32d87bb0c6e56fc0d782cd053a0a243c0865d0afe566ca8f801b0cfe2b9c2778bff0b6216942e39405026e0e948e28eeb0c4620bc2a98557097a183215ec73105622f1c5f6429d9316562414e8df51c1634b4b208c6b1afe380c3538e048563142407c429d8fa6382a140c4c90e160a02147c4852f06120a146c421084e382a144c78f00361b543bf87831c1509ee80880e12091097e206830924020042129c72504f20ac211ac6e727bd08961d79342841b052c21690668133193c2f2822910b500460088099021a21140868c6b11f6083417e87bf139d0836086820d235e21e2106c10d18d623ec43e889507260c3c1ff84210e4606b4105844d111a0f1c9178f030fb604444e7808f051a5b42088c7bf021902661448099025e04420fac6b905ea1922088c28903ea026454b813d02220bb44f181f784f223b209ec117110a100c394411787fe101c39f4111851207d404c8a9703ee04444ca88f9022e1cbc46484210aca25144be4111851207d404c8a9703ee04444cb888509fa1ca449c881b05790446144809903ea2a5c0fb813d060a08941068649048a044427082350ce1044639f8305022108964c3850d121226b43fe888d1459083654b820d0416144c12281c7046a1772106c0910f7a207c3fe87fb111a0af431380e9038d07de4fd87ff0fa219d450786b90eee25343de413d851207d44fd8099152e1c940fb82b90fc604f43f094b3078a4ac495384d70c9907de4fd8725083607dc15b827b2c460f1480141f7883600e4b77413d878a435a04cc1f5013207dc09e813f13f60eac112820d015210b41298ad90aee3dca129c84f10e221640c484211272082ca80413d813207d4129885911aa04f40c4887108224dcc431842b146a216a129c1f5013204f421680a908225b540fb82fb21624dcc27a850e83ef02640fa87d70cea043c09e86b908221f443ff93730faa10ac51a864e827b24ac05e845a813307d417680990ffe1f5c2cc87d10cea1014049810f075e09dc214813d037246742668711035e253c37f413d8fae09dc33a84050fa21ae40d6813d1daa205c37f86070c9d04f635c842908a21f5416587bc813307d404c81f7027a27ec1e281c4841b232408788d4827b07d404c81f7085a02a42088307075e5b5484a820d027a425a106c4b72b720a3c19341f7827e217c1218307159602f4006825304bd02660fa80990c8a107409f939f27ee1e6c42f824304025904b3380bd04a6052c7c4819d22f102660fa80a9085a026408b810f03ee213a04cc2ed082259041d796d5041a514476a84b712e6026486a90c3027b091409e8996841b16444fb84f51d72083449a899d0bda1ca2106c27703e610244918919052e54ac42541f582420ba40fa812f2c8256ec1e0845b015210b421c83af09be114410681f3124609141d190c7268a4f52106c935133a02c412283a320de56e486341f582420ba4286825b141e07d439284e10f020a7416389e304190b1e13c957d0bb50a76270850d05da0c14106c513041a0914105919f0ce107d609082e9022e14341d580a9085a0a7400984e10f0a0b1c3c7812105d203f4270825b082e502c3e98275038e07d4292860f22221d3c3e442c78f1e438a14ec3ab141e))) (q (ReplayFast.packedGroup 6 0x4ec14e843d03de02bc1b8808f0af614d440f881d1c4e38a43fd88c110d218c47b28877138906f606f8081075a238a099c08101be38b406f808111c600742f88b4f0b8e1dfc32980f90cbe01cc0ef940b1b8e061c09a813b0d3e0a7207cc0df0102007463a83931c4e01cc0ef87bf281634ec6e38e29011e03a4413884d10ce09f2041c5350e461d6200ec08101be238c31b801d0106246c63a401d803a17dc04080df003a38b40418c7500e6077c71588e32a9a0a741458dc70102037c715801d1c5a14ec32988e3010631d432f807303be18bc3dd81ad0c6e105c49886810f9238a47138a870a3e1c4436b401d81be0204471863700e60074aad87de803b037c04088e3010631d4715837101f2171c2f78b4f02660074714413380e6077c20480df010221146e383b1224d007603981df0102037c715862f2a96207c460808f050e238c31b8e2701523d9438887c9082e00746e340f981be020480088e2810f4ea409640838102037c0eb8083104e03a471440838102037c715807303be18bc47187fd0ac60dc2040c07303be03e4040808301020ac41664083840a21d2040c0830562020cac4807303be020404380831dba1c440de82890266348c63584531a910a26204808f2a961adc2fc899f109506f60418133010203e403981df037a0acc2bd82890f7e3534b1a8d22837b06f4099808700e6077c63582890206377c1688dd48513020403981df2b1e15ec6cd95371a91070e0818706837b03e410341338266021c04080f9037a01cc0ef810d16c21efc74c8b1a837b020403981df037a070c635808300e6562415e41bd8106020403981df18d6394c76195891a9904ce47581330511021e07c8af90102020c03981df010e3184a058c8708da562461d408781f22be4040807303be3bf43188c6b190502060418081010e0ac46308083010e0ac407c8af9103a204c03981df2816321c08285e32a8630aa043c08300c61db440e88d710324d1c07c807303be021ca05829716ca398451981050c5e157c301940503790a5e0438819268e03e4475829d2c16081e635810c810f020c76e80630d8e020440e881310324d1c07c8b3b1bbe0b7cb058ddb053a31ac6ea8cd305a20ee4ad982b30ef60c7c3b18086837b23ac14e4133aa3e020a040c297103a204c040832301f201cc096808305663b7403184112b1231ac31b871f0e3656cc3bd810d02660c7c3b183b1010e17dc15e80a921161e7c84440878106104476e871f0c6e1c6c09980f918d6043421a82a90cba16eca48838f2785020614b8435010601cc0ef8407103a21a44098819268e03e43198edd00c61044ac48c6b0e361db408683b102060ccc19c830d07c20b1c043865d214615043a7804507f6188c04084c8810f01cc0ef8207010e08a40de8c3a810f32cc679808718550b1e07c8c6b021a0aa62e3818c852f0a74041881d10d203e403981df18d604343f3829e851b0244b484083810601cc0ef81210b2a101c146408381f221d403981df02421654081881d1026020c3398a2708c21d1a041c1210b2a164c339807303be023c40e8869103e214407c88750206101c17d8082851b1ef4635859a81f3080c2bf95c301f20b3414440f981f2080a116c6e72dfa1c02101c41103c753a400840ef8efe1f3a039d1af00e503a606f82cd1b0e31d2039c0df00e60b341508e2901d203bc6c640e980e603a416640ef80e60b3415080df01de38c41018e2680e703bc06f80731c4e078c7148e3101be3634101c6a706e1078e03980ef01be0d6406f80731c5203bc7188e270c72024c0748c751b0e209c45e841d0f920b4438881e31c5503a646c80ee80e703bc207886b01d218e44e887dd0d06566c00b80730bed03a6150840f10d603a422f82c681d3103c0778459086a0a7420f953101fe18e410180e92a3e0a22101c2071cba556ca8f8659021a28cc1d240ef81be238c10183af01dd080e06f88e3054224dc166859b0cfa02c410182ed061219cc2c982290126101413b829710964d1cb0e85b88407037c47180ef85420b3407785930c8a08b2077c0df08be238a074d2f1083a116422d843506760a74b3b80ee81bf037c22182a901d2077c291810d076e080c3e983971b46395c2138d530802024c344889110a21d948ce40e9851a0aa4ac48939103e1fec04882030fa60e5c6d1974901d23972146c7d31cad080e3e980df1cae080c2128429072e0a3428f8e5d05fa024c7a2428d8fa60aa431b959b040d037e15487d30c6e037c10342038fa60aa41038c8d087e55bc5b2842905fa0e5c31b88d903be0edc1468ddf082e1f243888203108a395a101cebd07b6080a146c08f05fa1f4c1038401072e0aa4081852111c207041468e61103e572c8e987fb19e910a615495890fa6354a213d589055110861e18fd088071c9c14243adaa9a0a221cbc3970416077a1cbc4430552148c10887d316c904761cb87a90f2e04721cbc39726621e7c99343978f3a1ec499642d185a2075c166951f0512132c16883932b86043404381d7059a0e5c1d688291026100c09c85d92ba256246594403ab12353a1d6c1d7059a361c16f8e58872f547c168439385a2021c1b8c7d306b3562469d42d1810e25142c940878cb6075c16682d1104e021c3e995d911c60ebc31e822d882219f419182870ce6549c3c840878fa6) (q (ReplayFast.packedGroup 6 0x6840cd86332a5e03ac31984690342066c01a952d08e51236614820b170511de01a848308e718cc378447187f60f8497e446d83421a0c07542ef8c260bba234c1a101a603aa233cc7904162e4a230c20b18f5117e95d92c107ba4b221e8d2b9084e4ada1a8c52301d5069e075819527ce069c9c242839b260bd467541a7832a03ac32f81eb087e36749f3411393024732075c01101d60efc3bb80ed8fa61bfa075c011077a0efc09f82832b7a096c09e81950342066c1c8836f26f60f4417f8351111622449a387fb108e09cc08983270c2a087407680eb083602140d3814a8227089c4dd85e50452216c568814902250f4648781c7016645048a1847308be1b041e8896a86a30bfc4fc844c850700441df8013077a04fc0ca81a1033610bc14187770e7e0dbc2ee877f08c2259412d86172b4a4fb40e393d306a2070450e4461a49a006c187c14329c90a0e187842f05061f4c37f836f249a4f2c4c294e500310c3e2178283234e1f4c187445f88ee150494188aa803b12e400e44578976007222ac4b30039114e297801c88a3177c00e444389620072218c5d7003910be2ea801c8853172c00e4427895a00721fdc4ab00390fa6254801c87c3129c00e43dd894a00721edc4a300390f56247801c877712d400e436f8dfa0072089c1ff0225053e1ff814e862310c41b742e986220ba21dac27908a9069e18281a6854b528c15243b382de274a1d6c53314c10ea61f488fe874b05bc7604215858208521d1c6c3283d0e761ee80f886df19441b742418ca609021cbc07f1265069e21d81a68727065c2a5438f87660ea41ce8cce870f003c4a34371895e00721b5c51b0c0a145a1acc5e100390d3eadf8012866b31dc0f98bee866713d422843118ee647942cb932880330064547430d821a17c445042e9a3c24c542c7931a85a3256c31142cd859a25e461242cd816202cc66242bd8cba0cd210fc62d0add0876294801c835b287c15e40e781f22f8c05483c1081621ac22d845729d2514400e82ed07de06b40de821d01ce087c163c74f1db9039e16380e7184a0e8c62540e78a5e0b3407387f70ffa0e8c6888bc303e618c4baf42cd973e33340f985a8858f0324837421d98a22f246618d8103e60e8c84d41bd89b2287c68b41ad81f2102c1e0845707de06b400e945129d2116c4358be31dba15fc3a6874f01921e3c163821d0dee06f2163c0f917c602c44c9821f81f22f8c0548683043e0674367421f843e3dea10ec0a9043a41bc3d09080843b1acc28a8245015241ac8b183a30a29085e10e8216857b0c446ae42b382b652ec3ad42a993ba0daa14fc29d196a0bf4673429d85f60bfc69e42978f3a006a0bac1ab0dc604320b9c17502e60f520bcc1a502f10606ad993c282eb060480c81751f59074e0e9801c82f730a4678891119d505ce0b9817b1f690a2e3db949b09ca4eea043d19d010d0a26ba7801c8383123400e40ad837210b410281150206101c05681c0822b081409085e5040a048408a87ff18d623240488631037205bc292828911aa289cb20803d1402563c05a82f526710a2610296372a950456102811482bb10fc9e08a4111520d5c0ae427d98722c646a389111a8109ee501812083bb1e3c811839905fa0772112cefd02061a1a0f7c27b0035079e00881e70cbe249a0f3c5350021077e0ef83b9076a0e8c5a241df91722c2a0e9d0171a2a404a0dec88722fa4614253918e835b05041a741878ab60072078c0f9110a004c3bf828703720b5c4a881872eaa071c00e976d278a519c19f80f0815b207440980ad0039061e143801301f2061c0e38287021e0cfc47c8503003a430c24688d1216d061e07e80f927264fec1e681d52136023c4ff415b8e0a00720aac66b003904ee3e9887a827321ec099c7d311f503e600880f9024204cc475944882670c5c07c8121082e04cc16087210272056c2bc822527f504e60d98133100e105c71180f902420eec9fd86450f36581c22a4133887a06cc18b80f9024204cc1dd93fb0f360d243844133824203e409995cf027104ce20b8e23087a03e40908133269e079c307815500f2074c09cc8eb27f504ceb2688b481f3105c07c8011077a10f471195a5029a01f4b268337018d03e6008812105d223ac12d40e988e2007206fc0711fd102064758081058202f621a809b817a59d2040c40f10d626fa039c5e7003b037c0408e3101be02040398dc728160072039c0df0102238c00e807303be03e404d85c70be217ac5a78e2d0ca61dfc0c38135027604e414e895518e9026e04080df11c603a432f8e290cae026c3b680df0102238c00e86330f7601cc0ef81ad1d3e19ec3e18e27150e147c38895110c6212fc29c40e98102037c714808101be01cc0ef809b0eda007463a83931c4e0e1c69d808f01f2101c47180e9104e1ff40e080ff2506185c74f40f980e6037c04088e301f2007204dc0df0102238c00e8073013603e61668ea90fbd026e04080df11c6007431980f90366197c09985eb0a82188c0de8dc701361fac5a741bd8a8217ac3bc84172cc211a427485808137007407c813301be020447185eb01360a7403981df02060a7c43688210af60dc204dc15f2b961ebc04d8ed88267037c04088e301f2197c00e863300e6077c71686530efe04cc0de8b4f0bb2502c33d8dc7080e040c1d88187026a) (ReplayFast.packedGroup 6 0x3dfc0ad82670dee3dc20cdc309021615dc03880e78612039a085c09b0612067c0408a1f01523dbc0c7810b21660064038418f860e58e2085c09b0612067c0408a1f01523dbc1839069125e01bc3a48751217e42ec49f82670f9a42bcb1690c2817b0c240408307017a080c34240bd819202a4106409b81360c240cf8081143e02a418382ed01920b347b480bd20ea14945d38c2d196e18c420481f313bd02f618480a90ea241e403880190f6641ba04dc309033e020450f80a9060e026c0c78071017a3dfc3a4826101923e0c7b88f69021614440cac6f71ef1042e085809b021a0204183821f1795063e184819f0102287c0548751017b01c42298f7a8137026c05e874d1db902f6184819f0102287c05480bd00320dbc7bf40bd833e026c22980810612287c05e810b01520c1c176818f032a17c41b786930f6a444a0cac3690e7203a40ca418f9eea09b47bf410b81360c1c0cf8309010202a450f810b058e063a0cad0e504da43da0c7c4530d063dec2f896390e7241d487980b101d2044a085c10b0612067c0408a1f01520c1c086820503f228645c488eb171609140388f712b7202547b4410b8612067c0408a1f015202f40ca810c817b0c240cd409b861203e4193808106660ebc058819f143e02a418396888103020404d812106120c1c05e8010813702041508309060e53e41a0974728d6042c04d82cc82170d0418494f9060e0a84ab880810371026e1a0953100c61f7412196bb10760d24a34408185420c1c040809b075e0d0459881f918a5026e207809b0216078c086410b8136020415081f90c29026e040840f0542067c18483072a6253e431c818f01fe0214ab8946b1d4a043403c81f9185a026c00b82a1193e1dfc3ee89d109ba1e3c4f4409b8c72547cacd81130a3e069a040c2a1033e0c24040809b039204340fc8c230d4e042a0e4c309031e1f5c35386fe81370a8418383af184a07e41a0810c8103067c29282a106120c1c04083af2a6253e407f80852e8e599c1a0810d28d607e404d951f18aa069e039812f86de04ba04dc30705420ebc184834102ca069c21a88eb0135069e62b8c5b05ba312a040c40f010204340c781e281030a84184816f03f2069c0408010834f02d415083070192067c292830929f251ac4e88f98833f0c24183819f034e04340e480b5042a0a84064827703f22494a7c8c9728d61ccc3258fa084ef07241838215054203240cf80b5034e0c240dc885904ee24920dcc1b929f109de176819f0392085405a8b4b06c220ac3fd80e3010a53e42e84215834e043418480a9042a2e9428a820503290856184819f034e0724086821504ee264c32c821d09d509de0d3810d042a09dc0e4830701920c2405490d1033d09de10281f917210856184819f034e043415882148393069c086819f06120c1c17689af1aaa07240548c070812023c10282e9191e3b7c05d8f6c83930a84a7c80c9191e02c40e4421590b210b43978409022a08140818229059215ea0d3c1a7135e0c240d3885901f2232420286750452067c13b830705da02d410a82a1081e514c06489251da644cc23c8995077e258210ac19f0612069c42c80f91192101433a822904ee0bb4216831b1096215c16785d0834f0ac4184819f031e02a418380c9034e323c4c980b5043a41d43a4907d0e66325a0d3c309033e063c05482ed01620cd432c821d034e29f42f781f30d0606243a4875104ee303c3998215232a109c8cc4335980e35540478a2a834f0bb4184819f034e1954058821d038229f40f9818904ee303c10ac2cf0e662174461836a834f302c73a8d591cd607cc1b0418f8c7208540c7419f86120c1c1d781a717920a84a7c863918a203246d280b30392067c10341c982de07e40dcd46b1f15069e0dc81a7043e04320d3c3070612345c04781b9075e330c17681a703e63144aa68ea9087236046d395bb0c5e35d41148109072a072210fc205043d0ba605880e313be1fd42fc899e843f069c0868309060e06f40548194834f0c2418381bd033702a40cd909b00323db20cdc7b30f421eac852801b2cd642aa0cac16f00e23db2089c195022631ea0cac9692b12310463596411922315465286a7193104be0748457043e22ca00cc019033603aca9881950d760efc0d0868326f614d4293833527a6069c33f89730c2e11dc09796411dba456c3a787410e960ba434d84db0fd241b2174c0d305d210bc1b7916f09462e7a0d3c63701d5044e3e98ca481a70f3c920924d07ba48e200cc0d306a2069c0ca81a108a24f4c187801881a70d449e981a701d606540d08451022600641e7803501a6050c242445186a2004a1e7c3cf084e115491943cfa47e0f8491b435181d606540d08335aab6184444f951b1495076604880b30a4a03943fa87f7268e1ff41e79154834f11a40d38351032a06840cd846d0a4e11cc39c848d0956114425384a5095a07fc0ec8334895b2e345c88b8305fe03a43a892b888a312bc23080e9095a11448da44ad8376114487a44ab895612b425780e908c307cc23044af84160cd2256d1b7037643da255c4a52602129c07484a9866a07fc5c844a797e607fc5ca44a5894a11445ca44a588a207fc5f9448d86a2069c24644a3943a0f84a8590f483b303a48ef937b03b11236246836f091f07cc0ff8ba0891b0dbc246447381d6))))) (q (q (q (ReplayFast.packedGroup 6 0x46605f81192c82032208cc119058e06a40a3429b8032116a0d4c0e101b6035414c82ed01824fcc7b48f99114604c422d83c102a714d43a5829b015104c67ce842708aa3e5c7ca80b910161d5208cc2c705da003c001811902a6562c0984153858e051c07080db01aa0a64060863302a6015c7458f691f32228c53a84e709e60654217834e82a7030414c8633058e051c07080db01aa054c3c781a905a2014c4518f970b163e92168ca3905e60b2629a8a7482a7054cbb741a985da0d3c9d6845b086e006426d8f690e5629d208cc2c7028e036c14c80c1017e014402d805900ba06a41e09707059207247b88f6b1ef21634168945d1ede0974bb7897302323e1a168cf79084e3dfa164c00328b6103443580c8858f0d0414c41b98372444c88083dd21ed06e60dc90f507c243fa0dcc42708aa43c20a3c2990afe0b2416381b9028d0b2614c857f0f1d0b1e176862885670cc43f882fb13990a6617680ed0237558c00840ed823603b44f1411b817e046a076c2ed01da094c1d540ed81fa02fc090829901da243c4a888852df658d41ec8819268e45540e340ed85fe03b214cc121027e1cfc17f86b885271cfc14c895081830304176956300220304176845b0bde008c14980c1077e051c17689730c5206e20a3c2ed08b625cc9d695c3003610dc0a340238046005a149c0c105da0a4c0d0845a8527038406d80d5018217bc2f880bf05da0b1c14982b30a6a0b247b496e913da120c167cf7907c23dda164c3d314ea21bc9e28f9507c23e5a159cffd1f321d7440582b2858f0b1c7fe8f99019201dca9b8c5c858f116c1e081990bde19e429a874b2ec60d3c4b9829b01523dac7bc85971f0d0a6ebbb840d07e20b4a149cf9d1efe410c29a886e850740c41ed903e828b01ec0a2427792e20e72133c03b09e250fa121cfd31fb60f847ea420d81f204fa060c0bf0182083408dc24304b6046c09f420d8182112c06d80bf0be217bc291801303de083413381f304db2e8417d95890311099e5c682d718bd083606080bf0a4617c40f785ef0026083405f844b0412035417681f30b3a2e845f082fb286e0622106d5892e190826b8781f3023f2e8417a8bc48183047c060839c823f08242f880c1023e3f84106824b04ce1dbc6754267ab120bf4130c7d31979092e66882fd2b1232ba106c2ff05f608343b795891a41083617d82ff2b123502104c0c1075627f409080c1023e3f841a382ff0d961dbc3ff40c18182278c1d5812105da07da0a8d25f02b503062f785230be2047c05f82ed2b1232b4060843b04120c5c1de8151082e1c844128f6315750826ad995192906126410687c1050a1d543ae80a9008e0a4c0d687d30411083631b89310f9201144d580a908f6056cb94876307ca0c7c33b807d05a1047e10685230bde02fc08f80d501b6004c9bd9589033e4f4cbb681c120e5047e106811f048b5624656411f841a18dc29185ef0be206840cb80bf05da0914bb68eab26f6030408f93b1087601ac33b8535000a001c14086230ece15343b58388848b0bb420d83a108760302121c0bf0f36096a106c3ab13c60bb420d83a108760042101c1c1033d07be23084a6833f119c0ff819e83c708740e0923c814709fc13c80a2833f07cc5f840bf817e067c14d954d03de080c2f885ef0da606843c793e70d7602bc028801303c6069c06d80e1289643bc88884450a6a4f1439c820d21fa087e0e0819b833638f210ac215084e0f749834215a6520f84981420da2125bb48c541f185060bdc17f8cc683df080c0f8819f2a9a197c14d80bf0bde57f421c81ee840740040cf41f1833e0bb422d81f12a9a0a6c05f81ee83e317bc9cb41ef85da1e3c0f180d501b6069c7c381ef1f4a01dc29a8d9d0149078e3c7837300360bdc1cc41c99fb2070e06d8f7c83730dcc00d82f50d45067e05f819f04be278a0cfc0bf05da0cac0a6c439275902feb2080bf087e55bcaa6814d0183004c3c7801b07320bfc35140bfa122053412595a5018202fcb2083ab0e4a0c74036414d833e06e40a68010837310fc0f596410c1e067c17683ab0e4a01b41d489a6834f0e64105862a833f5624aa681e7053602a432f843f03d64244aa680db15260bb40cc819708b63dd43c78013088a285c7c3419b81d238ca0a2c4e7099101be0378fe6821720f40ba40b78cba255a037c0b724d60514933842707d20f74936806f24ca22ac29a810b01d601c20cac65d2775051624e80b724d61ba4379926d0f4649ca085d263016e1ed493540b79fce042c93680b724ca52243d39270816f042c93683e124ce02dc939810b0f3a49b2085c10b24ce3f9c0ca819b00de0f6c93283a3006a17c42f588f10289066e0cd819523e23f9c29a94b1021a498c0bb817d23a2161c8d5419b832a47c47f3810b24ce06842f885ef24c6116c1d1844924ca004c0e08e3d01d214d471941959fce52c4931845b01f9063e0018486821724747f340e783e2070a05ec4310bf5026e635808181360ebc184819f0102080c08680ad03120c9439b409b8562042c0c780bd01360c240cf8081143e02a418382cd00e241a40738576821702f4184819f0102287c054830701920b347b440bd817a0c240cf8081143e02a4183810b0282066c0ca8f751de2018a0cacf77034e1d447bf826707c206547b841a79eee3dec2698f810e9a) (ReplayFast.packedGroup 6 0x2cb8683ab00da01d417d8b191a8e148c0c48d3f03e6361c41387fd2c6a348442280a280eb01b4005970d07562c346588cf10a462e8467481f300e901b62a7800b2e1a0eac0b781f900da18dc0bd801300e227d467389ab01b101b6005970d03f205bc2a783ab05f609f4009807100da46bc0df80d9053d01b60fc89f50145002e017843d009a038404b809f00160bec08b8507031204141dc85e32a86449c40883fd0ffa24c4ac7829e8017025c07080a1009a00bc176813102a6002c5d081b30c6e01b420d880719a258d440f88c102d60ea43e5416b84f206cc40396ad02d5054e098809f012e03840268cb102a62e840828e99103e207446088130c6e178c0d283b30319069620b88450f9205ae6738711051a33a20a9c09711b20282098c2fd04c2045eac48096813f028405f810d013e2c3417e88a51609027e04b80a1017e043429a802f05da0bfc17d8b190e4e168404f83ac812f02fc04b882d05fe23ea04bc04d02420eac070854f014202fc01782cb022e025c35c83cd1419045e09082ff110a025c08b873f2b7a14fc00940e18142013405f802f01c20bfc09883ab024223ec04b82cb110a1cfc0818147879a1bd2098c0e105f60bfc026802f087a02fcac48d411632502c2838d2107660f3408fc18902061bd2070c04d005e10f405f80e1023e33ac586850717425624658940b0766092c08180730d0e15ea08fc2fd04c25624070c0a105da0eac12986ca814309144f1404d817e00bc05089e3195a1b7c1ba811f040a0132050c0bf005e02841d5809727f5028605f865f014202de4f3810c8143084410288d904d9013658682f5165500be02680b70142038401783ca81c303847e840a1805e0f2c05040d981d23f4a052d4290e8a0b92050c0b7014201347e880d51f2603644d2814702a6197c02680b7005e02847e880d901aa3e4c03b82ed014a56e493e8d9d018e3fdc1f383f1287e01744c6901520260f8480d87450e960b4c80f8ee90261029632f8077021a3f441028211087e002c2a880a504ce2fbc4b38009202605d407485eb17e5054e0a380b7005e0284086804d1fa203547c981f901b20844176970d0192510c6148c69287609e44a0841900b63f041378ff70e960b4c1b18f3529ca408a0a3c537014302dc026802f01420eac0b5812108410386070901681bb510c12140d981b63dd2050c0a1009a14d431a80b7005e0f2cacd81dc81430bb405b804d0a6a00bc06c83c32e6e02840f394431fa1036629a802f05da100cbb986e50e020f2c11040b7805e077a026c071005f0a6408c8523018202fc176802f009a035406d844b041202dc29a80d903863da4b7480dd01ca3ddca1484551efd037606d80d51ed214d417681f12502121415c868b0d865c34a008265091d03669bd86ef20ee41cc21383dd20f222ac83840b7a2da4dec06e404d816e013401780bf26f60bb49d840b7805e01341768ffc809b06a405f80c105320464291802f016e051c1768535009a1d143a580d901a2054c0d280c92ca60b040d5903520523fec827904d009e135c2f9829d011a28c20d5c0c1005e0694b298fd307ba40e481d8ff929521ad4381821b0dba243448b87a50db21d7cb1d903e82a70bb42f4942905ca3e847ca8f8f02630b1409840d985da03942f4942905ca054c7b4404d816e05540e4804d0192054c131404d8bd214d406c82ed009a06aa06cc51f015e52ec1ab86f3058e0b243e680d905fe5cec13242c9a0b6115481842c7a05e115482b40d999e2340406c8baa853711547e942639f2a11547ce41a9817e4dec06082990232148c05b82ed04c632b40d586ef0351098eac48298816f14d431b80b7135507c629a87b683570bb4656970d05ca14d40518515008d06a634c80d2809b0ca413c804c834b0bb4ba680e501a23e5c1ee8f94828f0a6408c8523017e14d405b40e59eee3de41ee8f7c81b324e4048881f0ff6039205bd40b2b125c34051824b016e0bf449089c1134628d465a40b799d22e8466b8a3719cd028e17f82fb053a34fc0ec8188805f0a6408c8523017e00bc437802f017e5ba401780c126d218ec01780bf01820a649b4943b01920bb408c852328b609e402c83c50e4e0d12017c2990232148c06080bf05da028c00c802f00d629d402a80530a6a02dc06c8147034a10bc00941a58cba3a7a0a3c8e712c616da05bc05300aa02dc8c6916722ee44bc10e81a4816f015c0a3805300aa06a4896918507ba16348be8013016e0e8a0d4c3e9043a44ac8b29175034b098c1ad8cdc828f051c0d2918f07d246220d2c3bb084e46120a3d18d230e0fec8c9413183e203a46c782ff1985028e09880d50532046429180c1017e0bb40518a750a6a3b12051c2ed02a619a406c80d5028e344c0c3903307ba409c01d86c3014612143f283e71261051e29a80a9028e05b67ec8fd507ba3f4a0a9c2cd05fe104a098c1311f15051e13c84f1131a29d41f387e4826303047cd82990232148c05f82ed01c2112c7cc8535041202a453a866904f23e5c3f283dd07ce26347ca411985320304176814701aa036c07082c7023205b40d281a903563e6445183c102a60b2409841a9803200bcaed41a585363da20b6c29902320304aff80bf018a01f4064843728765ba4a10814701b60bb49bd8a4103923ff40d28f790a6a05b41ee828f1eed)) (q (ReplayFast.packedGroup 6 0xa400e82a100df020410295c3040d00a600e95c3003a08f400e809b024200a404189cf105a03cc17d806e81070074635801d054202b40404029803a0a8404080970a06027a00ec01d02de03f4028811527f604840a3401d812e502c31e8a5d003a01440b087d311f6213c06c808f005203c200ec09701fa02dc31e8a5d01061704a0586ff021e08642e88029002610bc1b7821304e608740e0884911120072024c0492031025e01e809b087a4eb203ac3ff1022204c433888f123d00f607c8a47012e01d4008803d01460a4c4d94097812e03e40b493fa80eb025c09c80970276055c008809701f200f40838075025a56f400985cf024901d60ab8107235e191420e8a5d0f8e46743b6871100ea053c46287d30b82174431680931eca084a051c0510079025e04b80f9027e058414c80a301fa291c07789510bba189c1a396351e0220641ef8857142503be07c813f012e028c07e81610fa62622051c09701f204fc0b08299014603bc44089490dfe58d42b283a7103a0f64434837e81df1f4c051c09701f204fc0b0888512a258d440e886902c2254407c8885021204f407e83470672089c0a4833e812f03e409f8161007a138410580112b7a025c051884f011e03c204bd5bd002604fc0b082750c5e13f4084820b09c2108c313809711a62b5204bc1610416071c39989650c8e03ba01ec0f9030604f412d816101fa00f414c8097110a254448785dd068e0424b1a877710322074197934710d2213c24883390c4e089c0a4409793f21134445888d268e1ff404b89bb0bca58d43334097822658d448c403d807a04b404b4183827e05a63cd96bd1595055e3e9894882834304954412f8c6615cc2b385712e61021607c84c701fe1054a7b80851dd201445f1810d03f2044c1088c2918ee178c229812e81e720b444a8229139d038e0a094fd047608e44d0828880a346bc02880e3152e18e410040e3841201460288489041a0482029c02f24250146029810d272603cc028865f0542002c0428157087a45340f590bd015e04d42e380e30ff2204c0c1818a82af0f0c7e8838f073d03ce008810d05420b2c9c9805301e63f444db956711e503ce15083cc80a70a8454b806d152e083402993930c724fdc0e58051021a0a8407983cd041a086c3a882be80a72a5c106815700a218e432f810d054207b453089f108ca4cd4752830b2cce5d1c1e181692d7a17ac02940f3952e08340ab8051054201649c996c7046203cc1e69012846304340c1c2a10765055e31c865f04a903ce9c9820d00a22a5c150846f046202740c180f32b7a0f0cace900305b22982079c643087a0de48a6900305b20c2a04ec6390cbe02742ae84e708c603cc0ab846b0d4108c61508221879a06920c1c10d054208840c189b9217a0832110c20d152e18e441182a1079a1ee20c1c18301d208446734183842233aa029d0030306402a028c05100a6161c479893a80a3197c9f381eb00a20f9cb22421ba00605f47d542198b821bfc1148880841b0864150820d0273084409c4219a7260a8410688fb083a03e4150816f152e0c4c165833f28ce01bc185965b079a3fa2104c2a10419045608a816083ef109c1ee8fcf243a22ac90a41f58c6a09620f8c3e72a7d077695e92c307ba4b2a016c02d08f9075695392a907ba4ab20e8d02720660f7482041c385aa2342044c2490ada1a2c044800d278506fe1aa83cc83573f4c2218fda83533edc1fd8fb0834b405c8098443203503be49680ee823b050c08e417fa0aa40e4213904c82034134816845520a903ee81c904d07ba40b2044c68d08fe1322010cfdd1f7205c47e3400180020a9c229851901f6287a000c739114200047ed816f007a05fc82586791199000624086cd02de00f4000972b0cf21f0a000c4810d9a1a2c241802100061ce4a51972b0da20a9c9e1818d02fe41447f7904d1efa40d410c832d052a06ec5eb8bd904620f540808831011200020c6cfd9084e3f520bdcfdb05363f62088c11102f648e41ed924082f7110c1fd923282d7489c91283e124590456081811482c302044ff4117a5ce4b5c1f092de8103026c08b8c6b0101045eb2081f48103020408b41538136116a088d23d246a0f8492340f5860610dc13c840d09c63bbc07a96e926fe0ad41a19568816f21ec0888b030cbe02da088c15302222c920a9cb7502a6081c5ad842513764d1c44587431d39054e10382ac829b0f74802413188be0f441f08455257d03861f394f081030204098829901c104c6098808101c104c6040825f015210b429b90dd106a08744d7411f82c2071a08bc50f020b08f400840e1829a1a1206cc84f021e23e2051c30503ed028628281d0813f02b40864097879a468a041c5dd05fa170203ac2fd03a901b603682fd05fe0982036c00b2e1a0eac656802f05da01b403a816f03f2020c17d8d410c6e502c69083b3079a367c08f92f1233a1dd43b884d508f6093c13486e712dd020e0b7843b19d633c4219940b19a20f3404191af083a4bc48ce87750ee2135423d824f05ca0b8c4b783f5066e22fc3c480cd0f265d92041cba12a3e039c009407580da002cb8683ab195a00bc176808305f633ac5868cf10a4610cc4218ba119a201d4674408380da002cb8683ab195a00bc1768b191a8e35042918433108606246908d3f00eb28d4041829e80db) (q (ReplayFast.packedGroup 6 0x70a0c0c34f29d6163c7e3404b804a1eb48264025831e16bc012948b00420ac2012c18f0266526c7f986b10b5e3f1c2d680270b4604e437d95e309ee3e04a4880251ffe091c025883f106608bc191879920be0abc0c0418f831e15c415a905e8113022449442b59dc6124a0c7d3c5031e1262159c125025a05349e2818f8d16063a158c10d025a04944ba42ada78a12640078318852b40b482a83e1207106a60d48fb28107085498b4001855a0ac4039905301060004134d03f07c240c2041c083207d00060008571056506ee13495f2800313bc013949b07a6006c7c38ff5052a0ad401f8fbb06be06ec0c4811b0082000215ad35905671e9c83142b1a0b60ab60b78070855703b41a742a7a07e109c82d429f80e605bc038905285070a0c824429da92a551a14dc3cd11320f2a13ec27d20150a66090813712d90a4e00e943306290a3e73780e91cf500a6a488028850b1124223921c84fb401c213900c84f704dc07e800500061324757862284eb47248e383db238909ce19e866484e31c8c46d894a84430e34110426f90820432136c5450bed09a60028366834f008c0d3813f04c10996132826908860f6c98c4269a5ee0fec98242679002001447b4265a64211c49884263a6264c8c1f092fe84b306cc09e81eb00ba27b421f9513292507fe0ff8258815702ac80641d1819a05e2058c1d10162074481483db206909863bf81f284a71d4406c41ff83fe4ba41ee92da83ff122c1f0825283e714ac0ff81f317f1096612c92e284bf44ec8a084552285097622e84d506a5096e308811284b34b5422a92e084ab04e409281d884a74b6421392d4849b3fcc12e8ffe84171b0c105409f827215aa008c09f002102be057801083eb07d4008409d813a0042125d3ab002109268a98010825f04bc008424588ee00420cac195002108f6186801084770bbc008423993520042118c2bd002108a61478010844f0aac008421b9392004210cca3d0021084e1588010841b566c008420b91060042104c71700210806142801083db131c00841e7915e00420f0d0b50021076e15f801083b32a4c00841c7872600420e2c49b0021062e5308010808f011c0084185aa6200420c1c6bb0021018e031801082d35e1400841619dbe00420abcea90021053e1388010829b5884008414b9dba00420a4d4f70021051e8a68010827f5534008413da7ce004209dc1ed002104e632e8010826f19dc00841338bd60042096c5f1002104962f78010824318cc008411f8cbe004208dc535002104563408010822719fc00841058cf6004207ec679002103e631c801081db18dc00840eb8c6a004206cc683002102ae80584552009026681890490886416a041c3fb209101e6a8f801080df188c2b480aa807b55cc0084031ab12004200ed00b029a401a008c01d0136046c00e810500220074b2082b2802300c408981150022048400e809b0c410046008803100de0072018c10f003b00740968a9700f1007600e8125079a00740898115025a020c07e91a3007a00c47e8403d803a0494096808301fa044c08a91a3070e294200ec0f9003a251401e401d807a02641e280eb003a020c076833f01b2140c7e540ed81da04fc04c83c5003a020c09e80fd02661134445934708ea26ec08f4099827e03b409b8099025b00740084099825a03f409e803d038a140c8f98327084a113444593471376026209bc0fd007a0cfc06c8503026e020c8f94137803a079a099c9f9003a2792096c2110416044c09f8160824b09ec01e411390f604346358132809301247e140d781ae44c2087c09b081e116421a80110682116c27d93ac821307e45084079a35e107400893930c8a06c43578ea500f20424078919c8213020c090813f021a03f41958365029611d41eb832105e103c638f843b27c611ec26a968a81c712bc25440d186f657da058c3e906e24092057c417013d02b604d8458811f287c6aa808f180d028e077807101e202b429a80b1015203bc08680a3015e07e404d9728816302b429a80ef021a03c405180d12a6e02cc05881f903ae24fc5e58da51b06582c41387fd1d8656242c240d1814602cc05880f1015a14d4077810d03f2026c0eb851f268603445e58da51aee040c2038091115a56242c282fb05990346084809b015a4d0c05180b3015e03c429a80ef03ae03cc0548071021e03441548a1f0a2a038c6aa82f9180d043e29a80a9008e3e0ca9982e50f9a0fac1268f87298a452a084c09b015a4d0c05180b301e214d4077810d03f2075c28f84ff127e37a460b80f30206101c0488d63115a0bec68240f383c2242a051c09b0146433c07940a3815a14d4077810d03f210ac09b81db1052204c05140f381e202b429a80ef021a07e428f80f30d22562435940f397d6384c0ec8e1a81e302b429a80ef021a07e404d81d7081e54c4495845b08b203fc0648391086a03c40388f8a81e307e40eb893f016202cc0c28d8281df02b429a80ef068203c40d6809b08b600641df80f3045a04643598781202103ce05683410a6a03bc04d80f108b600641df81190a2a0dbc80640f1ab1202b2077c09b015a116c00c83bf068214d408c958901523dca056cc6b0a6d020e12d80f90105028e09b80732c4d027e31b8712812f14ec21486e0810704fca244081a02a406c1f09012805309e442a82e0803b) (ReplayFast.packedGroup 6 0x46c0118526807b04940d081530026065c011812d01da00c408a93d3023e13044d5808b007a092c084839d0eda03c407181f3033e07bc3dd84bf038218b40748f57012d03c691e82750222165c3a686e700da4b1a045c18f043a03fa01ec0ed025a045426089ab023e186c09293d30342054c00981970046053c01e878f01161d343368248811704441308262807b4f4c01880ed007a0e2c51492770f925ba4185808b01e100f618787c50079053e076812d022a13044d5812527a606840a98197029e0614187875d0eb600f43e08554830b03b41c58a2900aa1f243e3871f2b661dec18f83890876095a0a7c12500261e3c0c2898f029e006a0c2c1250f1e004c50b80c1258d00f601e87ab04c9026609282b30131059e09282b32ec6068a0a7c1e304e504d6260811481ff03fc05687d3029e06ac28f809b026a114c6474135823e060c21c845b01b204d422c83912bfa171c1fe810d040a5de20a7c0ff0a3e114c6478e690242053a056c0ad0a6103fe07f81b4821309dc12540ff83ae02b428f80ed01af03dc208809b10d6133a056c51f01f2083428f81a9021a005c0da82a1081e054c056892b01b20e4420f84350192171c0b3878f147e03fc636877f01ae245207fc017054228fc0c280ff0ca604220dac7d30357114c71941a9844e008a0d1c1ab1fad029e46f80a706bd06560db81b1036a09bcb34801e83231e548e0417d9e2a3c1c1f08f0b27a63a420bbc59703820a3c8e24081848605dc0be8080831f08742298e6e830336749ac417f807600fc1af4177869623a47db8faf07c23ec20b8cea31d42115474d405b80b60312097c12f2dd2120a097d6e928760314ac281f482030134080812f019f5cac0678248825f05c40979585049104be01d80eb041204ba0b8c0eb04122754097c7230a01045e02685f6820f03b41064101a85623a40ad40f798d6555c054404d809a043c02680f701f70e440a940f781f604b4099804d040e08140fc810100b201c407b810702fe0266bb188d10131041e083874b0295041e0968133040e2e0c1b78071025e05c4083857500c503de109804d820203ec0968071026603dc1028211030226e4a218ba1009a05dc1dc836f022e0c3c3a890108303040402c812d00e204cc0bf81811dd20f341c68221061e408a0c0c0fb01ee08441028101025a01c40999443174205dc1dc836f274a045a07bc12d00e203dca05838c82ff016409680710266056c187828281ef02dc08681210fa6502c3df8b0d16720f346cf80f7163105de08f818303d610f41e581df05b504be7e28117a0b653ec80d4107825a01c40998fb7061e3eea080c0fb025a04cc0808013002e081c10981f9040a2e5a080c77f025a03ec05b8211040a07e40808051021e3202080cb9b04262fe207dc059025a01c409980fb00360c3c771824281f70404099812d00e2048404d80fb1f9e555cb2084da81f704cc09680710202041c02c815301f60f2421a80ad2eee103c0548f6d0efe06b2083c40b11d61a8c04d886b1f9e0bd41b94101825a01c4a0583cd071a3f4207dcfd30266046c7eb804f08865d8c7ed40df824206c493488df0c4600ec0c840d581361d6a044cfdb07f63f5202cc0590ae2018a02cc08900b102760e0808e811304dc2b3857102423b5c12487c72be60fb400283670c4501662b8894b00b1019e185820080b304b402c940b07990166096812f00b204cc2b9857104920e343db880b00cd01de80b901507f6406a033c07100620d7c03387b901be4ebc0d490211eea0cb415440678a2a3dd202cc1330ae615c409680710d861c04a7286eb00b21edc337803b00ce04bc1c682490e9a5cda033c121079606fc480814f019901662b8894a807b00f408b402b80564022027cfd307b63f5201ec03d07b6110c971403da5b60fec96a403981da25da016c0eb022900ae80283db200d00960fc82051725002608d8025001205fc07d86c3209a40e445094e50242009c0e2858b069d008607e81370c460a64033868f0901002601280890012046c3a8810d0182403a004c10120aa00ac3a8900f004251747ee81370236439c06a8009006e3e7c3c9943f08320adc0f88279045500ae010810120aa3f7480e81771f8e1d44004d00f21ce03540048f9e8043040482a87451fba040482a875121ce040482a8025207206040d187510056403c010883d1ffe41740b7802d049a0a8cb8b8a4320bd00b67ee844b060203541438f9f28b601dc3c98059013a0312015d00f0042068c41e8fff20ba3f7422580252072013c8168fb90056000c0c780391fe6093435e85c3060220fc06a8287274e20cc7cf822f287607946ce810705c600b41f584cb007a02a20c7d0e71fb906067ee947b0ea2439a080c0250df6022614a811b2bf60922012c02508de022408090551dc61e740134089aec604e43748357279a578c22780890226168c08a809f81120034311811b12fe1322044c0f901d629d2025c9cb02720224114800500064f0c482868b090215ac10d4025804a40b482a86c30dd2012c1078484809703ac36195e32ec64f3409c8003090e04cc0ca84e502090096af186fb205a009482683bb208a012c82f93d91f72027c07584e5031e52440138fff0302162409c828b0c46091c2da86ad1f8d027e36680cf090a001400189cb120a027a0c7c0eb09ca)))) (q (q (ReplayFast.packedGroup 6 0x15c10281f90129015e02b80a30111015e00484130fa624fa004c0c90022046c004806d1d9a3e2c025899b27a6015c48e800504be24140b4406d8192004408d810d040a07e45c98099011a00c403640098022026403880c91ed23e5c0048f9507c23e747c5875101b63e42004c0c902363da43db8f8d013a3e743a2874b0ea200247d08f9105720a440478a1f037a1ccc6ae409d823603242138f9b2bf61e9c7d140998236024601880a8811b046c0468c9701222e6a046c01100e23da2044c0c90236147c018810f0296264c05480470e2202340448c97127e316c5cd8c470c6223d2046cc3f1726323c1cd8c52811301b40448c51186a278414640898e6602d483e406d83122e1c3538b90806b0044038402f823603247c5810f0022043410881f9190231e463b8c4d0d4e00c461c4027927e1f4c0878412804703e4a21401d8866147416f40198022026c1e140118022022412a80350e960aac04480350236006433780051142055c00180c528f622ac28f842f004d006612a8089006a5d8c3a88023023610bc05f801d027e006495f82030155006600e80bf011200d43a8874b04aa008c08d806d013a149c00c80990d7e0ae40468701046a1a9200ec0bf04aa022401a97630ea2008c08d802f003a149c00c80c2817f095404480352ec61d44ae180bf0232007204ec42f04aa022401a97630046046c01880a9206a02747be40c384aa022401a97630ea21d2c08d81dd03aa030c05580cf0a9e10a495c821f257d033e12a80892ec61d44011811b019e070486d92b713b6135c0ab80e2819f0954011819f02ae38f2055c0ab242d030e0a08449015707dc90d4083ac4a02a413c823309860b4a01ac0ab04aa022401a88d10236272c9e9817b0106069c21790528107095404480350236272c9e980828157022408d8255006a272c9e980130107026cae18119015500d612a80c3006a02fc0094035806a020c06182550046034c05f819f085e070498a80190f6607fa05fc01902a500d6044811b04aa030c01a84850d9a0472041c0bf027e09543c78083019e034c098809b034d033e06180890236033a041c0c30112046c04180cf82ae1ce2041c21501064be422a931a8197047c0ec40c384aa030c009809b2b86046413e40c382aa09540448023023610bc06780cb03824c543ce80c302860ddc87f80310a29032e044842f019e03bc0658ce8819f0dbc82540cb8fa63412061c2a720a503067be8f7b07d23de204cc6eb2ed21c0418286be812f416481e83fb208d022600880d880d72114336404f89aa0974375825305c900f609c85bd0d5216fa013d0410ea25d32008c0110236013a008c027002201ac01e8125002604b407689ab0112056c0d38098811304b407689ab024a004c0118137011223a446882590186069c07181ef01d23d52044c12d01da26ac092801301821d3c124824b2b66069c406826920b500f60358011024a026c01e8089012d03060608288812f05443ad408981360494096813701fa030402280c3051101ae096806b02a60f04336806280d704940098027034e5d8c0b7823d00220c3c14187510182404202ac0891fad009e008812d024a009c0a682b3278a5d8c15681670d2a00340be813701fa046ca8b4027804e04b402a80fd023626aa02ac12d019e013e09680eb026900f609686c8804f00440928243006603f43a58751069e009cae18153045a066400d80c10321009e008824300661d4401380c12429009e00880330236049400982430ea204b401e81c1004d00f60cd87d3051d00ce0278fd6804f030490b4011824a00f49e9812d02361ce409b81a102a6004c0cb8023002207ac01381f301c607bc0cf87bb097e18b407481c125aa3d2c3d58096804f065c01e8137002207ac078812527a604b408d87390342054c00980230062009c124824b2b66203400d877f035a0152013c11b02a61d2c3a7816b0f6648e49208285043d004601e80fd07ce1f2401e874f0e961c4409280110f1e10ec09f838107ce009c07893d3025a046c39c80fd0a3e06840a9801300461f1c018876d019600cc0358111097e067a065c0c9035a04f406587d31386363a09ec993035e053a088c1250026008c09685c7006601ac0f7853b01d22662035d09d213e0f848524033824a008c07180c1213100461f383ef004e049401e93d301fa06840ce812d006601ac3a587c700221c7c3bd86f910c20d32035c3e7007a03f43e44033804e03c401e81a1032e1a3c34b811100d61c041f883e702a61d5418589b1006621849c2838b027a1102035c1110d3a0fcc1f380f1024a00f49e9812d02361ce407e81370342054c009819700461d2c01887c7282222ec09e806b035a264c3bf81af0036053e07181ef033e0c444e14111806210fc1f983e701e2049401e93d3025a046c39c80fd026e06840a98013032e008c3e387c90eda50443a584bd00d606b44c987bb0efe06bc00d80e303de067c31680e9012d01ae02a877f21de1ecc88e405583e6006c0bb909e804f00f407e8741004e0f9c3e44027807a046c09280230062011c0d687490e821cb407881370342054c0098197025a07ac08881af0866009c37681c70f16053c3b3869d00aa09ec03540278efe006c01380e303de13443168240829f1e3c376878b0ed20e12088c11b1326011a078c125007a) (q (ReplayFast.packedGroup 6 0x1d14a19883d1532031c05d96b31b3a01fc094866f003e0a4c07280db02d9007e00481830366004407e85ab022d0056004843908b20faca64811b047e02a40b0818300220054474801f00e2008600c82cf1efd007e0048161030606cc08d8021037623743aa40198486036c14440158152047c0d9810d022608ec30881210432006400a835d06b207248054019817609140ae81310372036c06940159efe3df421384551ef2012c7bb40098012590400a801f0475005600f8027002a006401a801101f2510c0b64015803200d400f802702aa1d2c01180150022021a013c0270046007c00a8019006a002408d8011006e05c402280f90c4604e49e2817b010a064a013c01f004d00dea4887510149009e30b825a8047008c0138121003e044a013c00d0242007c00c80350012004408d810d0c2e04e42be8013004e1d143a897632406205405e402780222b2c02240238242007c00c80350022044c09c93c502aa05b43a5919d2885007e026801f0022008ca2180fd026e005400c80350012046c2fb86c5120604acb74803f002203f4a488329010d007e00880232886007c00a8019006a046c9e3804d0d8a00f41218905000a5d82011c04d002a4e4c01b802300624fc2011c015272600dc00f80110bee008c0d880fd026e006401a811b00de46743a580850485008e0d880fd026e046c00893c302d21a54482814504cd007e07e8015006a002408d8011001e000c00f949100ba0ca402685f7032604ac47b819502d2168c24b8991004d007e00a8019006a002408d8011003e008ca218a75007f090c01ec7512e51008e006811b0022008c30e8f2709920d9c34a8027009a064a013c1b10006003c00680fd026e046c0088127082a23dc752809f1eb9008e0d88003001e003407e813702360044311856900de17dc47b85ab0a8e52fc0328f3504a21354050401f800603f409b8015003200d4008811b021a007c3a288dd0486009c1d2808500dd007e001800f01fa04dc00a80090236004400f8023004e06c42b4806f11ee10543c98a09060a0f2c0ef808500a5009e09b8015003200d400894432cd2090cb0d856880470fe41da85692cd1007e006805b0006003c07e8137003200d4004811b0022007c21d839714621d443c98243009a23dca21401f89921a5434e861d26f200443c685c5022d005600c80350012004408d810d004e04dc07e80152886007c011834b0446188c01e800d1e4e13243468695007e1c04121403f80225244771805d007d00f60138137003e03f401a80110236043401182230c460d2c00493c7007a524477180b9007f4e0c1e5403d804e04dc00f80fd006a004408d810d0046088c31193c7007e0054a21803d2e51008e00f8011002a510c01380fd026e008c00c80350012046c474803d04861d143a588152e4e188c9e392872e51007e0088027009a17dc2a390b90012009c0088035009a17dc2d280490046046c086834b07960f344048043003d01262a4826c8087002413f861f002223f420b83cc807f004400a94430046006401a8009023650fc05483050cd2090c3a2874b0105005601380fd026e008c01a8011023604340d880a7039e07b4006801500f6188c44b85a702c9009e00c80350012046c0088027007e010c3a8815502e25244a7580610b6a4f0c09c8695008a03e402481450c45012607c81cd27ba0f9c1f588bb05d50116a21817a8087002401a8019004e00fc008811b102a010c06294212c0601f421d82e306f205d2021c027001200d400c803f102a046c17286690216055201fc7450e76229c0aa4027806a046c0bc4023806a046c01381790022033409c80272dd2000c00c80350012046c08686e32bca00fc3a8817b0046044a01fc66905ca1d140aa4027add20014004811b002204dc07e802f004e23a4a3f85a7087600f414080450c4500f600c80350022046c08687510102090c1e680852885009e0178137004e5ba400c80350012004408d810d069600f401f87510e924e0c1e6949103da037201fc43b0022043411180030cd217342e283cd049e52b42a381ed01520b9c11b8042807b00441e5402f8022045a013d6e9000a00d40048011004e045c07e81370022046c08685a50b620d2c111862309923c9c34e86950e1a1e3421d837b05d5009eb748019006a0024008811b021a009c017817328fe0e0c25081550e8a1d44172402fadd2000c00c803500120044017837d28fd00be01e861d0b66151c0aa87450e961d4402782e501a22572013c0350022046c0e84019804e00bc00c813903c1006608d8027002200d40048031005e00fc07c83b5002600640a483e700921fcca2a805f05d61d240704049806a009c009801102360434017817f13961214345868f0f1602f200cc011023604342188009024600c4017803f02fe03e41da81b10f26072cb3394550092241c3a494df003100fe0bf822906be15840bc402f823656c409b948b0ace037a013c0112886046c01a810d004e00bc241804d00f2004c4e58431031a4932017c0350022009ca21811b000a000c01d802f026e03f402684810bee1a3426483f70c46169414b8fda805f00fc00180070022046c08681790dc603340b1837d0472012c118402782360044450826b0cde016403c81d080130024013801100e200ba013c02700130024008811b021a) (ReplayFast.packedGroup 5 0x252c3b080092a8e480c3a9403d802203ec01e803f021900f63d0803c807f21141c6403d805e0a7a013c011108a043200bc01100e2009c2458009002e00bc0584017808600fc361975309160024060803d002e00c43f44043807e22842b8803d00c6004a01fc03f043a005201fc0092086122c01f4027807a009a01fc009030e00442fb815b0ae21e9c04b403d8382005201bc1df079601da013cc6b002500963bf893e8047002406a401f91a23b8c09c8104803b04840268104802b007400a809b003e39ec0118de92686386c01a8e7d299259bc21c8db11a0a0b0c64f40238646005404d801107c6005404d93ac803f013400c4015803a390c00a801d0012007c0ed8c170022007405b8211076e00642e38031108a252c6b18de90eda0bf408180752a86341200fc011003a02dc00a80eb0032002464f8021182e04541068e7d09f209c473d4015802a00c400481db0022043400e8e431cde022c6b18c9f076e0844049840105fa1fbc0fd40158022043400e80190b8e0054011940b003e00947378de90c620892012c01d182d008e07680190012004410685f6803f0edc1d88dca803b007408f800903cd00760048011003a0434075820d0022007408680eb003200240118b6f04e2045200ec01d0fa631e404d8021001203b40188c6b01ee30fc07f808f21ba0bec616401d806a10cc00e8021004a00dc00987d301ce007c013403781da008400480d6803b00840128b93003a00d60048106803b00840048c130efe244400e8c110fa61cb40908bf101aa31ac01880f700c6480c056808f1225009e63c8e3d122238fa011c01100422bac08680190b8e2dc4103853b2c3e24f44228b3c804303e4004820d003200444a1401fa816372a00cc00901b10056108820517e100260048051002201c400c8011022e006400a80092b7a04cc07e809b0e9e1d44008811b021a09241258087135656cc1e3808111360d2a00cc0110236043403980150136046c00c8031145e1f4c0d64019823602447be4015802a032c00440158012047c0d9801101fa0064311801f002a07a402690b8802b03f4004811f0366006431180150022007c0248009023e046c0868035009a17dc85c95bd1a960f2c6ce812b0695007e2a385430bed006608d801900fe22ec46e83670d1a1a543808754803303f4004813b00321d2c3e440198012047c0f488e9023600643aa84ed03760d9c0108005093d0066004814707e2047c0f488e90276062c30e80fd0366046c00887412baa2644793873d04f60aec006868b00d2121400c8046802b002421c845907d6532408f9647023608fc05481610306116c008810d002a))) (q (ReplayFast.packedGroup 4 0x4182804d0012002c9eb88b1001f00ec7a9400b80020c1400880710012002a006c0010db600ba005c00b0055000e0178139002201c40108001001a003c0018013002a125438e401580120044a218055041600ca009c003001a0004182802f002201c40048029292216bc02e83ef002a004c10b4015805e000400883cb079a05640fe88088027000400883912abe077a000c0190012004c08f801d00360004450806b12950006004801b005e00440388017002a008c01b8077079a009c000878902110006009801100e2002400a80372b96047c00e80010f2e060404b40238012004c08f801d003600bc00a81b30b4603b401889ab06da019a00dc02f002201c400b80150026002400d810102b6069437b85ad079610f414d401b80361ba401c8700803700bc0088071002e0054009800903a60f2c1e6843d02be572c9f488990f0e1b9c05740158426004e009809b08b60324004801101da4eb421a83c9067603dc9d84013803201340088013288646bc3cd8acb010a5af2009c0250192005400480ed00620834185801300460a7400d4025802a5c3c06480090166087489f4023a43244dc28592208037032400d8025226d007e0048101009a008c008810d2916010444b4017806a1ed401e803f01da002400b802f003e022c985403f8e46) (q (ReplayFast.packedGroup 3 0x400184371256026c0548a7504f2242c11f80f301ea1df4a1d82e0800b000c008809b001201c47fe40038032004403880210012013401781390006001ca218033000a0152003c003005e04e4026801100e20004004843f03d656f408083cb03be074c002c02d1141000e0178139000216bc6a5804d002201c401080092886000c9e193cd0d16068c243812f00765c92001c0210022510c001807100125d5402e9724800700440388021000200241828279000600140ae80b9279a510c0d18757003d00160018001060a00bc026801100e20084004800b288600540198005000e4f5c00782a48017003400380050006) (ReplayFast.packedGroup 0 0x18c6b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36242 : (runProg 6 (evenMask 217) (s36242,get4 s36242 0) p36242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h8 h60 h64 h72 h80 h84 h100 h103 h120 h124 h126 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36242 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R Z6816 u4 4),(R u1 Z18 1)⟩,⟨(R u8 Z786 8),(R Z4338 u103 103),(R Z7407 u80 80),(R u8 Z786 8)⟩,⟨(R u29 Z1502 29),(R Z5151 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),(R Z5662 u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3593,Z6899,(R u65 Z239 65)⟩,⟨(R u93 Z1083 93),(R Z4552 u127 127),Z7539,(R u93 Z1083 93)⟩,⟨(R Z1759 u100 100),(R Z5267 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5838,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z463,Z3763,Z7003,Z463⟩,⟨(R Z1223 u56 56),Z4932,Z7748,(R Z1223 u56 56)⟩,⟨Z1974,(R (R Z5389 u84 84) u127 127),Z1974,Z1974⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6306 u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z581,Z4146,Z7131,Z581⟩,⟨Z1404,(R Z5050 u127 127),Z1404,Z1404⟩,⟨Z2185,Z5523,Z2185,Z2185⟩,⟨(R u60 Z3006 60),(R Z6726 u4 4),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R Z6836 u4 4),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4399,(R Z7430 u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5186 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z5693,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z293,Z3639,(R Z6938 u80 80),Z293⟩,⟨Z1122,(R Z4592 u103 103),Z7614,Z1122⟩,⟨(R Z1817 u103 103),Z5292,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),(R Z6002 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z501,Z3854,Z7029,Z501⟩,⟨Z1304,Z4960,Z7805,Z1304⟩,⟨Z2031,Z5432,Z2031,Z2031⟩,⟨(R u120 Z2773 120),Z6358,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z611,(R Z4186 u127 127),(R Z7190 u80 80),Z611⟩,⟨Z1421,(R Z5077 u84 84),Z1421,Z1421⟩,⟨Z2215,(R Z5546 u100 100),Z2215,Z2215⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6744 u4 4),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R Z6856 u4 4),(R u65 Z71 65)⟩,⟨Z934,(R Z4467 u127 127),(R Z7455 u80 80),Z934⟩,⟨(R Z1604 u127 127),Z5215,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z5727 u103 103),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z343,Z3675,Z6956,Z343⟩,⟨Z1148,(R (R Z4648 u103 103) u127 127),Z7654,Z1148⟩,⟨(R u45 Z1879 45),(R (R Z5330 u84 84) u100 100),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2550 113),Z6066,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z533,Z4052,(R Z7075 u80 80),Z533⟩,⟨Z1343,Z4986,Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z5457,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2869 120),Z6462,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z692,(R Z4224 u103 103),(R Z7295 u80 80),Z692⟩,⟨Z1451,(R Z5101 u127 127),Z1451,Z1451⟩,⟨Z2239,Z5589,Z2239,Z2239⟩,⟨(R u126 Z3202 126),(R Z6768 u4 4),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,(R Z6876 u4 4),(R u65 Z129 65)⟩,⟨Z993,(R Z4516 u100 100),Z7495,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5237 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),(R (R Z5773 u100 100) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z373 8),Z3719,Z6976,(R u8 Z373 8)⟩,⟨Z1195,Z4906,Z7698,Z1195⟩,⟨Z1949,(R Z5358 u84 84),Z1949,Z1949⟩,⟨(R u49 Z2590 49),Z6142,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z558,(R Z4118 u127 127),Z7095,Z558⟩,⟨Z1374,(R Z5014 u100 100),Z1374,Z1374⟩,⟨Z2160,(R Z5483 u103 103),Z2160,Z2160⟩,⟨(R u113 Z2921 113),Z6594,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z748,(R Z4294 u84 84),Z7364,Z748⟩,⟨(R u29 Z1478 29),Z5127,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2257,Z5618,Z2257,Z2257⟩,⟨Z3320,(R (R Z6790 u4 4) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R Z6821 u4 4),(R u65 Z22 65)⟩,⟨Z790,Z4351,(R Z7412 u80 80),Z790⟩,⟨(R u29 Z1508 29),Z5158,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2306 45),(R Z5667 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z251 8),Z3613,Z6910,(R u8 Z251 8)⟩,⟨Z1096,(R (R Z4559 u100 100) u103 103),Z7543,Z1096⟩,⟨Z1763,(R Z5271 u100 100),Z1763,Z1763⟩,⟨(R u49 Z2505 49),(R Z5954 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z478,Z3794,Z7007,Z478⟩,⟨(R u120 Z1242 120),(R Z4939 u84 84),Z7761,(R u120 Z1242 120)⟩,⟨Z1984,(R (R Z5402 u84 84) u127 127),Z1984,Z1984⟩,⟨(R u113 Z2714 113),(R Z6311 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4152 u100 100),Z7139,(R Z589 u4 4)⟩,⟨Z1409,Z5060,Z1409,Z1409⟩,⟨Z2189,Z5527,Z2189,Z2189⟩,⟨Z3045,(R Z6732 u4 4),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R Z6841 u4 4),(R u1 Z43 1)⟩,⟨Z894,(R Z4418 u127 127),(R Z7436 u80 80),Z894⟩,⟨(R u29 Z1564 29),(R Z5197 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),(R (R Z5709 u100 100) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3645,(R Z6942 u80 80),(R Z297 u72 72)⟩,⟨Z1131,Z4604,Z7634,Z1131⟩,⟨Z1823,(R Z5302 u127 127),Z1823,Z1823⟩,⟨Z2522,(R Z6022 u4 4),Z2522,Z2522⟩⟩,⟨⟨Z506,Z3868,Z7056,Z506⟩,⟨Z1321,Z4967,Z7821,Z1321⟩,⟨(R u8 Z2037 8),Z5438,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u126 Z2778 126),Z6374,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4194,(R Z7200 u80 80),(R Z616 u80 80)⟩,⟨Z1425,(R Z5083 u84 84),Z1425,Z1425⟩,⟨Z2220,Z5554,Z2220,Z2220⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R Z6749 u4 4) u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3514,(R Z6861 u4 4),(R u1 Z101 1)⟩,⟨Z960,(R Z4475 u100 100),(R Z7464 u80 80),Z960⟩,⟨(R u64 Z1625 64),Z5222,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u45 Z2383 45),(R Z5737 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3682,Z6961,(R (R Z350 u72 72) u103 103)⟩,⟨Z1167,Z4655,Z7667,Z1167⟩,⟨(R Z1920 u103 103),(R Z5334 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2554 113),Z6090,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z541,Z4064,(R Z7080 u80 80),Z541⟩,⟨Z1349,Z4993,Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R Z5464 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2876 120),Z6487,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z696,Z4236,(R Z7299 u80 80),Z696⟩,⟨(R (R Z1463 u84 84) u124 124),Z5106,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2243,Z5599,Z2243,Z2243⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z6777 u4 4),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3566,Z6887,(R (R Z189 u72 72) u100 100)⟩,⟨Z1000,(R Z4522 u103 103),Z7504,Z1000⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5247,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 Z2449 64),(R Z5789 u103 103),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u8 Z377 8),Z3725,Z6984,(R u8 Z377 8)⟩,⟨Z1199,Z4912,Z7712,Z1199⟩,⟨Z1956,(R (R Z5365 u84 84) u103 103),Z1956,Z1956⟩,⟨(R u113 Z2604 113),Z6202,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z562,Z4123,Z7105,Z562⟩,⟨Z1383,Z5023,Z1383,Z1383⟩,⟨Z2166,Z5494,Z2166,Z2166⟩,⟨(R u113 Z2934 113),(R Z6713 u4 4),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4312 u84 84) u127 127),Z7386,(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),Z5133,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2264,(R (R Z5631 u103 103) u127 127),Z2264,Z2264⟩,⟨Z3328,(R Z6795 u4 4),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R Z6827 u4 4),(R u65 Z26 65)⟩,⟨(R u8 Z794 8),(R Z4368 u127 127),(R Z7421 u80 80),(R u8 Z794 8)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5165 u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2314 109),Z5675,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3617,Z6922,(R u8 Z262 8)⟩,⟨Z1108,(R Z4567 u100 100),Z7567,Z1108⟩,⟨Z1788,Z5278,Z1788,Z1788⟩,⟨(R u113 Z2509 113),(R (R Z5970 u4 4) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z485,Z3813,Z7014,Z485⟩,⟨(R u29 Z1260 29),(R Z4946 u84 84),Z7773,(R u29 Z1260 29)⟩,⟨Z1996,Z5419,Z1996,Z1996⟩,⟨Z2734,(R Z6322 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z594,(R Z4158 u103 103),Z7150,Z594⟩,⟨Z1413,Z5064,Z1413,Z1413⟩,⟨Z2204,(R Z5534 u103 103),Z2204,Z2204⟩,⟨(R Z3049 u124 124),(R Z6736 u4 4),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z6846 u4 4),(R u65 Z63 65)⟩,⟨Z908,Z4427,(R Z7442 u80 80),Z908⟩,⟨(R u29 Z1568 29),(R Z5203 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),(R (R Z5716 u100 100) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3652,Z6947,(R u8 Z308 8)⟩,⟨Z1137,(R Z4623 u103 103),Z7638,Z1137⟩,⟨Z1830,(R Z5316 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2526 49),Z6035,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z510,Z3882,Z7066,Z510⟩,⟨Z1329,(R Z4971 u103 103),Z7840,Z1329⟩,⟨(R u8 Z2045 8),(R Z5446 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2805,Z6414,Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4206,Z7224,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1429 60),Z5090,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2225,(R (R Z5565 u103 103) u127 127),Z2225,Z2225⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z6755 u4 4),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R Z6866 u4 4),(R u65 Z115 65)⟩,⟨Z981,Z4492,(R Z7475 u80 80),Z981⟩,⟨Z1643,Z5226,Z1643,Z1643⟩,⟨(R u45 Z2393 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3688,Z6965,(R u8 Z356 8)⟩,⟨Z1173,(R Z4672 u127 127),Z7680,Z1173⟩,⟨Z1934,(R Z5341 u84 84),Z1934,Z1934⟩,⟨(R u113 Z2558 113),Z6114,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z546,Z4078,Z7085,Z546⟩,⟨Z1356,Z5003,Z1356,Z1356⟩,⟨Z2138,(R Z5468 u100 100),Z2138,Z2138⟩,⟨(R u120 Z2885 120),Z6542,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4254 u84 84),Z7308,(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5114 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2248 60),Z5603,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R (R Z6782 u4 4) u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3572,Z6891,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R Z1013 u4 4),Z4528,Z7509,(R Z1013 u4 4)⟩,⟨Z1723,Z5253,Z1723,Z1723⟩,⟨(R u64 Z2454 64),Z5797,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u1 Z420 1),Z3738,Z6992,(R u1 Z420 1)⟩,⟨Z1203,(R Z4920 u127 127),Z7728,Z1203⟩,⟨Z1963,(R (R Z5372 u84 84) u127 127),Z1963,Z1963⟩,⟨(R u113 Z2614 113),Z6262,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z566,(R Z4128 u84 84),Z7115,Z566⟩,⟨Z1389,(R Z5030 u103 103),Z1389,Z1389⟩,⟨Z2176,Z5510,Z2176,Z2176⟩,⟨(R u126 Z2978 126),(R Z6718 u4 4),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z778,Z4320,(R Z7399 u80 80),Z778⟩,⟨(R u93 Z1490 93),(R Z5140 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2281,(R Z5642 u127 127),Z2281,Z2281⟩,⟨Z3339,(R Z6800 u4 4),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,(R Z6832 u4 4),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4379,(R Z7426 u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z5172,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2319 109),(R Z5682 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z282,Z3632,(R Z6934 u80 80),Z282⟩,⟨Z1117,(R (R Z4586 u100 100) u127 127),Z7573,Z1117⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5285 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2513 113),(R Z5986 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z496,Z3821,Z7020,Z496⟩,⟨(R u93 Z1286 93),Z4955,Z7784,(R u93 Z1286 93)⟩,⟨Z2001,(R Z5423 u103 103),Z2001,Z2001⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6341 u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z601,Z4168,Z7159,Z601⟩,⟨(R u60 Z1417 60),Z5068,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2210,(R Z5541 u127 127),Z2210,Z2210⟩,⟨(R u60 Z3054 60),(R Z6740 u4 4),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R Z6851 u4 4),(R u65 Z67 65)⟩,⟨(R Z930 u84 84),Z4450,(R Z7447 u80 80),(R Z930 u84 84)⟩,⟨(R u93 Z1582 93),Z5211,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z5720,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z315,Z3660,Z6951,Z315⟩,⟨Z1144,(R Z4631 u103 103),Z7645,Z1144⟩,⟨(R Z1843 u4 4),(R Z5321 u84 84),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u49 Z2530 49),Z6047,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z519,Z3886,(R Z7071 u80 80),Z519⟩,⟨Z1333,Z4980,Z1333,Z1333⟩,⟨Z2083,(R Z5453 u127 127),Z2083,Z2083⟩,⟨(R u120 Z2817 120),Z6434,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z671,Z4212,Z7255,Z671⟩,⟨(R u60 Z1433 60),(R Z5094 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2235,(R Z5576 u127 127),Z2235,Z2235⟩,⟨(R u60 Z3076 60),(R Z6759 u4 4),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3538,(R Z6871 u4 4),(R u65 Z125 65)⟩,⟨(R Z986 u84 84),(R Z4510 u127 127),(R Z7486 u80 80),(R Z986 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5230,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2397 45),(R (R Z5762 u100 100) u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z363 8),Z3712,Z6972,(R u8 Z363 8)⟩,⟨Z1180,(R Z4692 u127 127),Z7690,Z1180⟩,⟨Z1945,(R (R Z5353 u84 84) u100 100),Z1945,Z1945⟩,⟨(R u49 Z2586 49),Z6126,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z554,(R Z4092 u103 103),Z7089,Z554⟩,⟨Z1360,Z5007,Z1360,Z1360⟩,⟨Z2156,Z5475,Z2156,Z2156⟩,⟨(R (R u120 Z2890 120) u128 128),Z6570,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z729,(R Z4270 u84 84),Z7330,Z729⟩,⟨(R u29 Z1473 29),Z5120,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2252 60),(R Z5610 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),(R (R Z6786 u4 4) u80 80),(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3578,Z6895,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4534,Z7519,(R u93 Z1070 93)⟩,⟨Z1735,(R Z5260 u103 103),Z1735,Z1735⟩,⟨Z2472,(R Z5818 u103 103),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z446 65),Z3758,Z6996,(R u65 Z446 65)⟩,⟨Z1212,(R Z4927 u100 100),Z7739,Z1212⟩,⟨Z1969,(R (R Z5376 u84 84) u100 100),Z1969,Z1969⟩,⟨Z2626,Z6286,Z2626,Z2626⟩⟩,⟨⟨Z572,Z4139,Z7122,Z572⟩,⟨Z1394,Z5037,Z1394,Z1394⟩,⟨Z2180,Z5514,Z2180,Z2180⟩,⟨(R u126 Z2991 126),(R Z6722 u4 4),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u8 Z782 8),(R Z4331 u100 100),(R Z7403 u80 80),(R u8 Z782 8)⟩,⟨(R u93 Z1496 93),(R Z5147 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R Z5655 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3394,(R Z6809 u4 4),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z6818 u4 4),(R u65 Z19 65)⟩,⟨Z787,Z4344,(R Z7408 u80 80),Z787⟩,⟨(R u29 Z1503 29),(R Z5152 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2302 45),(R Z5663 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z244,Z3594,(R Z6902 u80 80),Z244⟩,⟨(R u93 Z1088 93),(R Z4555 u100 100),Z7540,(R u93 Z1088 93)⟩,⟨(R Z1760 u100 100),(R Z5268 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5842 u127 127),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z471,Z3765,Z7004,Z471⟩,⟨Z1229,(R Z4936 u127 127),Z7752,Z1229⟩,⟨Z1975,(R (R Z5392 u84 84) u103 103),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R Z6307 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z584,Z4147,Z7135,Z584⟩,⟨Z1406,(R Z5057 u84 84),Z1406,Z1406⟩,⟨Z2186,(R Z5524 u103 103),Z2186,Z2186⟩,⟨(R u60 Z3009 60),(R Z6727 u4 4),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z6837 u4 4),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4402,(R Z7432 u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5193 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5697 u127 127),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z294 u72 72),Z3641,(R Z6939 u80 80),(R Z294 u72 72)⟩,⟨Z1124,Z4595,Z7616,Z1124⟩,⟨Z1819,Z5293,Z1819,Z1819⟩,⟨(R u113 Z2518 113),(R Z6006 u4 4),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z502,Z3858,Z7039,Z502⟩,⟨Z1307,Z4961,Z7806,Z1307⟩,⟨Z2032,(R Z5433 u100 100),Z2032,Z2032⟩,⟨(R u126 (R u120 Z2774 120) 126),Z6362,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4187 u127 127),(R Z7191 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1422 60),(R (R Z5078 u84 84) u100 100),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2217,(R (R Z5550 u100 100) u127 127),Z2217,Z2217⟩,⟨(R u60 Z3060 60),(R Z6745 u4 4),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z87,Z3505,(R Z6857 u4 4),Z87⟩,⟨Z936,Z4470,(R Z7457 u80 80),Z936⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨(R u109 Z2364 109),(R (R Z5731 u103 103) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3677,Z6957,(R Z347 u72 72)⟩,⟨Z1154,Z4651,Z7655,Z1154⟩,⟨(R u109 Z1905 109),(R Z5331 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2551 113),Z6070,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z534,Z4056,(R Z7076 u80 80),Z534⟩,⟨Z1344,(R Z4990 u127 127),Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z5458,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2870 120),Z6467,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z693,Z4231,(R Z7296 u80 80),Z693⟩,⟨(R Z1460 u84 84),Z5103,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2240,Z5593,Z2240,Z2240⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z6772 u4 4),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,(R Z6881 u4 4),(R u65 Z130 65)⟩,⟨Z994,Z4518,Z7501,Z994⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5241,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z5774 u100 100),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3721,Z6980,(R u8 (R Z374 u4 4) 8)⟩,⟨Z1196,Z4907,Z7699,Z1196⟩,⟨Z1950,(R (R Z5362 u84 84) u127 127),Z1950,Z1950⟩,⟨(R u49 Z2591 49),Z6146,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z559,(R Z4119 u127 127),Z7096,Z559⟩,⟨Z1380,(R Z5016 u100 100),Z1380,Z1380⟩,⟨Z2161,(R (R Z5487 u103 103) u127 127),Z2161,Z2161⟩,⟨(R u113 Z2927 113),Z6606,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z750,(R Z4295 u84 84),Z7370,Z750⟩,⟨(R u29 Z1479 29),(R Z5128 u100 100),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2258 60),Z5620,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3325,(R (R Z6791 u4 4) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R Z6822 u4 4),(R u65 Z23 65)⟩,⟨(R u8 Z791 8),Z4352,(R Z7416 u80 80),(R u8 Z791 8)⟩,⟨(R u93 Z1527 93),Z5159,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2307 45),(R (R Z5671 u100 100) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z256,Z3614,Z6915,Z256⟩,⟨Z1101,(R (R Z4560 u100 100) u103 103),Z7544,Z1101⟩,⟨Z1765,(R Z5272 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R Z5958 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z480,Z3800,Z7010,Z480⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4940 u84 84),Z7769,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1987,(R Z5403 u84 84),Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R Z6314 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z590 u4 4),Z4154,Z7143,(R Z590 u4 4)⟩,⟨Z1410,Z5061,Z1410,Z1410⟩,⟨Z2197,(R Z5531 u127 127),Z2197,Z2197⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6733 u4 4) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R Z6842 u4 4),(R u1 Z44 1)⟩,⟨Z905,(R Z4420 u127 127),(R Z7437 u80 80),Z905⟩,⟨(R u29 Z1565 29),(R (R Z5198 u84 84) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),(R Z5710 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z298,Z3647,(R Z6943 u80 80),Z298⟩,⟨Z1133,(R Z4618 u127 127),Z7635,Z1133⟩,⟨Z1824,(R Z5306 u127 127),Z1824,Z1824⟩,⟨(R u49 Z2523 49),Z6030,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z507,Z3875,Z7059,Z507⟩,⟨Z1323,Z4968,Z7825,Z1323⟩,⟨(R u8 Z2039 8),(R Z5442 u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u126 Z2780 126),Z6378,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4198,Z7203,(R Z617 u80 80)⟩,⟨(R u60 Z1426 60),(R (R Z5087 u84 84) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2222,(R Z5558 u127 127),Z2222,Z2222⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6752 u4 4),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3527,(R Z6863 u4 4),(R u1 Z102 1)⟩,⟨Z962,(R Z4476 u100 100),(R Z7466 u80 80),Z962⟩,⟨(R u64 Z1626 64),Z5223,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u45 Z2384 45),Z5738,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3683,Z6962,(R (R Z351 u72 72) u103 103)⟩,⟨Z1169,Z4656,Z7668,Z1169⟩,⟨Z1924,(R Z5335 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2555 113),Z6106,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z543,Z4066,Z7082,Z543⟩,⟨Z1353,(R Z4994 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2128 109),(R (R Z5465 u100 100) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2878 120),Z6533,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z714,(R Z4250 u127 127),(R Z7300 u80 80),Z714⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5107 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2244,(R Z5600 u103 103),Z2244,Z2244⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z6779 u4 4) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3568,Z6888,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1002,(R Z4523 u103 103),Z7505,Z1002⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5248 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2451 64),(R Z5790 u103 103),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3733,Z6985,(R u8 (R Z378 u4 4) 8)⟩,⟨Z1200,(R Z4913 u103 103),Z7716,Z1200⟩,⟨Z1957,(R Z5366 u84 84),Z1957,Z1957⟩,⟨(R u113 Z2605 113),(R Z6234 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z563,Z4124,Z7107,Z563⟩,⟨Z1384,Z5024,Z1384,Z1384⟩,⟨Z2170,(R Z5498 u127 127),Z2170,Z2170⟩,⟨(R u113 Z2939 113),(R Z6715 u4 4),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4314,Z7390,(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5137 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2269,Z5633,Z2269,Z2269⟩,⟨Z3333,(R Z6797 u4 4),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R Z6829 u4 4),(R u65 Z27 65)⟩,⟨(R u8 Z795 8),Z4370,(R Z7423 u80 80),(R u8 Z795 8)⟩,⟨(R u93 Z1531 93),(R Z5166 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),(R Z5679 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3618,Z6923,(R u8 Z263 8)⟩,⟨Z1111,(R Z4568 u100 100),Z7568,Z1111⟩,⟨Z1789,Z5279,Z1789,Z1789⟩,⟨(R u113 Z2510 113),(R Z5974 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z486,Z3816,Z7016,Z486⟩,⟨(R u29 Z1261 29),(R Z4947 u84 84),Z7774,(R u29 Z1261 29)⟩,⟨Z1998,Z5420,Z1998,Z1998⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6323 u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z595,(R Z4159 u103 103),Z7152,Z595⟩,⟨Z1414,(R Z5065 u103 103),Z1414,Z1414⟩,⟨Z2205,Z5535,Z2205,Z2205⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6737 u4 4),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R Z6848 u4 4),(R u65 Z64 65)⟩,⟨Z926,(R Z4431 u100 100),(R Z7444 u80 80),Z926⟩,⟨(R u29 Z1569 29),(R (R Z5207 u84 84) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),(R Z5717 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3653,Z6948,(R u8 Z309 8)⟩,⟨Z1140,(R Z4627 u103 103),Z7639,Z1140⟩,⟨Z1832,(R (R Z5317 u84 84) u100 100),Z1832,Z1832⟩,⟨(R u49 Z2527 49),(R Z6042 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z511,Z3883,(R Z7068 u80 80),Z511⟩,⟨Z1330,Z4974,Z7846,Z1330⟩,⟨(R u8 Z2048 8),Z5447,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2807,Z6418,Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4207,Z7235,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1430,Z5091,Z1430,Z1430⟩,⟨Z2229,Z5567,Z2229,Z2229⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6756 u4 4),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,(R Z6867 u4 4),(R u65 Z116 65)⟩,⟨(R Z983 u84 84),Z4494,(R Z7477 u80 80),(R Z983 u84 84)⟩,⟨(R Z1653 u80 80),(R Z5227 u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2394 45),(R Z5754 u100 100),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3707,Z6966,(R u8 Z357 8)⟩,⟨Z1175,Z4675,Z7683,Z1175⟩,⟨Z1936,(R (R Z5342 u84 84) u100 100),Z1936,Z1936⟩,⟨(R u49 Z2576 49),Z6115,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z547,Z4079,Z7086,Z547⟩,⟨Z1357,(R Z5004 u103 103),Z1357,Z1357⟩,⟨Z2145,(R (R Z5472 u100 100) u127 127),Z2145,Z2145⟩,⟨(R (R u120 Z2887 120) u128 128),Z6546,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4258 u84 84),Z7312,(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5117 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2249,(R Z5607 u127 127),Z2249,Z2249⟩,⟨(R u64 (R u60 Z3271 60) 64),(R (R Z6783 u4 4) u80 80),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨Z194,Z3574,Z6892,Z194⟩,⟨(R Z1015 u4 4),Z4531,Z7510,(R Z1015 u4 4)⟩,⟨Z1729,(R Z5257 u127 127),Z1729,Z1729⟩,⟨(R u64 Z2455 64),(R Z5801 u127 127),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,Z6993,(R u65 Z434 65)⟩,⟨(R u8 Z1204 8),Z4922,Z7733,(R u8 Z1204 8)⟩,⟨Z1966,(R (R Z5373 u84 84) u100 100),Z1966,Z1966⟩,⟨(R u113 Z2615 113),Z6266,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z568,Z4130,Z7116,Z568⟩,⟨Z1390,(R Z5031 u103 103),Z1390,Z1390⟩,⟨Z2177,(R Z5511 u100 100),Z2177,Z2177⟩,⟨(R u126 Z2979 126),(R Z6719 u4 4),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u8 Z779 8),Z4322,(R Z7400 u80 80),(R u8 Z779 8)⟩,⟨(R u93 Z1491 93),Z5141,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5646 u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3341,(R Z6801 u4 4),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3452,(R Z6833 u4 4),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4384 u100 100),(R Z7427 u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5173,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2321 109),(R (R Z5686 u103 103) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z290,Z3633,(R Z6935 u80 80),Z290⟩,⟨Z1118,(R (R Z4587 u100 100) u127 127),Z7576,Z1118⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5286 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2514 113),(R Z5990 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z497,Z3823,Z7022,Z497⟩,⟨(R u93 Z1287 93),(R Z4956 u100 100),Z7785,(R u93 Z1287 93)⟩,⟨Z2002,Z5425,Z2002,Z2002⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6342 u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z605,Z4170,Z7165,Z605⟩,⟨Z1418,(R Z5072 u127 127),Z1418,Z1418⟩,⟨Z2211,(R Z5542 u100 100),Z2211,Z2211⟩,⟨(R u60 Z3055 60),(R Z6741 u4 4),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R Z6852 u4 4),(R u65 Z68 65)⟩,⟨(R Z931 u84 84),Z4451,(R Z7451 u80 80),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5212 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),(R Z5724 u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z316,Z3671,Z6953,Z316⟩,⟨Z1145,(R Z4632 u103 103),Z7646,Z1145⟩,⟨(R Z1844 u4 4),(R Z5322 u84 84),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2531 49),Z6054,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z522,Z3890,(R Z7072 u80 80),Z522⟩,⟨Z1335,(R Z4981 u100 100),Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R Z5454 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2820 120),Z6442,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z682,(R Z4215 u100 100),Z7258,Z682⟩,⟨Z1440,Z5095,Z1440,Z1440⟩,⟨Z2236,(R Z5580 u127 127),Z2236,Z2236⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6762 u4 4),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R Z6872 u4 4),(R u65 Z126 65)⟩,⟨Z988,(R Z4511 u127 127),Z7489,Z988⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5234 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2398 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z367 8),Z3715,Z6973,(R u8 Z367 8)⟩,⟨Z1186,(R Z4707 u127 127),Z7691,Z1186⟩,⟨Z1946,(R Z5354 u84 84),Z1946,Z1946⟩,⟨(R u49 Z2587 49),Z6131,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z555,Z4099,Z7091,Z555⟩,⟨Z1368,(R Z5011 u127 127),Z1368,Z1368⟩,⟨Z2157,Z5476,Z2157,Z2157⟩,⟨(R (R u120 Z2891 120) u128 128),Z6574,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z745,(R Z4271 u84 84),Z7332,Z745⟩,⟨(R u29 Z1474 29),Z5121,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2254 60),(R Z5611 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3317,(R (R Z6787 u4 4) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3579,Z6896,(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4535,Z7520,(R u93 Z1076 93)⟩,⟨Z1736,Z5261,Z1736,Z1736⟩,⟨(R Z2482 u128 128),(R (R Z5822 u103 103) u127 127),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z6998,(R u65 Z447 65)⟩,⟨(R u8 Z1213 8),Z4928,Z7743,(R u8 Z1213 8)⟩,⟨Z1971,(R (R Z5377 u84 84) u100 100),Z1971,Z1971⟩,⟨Z2628,(R Z6294 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z575,Z4140,Z7128,Z575⟩,⟨Z1395,(R Z5041 u127 127),Z1395,Z1395⟩,⟨Z2182,Z5516,Z2182,Z2182⟩,⟨(R Z2996 u124 124),(R Z6723 u4 4),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z783,(R Z4332 u100 100),(R Z7404 u80 80),Z783⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5148 u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2298 45),Z5656,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3395,(R Z6811 u4 4),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R Z6819 u4 4),(R u65 Z20 65)⟩,⟨(R u8 Z788 8),Z4347,(R Z7409 u80 80),(R u8 Z788 8)⟩,⟨(R u29 Z1505 29),(R (R Z5156 u100 100) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),(R (R Z5664 u100 100) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z247,Z3595,Z6905,Z247⟩,⟨Z1091,(R Z4556 u100 100),Z7541,Z1091⟩,⟨(R Z1761 u100 100),(R (R Z5269 u100 100) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z5846 u127 127),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z472,Z3773,Z7005,Z472⟩,⟨(R u120 Z1231 120),(R Z4937 u84 84),Z7756,(R u120 Z1231 120)⟩,⟨Z1976,(R (R (R Z5396 u84 84) u103 103) u127 127),Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R Z6309 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z586 u4 4),Z4148,Z7137,(R Z586 u4 4)⟩,⟨Z1407,Z5058,Z1407,Z1407⟩,⟨Z2187,Z5525,Z2187,Z2187⟩,⟨Z3018,(R Z6728 u4 4),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z6839 u4 4),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4403,(R Z7434 u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5194 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,(R Z5701 u127 127),Z2329,Z2329⟩⟩,⟨⟨(R Z295 u72 72),Z3642,(R Z6940 u80 80),(R Z295 u72 72)⟩,⟨Z1125,Z4599,Z7625,Z1125⟩,⟨Z1820,(R Z5297 u127 127),Z1820,Z1820⟩,⟨(R u113 Z2519 113),(R Z6014 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z503,Z3861,(R Z7053 u80 80),Z503⟩,⟨Z1309,(R Z4965 u127 127),Z7810,Z1309⟩,⟨(R u8 Z2034 8),Z5434,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6366,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4188 u127 127),(R Z7192 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1423 60),(R Z5079 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2218,(R Z5551 u103 103),Z2218,Z2218⟩,⟨(R u60 Z3061 60),(R Z6746 u4 4),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z6858 u4 4),Z88⟩,⟨Z941,Z4471,(R Z7459 u80 80),Z941⟩,⟨Z1623,Z5217,Z1623,Z1623⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5732,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3679,Z6959,(R (R Z348 u72 72) u103 103)⟩,⟨Z1155,Z4652,Z7660,Z1155⟩,⟨(R u109 Z1906 109),(R (R Z5332 u84 84) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2552 113),Z6078,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z536,(R Z4058 u84 84),(R Z7077 u80 80),Z536⟩,⟨Z1347,Z4991,Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z5459,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2872 120),Z6470,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z694,Z4234,(R Z7297 u80 80),Z694⟩,⟨(R (R Z1461 u84 84) u124 124),Z5104,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2241,(R Z5597 u127 127),Z2241,Z2241⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z6773 u4 4),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3563,Z6885,Z139⟩,⟨Z996,Z4519,Z7502,Z996⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5242,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R (R Z5778 u100 100) u127 127),Z2435,Z2435⟩⟩,⟨⟨(R u8 (R Z375 u4 4) 8),Z3722,Z6982,(R u8 (R Z375 u4 4) 8)⟩,⟨Z1197,Z4910,Z7705,Z1197⟩,⟨Z1951,(R (R Z5363 u84 84) u100 100),Z1951,Z1951⟩,⟨(R u113 Z2602 113),Z6154,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z560,(R Z4120 u127 127),Z7098,Z560⟩,⟨Z1381,(R (R Z5020 u100 100) u127 127),Z1381,Z1381⟩,⟨Z2162,Z5489,Z2162,Z2162⟩,⟨(R u113 Z2928 113),Z6630,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z767,(R Z4296 u84 84),Z7377,Z767⟩,⟨(R u29 Z1483 29),Z5129,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2261 60),(R Z5624 u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3326,(R Z6793 u4 4),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,(R Z6823 u4 4),(R u65 Z24 65)⟩,⟨(R u8 Z792 8),(R Z4366 u127 127),(R Z7417 u80 80),(R u8 Z792 8)⟩,⟨(R u93 Z1528 93),Z5160,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2312 45),(R Z5672 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z257,Z3615,(R Z6917 u80 80),Z257⟩,⟨Z1102,(R Z4563 u100 100),Z7550,Z1102⟩,⟨Z1770,(R (R Z5276 u100 100) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z5962 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z481,Z3810,Z7011,Z481⟩,⟨Z1254,(R Z4941 u84 84),Z7770,Z1254⟩,⟨Z1990,(R (R Z5407 u84 84) u127 127),Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z6315 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z591 u4 4),Z4155,Z7145,(R Z591 u4 4)⟩,⟨Z1411,Z5062,Z1411,Z1411⟩,⟨Z2198,(R Z5532 u100 100),Z2198,Z2198⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6734 u4 4),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R Z6843 u4 4),(R u1 Z45 1)⟩,⟨Z906,Z4422,(R Z7438 u80 80),Z906⟩,⟨(R u29 Z1566 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),(R Z5711 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3649,(R Z6944 u80 80),(R Z299 u72 72)⟩,⟨Z1134,(R Z4619 u127 127),Z7636,Z1134⟩,⟨Z1826,(R Z5313 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2524 49),Z6033,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z508,Z3880,Z7060,Z508⟩,⟨Z1327,(R Z4969 u100 100),Z7830,Z1327⟩,⟨Z2041,(R Z5444 u100 100),Z2041,Z2041⟩,⟨Z2787,Z6406,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4202,Z7207,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1427,Z5088,Z1427,Z1427⟩,⟨Z2223,(R Z5560 u103 103),Z2223,Z2223⟩,⟨(R u60 Z3066 60),(R Z6753 u4 4),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,(R Z6864 u4 4),(R u1 Z103 1)⟩,⟨Z979,Z4478,(R Z7468 u80 80),Z979⟩,⟨Z1627,Z5224,Z1627,Z1627⟩,⟨(R u45 Z2385 45),(R Z5742 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3684,Z6963,(R Z352 u103 103)⟩,⟨Z1170,(R Z4670 u127 127),Z7669,Z1170⟩,⟨Z1925,(R (R Z5339 u84 84) u127 127),Z1925,Z1925⟩,⟨(R u113 Z2556 113),(R Z6110 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z544,Z4070,Z7083,Z544⟩,⟨Z1354,Z4997,Z1354,Z1354⟩,⟨Z2133,(R Z5466 u100 100),Z2133,Z2133⟩,⟨(R u120 Z2879 120),Z6534,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4251 u127 127),(R Z7301 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5108,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2245 60),Z5601,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 Z3216 64),(R (R Z6780 u4 4) u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3569,Z6889,(R (R Z191 u84 84) u100 100)⟩,⟨Z1004,(R Z4524 u103 103),Z7506,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5250 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u64 Z2452 64),(R Z5791 u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3735,Z6986,(R u8 (R Z379 u4 4) 8)⟩,⟨Z1201,Z4915,Z7721,Z1201⟩,⟨Z1960,(R Z5367 u84 84),Z1960,Z1960⟩,⟨(R u113 Z2612 113),Z6242,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z564,(R Z4126 u84 84),Z7110,Z564⟩,⟨Z1385,(R Z5028 u127 127),Z1385,Z1385⟩,⟨Z2171,(R Z5502 u127 127),Z2171,Z2171⟩,⟨Z2946,(R (R Z6716 u4 4) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z774 u80 80),Z4316,Z7393,(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5138 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2272,(R Z5637 u127 127),Z2272,Z2272⟩,⟨Z3335,(R Z6798 u4 4),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3436,(R Z6830 u4 4),(R u65 Z28 65)⟩,⟨Z796,Z4374,(R Z7424 u80 80),Z796⟩,⟨(R u93 Z1532 93),(R Z5167 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),(R Z5680 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z267,Z3619,(R Z6932 u80 80),Z267⟩,⟨Z1114,(R Z4571 u100 100),Z7571,Z1114⟩,⟨Z1791,Z5280,Z1791,Z1791⟩,⟨(R u113 Z2511 113),(R Z5978 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z488,Z3817,Z7017,Z488⟩,⟨Z1278,(R (R Z4951 u84 84) u127 127),Z7776,Z1278⟩,⟨Z1999,(R Z5421 u100 100),Z1999,Z1999⟩,⟨(R Z2757 u56 56),(R Z6326 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z599,Z4163,Z7154,Z599⟩,⟨Z1415,Z5066,Z1415,Z1415⟩,⟨Z2207,Z5536,Z2207,Z2207⟩,⟨(R Z3051 u127 127),(R Z6738 u4 4),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R Z6849 u4 4),(R u65 Z65 65)⟩,⟨Z927,Z4436,(R Z7445 u80 80),Z927⟩,⟨(R u93 Z1580 93),Z5208,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z5718,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z310 8),Z3656,Z6949,(R u8 Z310 8)⟩,⟨Z1142,(R Z4628 u103 103),Z7641,Z1142⟩,⟨Z1835,(R Z5318 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2528 49),(R Z6043 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z512,Z3884,(R Z7069 u80 80),Z512⟩,⟨Z1331,(R Z4978 u127 127),Z1331,Z1331⟩,⟨(R u120 Z2070 120),Z5448,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2809 u56 56),Z6422,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4210,Z7250,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1431 60),(R Z5092 u100 100),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2230,(R Z5571 u127 127),Z2230,Z2230⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6757 u4 4),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3534,(R Z6869 u4 4),(R u65 Z117 65)⟩,⟨(R Z984 u84 84),Z4495,(R Z7481 u80 80),(R Z984 u84 84)⟩,⟨(R Z1654 u128 128),Z5228,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2395 45),(R Z5756 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z361 8),Z3708,Z6969,(R u8 Z361 8)⟩,⟨Z1177,Z4676,Z7688,Z1177⟩,⟨Z1937,(R Z5347 u84 84),Z1937,Z1937⟩,⟨(R u49 Z2578 49),Z6118,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z550,Z4080,Z7087,Z550⟩,⟨Z1358,Z5005,Z1358,Z1358⟩,⟨Z2151,(R Z5473 u103 103),Z2151,Z2151⟩,⟨(R (R u120 Z2888 120) u128 128),Z6562,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z722,(R Z4262 u84 84),Z7318,Z722⟩,⟨(R u29 Z1471 29),Z5118,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2250 60),(R Z5608 u100 100),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 Z3274 64),(R (R Z6784 u4 4) u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3575,Z6893,(R u1 Z195 1)⟩,⟨Z1042,Z4532,Z7514,Z1042⟩,⟨Z1730,(R Z5258 u100 100),Z1730,Z1730⟩,⟨Z2457,(R Z5806 u127 127),Z2457,Z2457⟩⟩,⟨⟨(R u65 Z440 65),Z3741,Z6994,(R u65 Z440 65)⟩,⟨(R u8 Z1207 8),Z4923,Z7734,(R u8 Z1207 8)⟩,⟨Z1967,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z6270,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z569,Z4132,Z7119,Z569⟩,⟨Z1391,(R (R Z5035 u103 103) u127 127),Z1391,Z1391⟩,⟨Z2178,Z5512,Z2178,Z2178⟩,⟨(R u126 Z2989 126),(R Z6720 u4 4),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z780,Z4326,(R Z7401 u80 80),Z780⟩,⟨(R u93 Z1493 93),Z5142,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2291 u124 124),(R Z5653 u100 100),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3392,(R Z6804 u4 4),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3454,(R Z6834 u4 4),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4386,(R Z7428 u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5177 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2322 109),Z5688,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z291,Z3635,(R Z6936 u80 80),Z291⟩,⟨Z1119,(R (R Z4588 u100 100) u127 127),Z7582,Z1119⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5287 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2515 113),(R Z5994 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z498,Z3825,Z7025,Z498⟩,⟨(R u93 Z1292 93),Z4957,Z7789,(R u93 Z1292 93)⟩,⟨Z2003,Z5426,Z2003,Z2003⟩,⟨(R u120 Z2764 120),(R Z6343 u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z606,Z4171,Z7168,Z606⟩,⟨Z1419,(R Z5073 u84 84),Z1419,Z1419⟩,⟨Z2212,(R (R Z5543 u100 100) u103 103),Z2212,Z2212⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6742 u4 4),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R Z6853 u4 4),(R u65 Z69 65)⟩,⟨(R Z932 u84 84),Z4452,(R Z7453 u80 80),(R Z932 u84 84)⟩,⟨(R u93 Z1591 93),Z5213,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5725 u103 103),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z320,Z3672,Z6954,Z320⟩,⟨Z1146,(R (R Z4646 u103 103) u127 127),Z7647,Z1146⟩,⟨Z1871,(R (R Z5326 u84 84) u127 127),Z1871,Z1871⟩,⟨(R u49 Z2532 49),Z6058,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z530,Z4050,(R Z7073 u80 80),Z530⟩,⟨Z1337,(R Z4983 u103 103),Z1337,Z1337⟩,⟨(R u45 Z2089 45),Z5455,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6450,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z684,Z4218,Z7285,Z684⟩,⟨Z1442,Z5096,Z1442,Z1442⟩,⟨Z2237,Z5587,Z2237,Z2237⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6764 u4 4) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R Z6874 u4 4),(R u65 Z127 65)⟩,⟨Z990,(R Z4512 u127 127),Z7490,Z990⟩,⟨(R (R Z1658 u80 80) u128 128),Z5235,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2409 109),(R (R (R Z5767 u100 100) u103 103) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z368 8),Z3716,Z6974,(R u8 Z368 8)⟩,⟨Z1193,(R Z4708 u127 127),Z7695,Z1193⟩,⟨Z1947,(R (R Z5355 u84 84) u103 103),Z1947,Z1947⟩,⟨(R u49 Z2588 49),Z6134,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z556,Z4103,Z7092,Z556⟩,⟨Z1369,(R Z5012 u100 100),Z1369,Z1369⟩,⟨Z2158,(R Z5480 u127 127),Z2158,Z2158⟩,⟨(R (R u120 Z2892 120) u128 128),Z6578,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z746,(R (R Z4274 u84 84) u100 100),Z7341,Z746⟩,⟨(R u29 Z1476 29),Z5122,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2255,(R Z5612 u100 100),Z2255,Z2255⟩,⟨Z3318,(R (R Z6788 u4 4) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3589,Z6897,(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4536,Z7523,(R u93 Z1077 93)⟩,⟨Z1737,Z5262,Z1737,Z1737⟩,⟨(R Z2483 u80 80),(R (R Z5827 u103 103) u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z455,Z3760,Z6999,Z455⟩,⟨(R u8 Z1215 8),(R Z4929 u103 103),Z7745,(R u8 Z1215 8)⟩,⟨Z1972,(R (R (R Z5381 u84 84) u100 100) u127 127),Z1972,Z1972⟩,⟨(R u60 Z2648 60),(R Z6298 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z577,Z4142,Z7129,Z577⟩,⟨Z1396,Z5042,Z1396,Z1396⟩,⟨Z2183,(R Z5520 u127 127),Z2183,Z2183⟩,⟨Z2999,(R Z6724 u4 4),Z2999,Z2999⟩⟩,⟨⟨Z784,Z4334,(R Z7405 u80 80),Z784⟩,⟨Z1500,(R (R Z5149 u100 100) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z5657,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3397,(R Z6812 u4 4),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R Z6820 u4 4),(R u65 Z21 65)⟩,⟨Z789,Z4350,(R Z7411 u80 80),Z789⟩,⟨(R u29 Z1506 29),(R Z5157 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2304 45),(R Z5666 u100 100),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3596,Z6908,(R u8 Z250 8)⟩,⟨Z1095,(R (R Z4558 u100 100) u103 103),Z7542,Z1095⟩,⟨(R Z1762 u100 100),(R Z5270 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2491 49),(R Z5856 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z475,Z3793,Z7006,Z475⟩,⟨(R u120 Z1236 120),(R Z4938 u84 84),Z7757,(R u120 Z1236 120)⟩,⟨Z1983,(R Z5398 u84 84),Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R Z6310 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z588,(R Z4151 u100 100),Z7138,Z588⟩,⟨Z1408,Z5059,Z1408,Z1408⟩,⟨Z2188,Z5526,Z2188,Z2188⟩,⟨Z3041,(R Z6729 u4 4),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R Z6840 u4 4),(R u1 Z42 1)⟩,⟨Z883,Z4404,(R Z7435 u80 80),Z883⟩,⟨(R u29 Z1557 29),(R Z5196 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),(R Z5708 u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3644,(R Z6941 u80 80),(R Z296 u72 72)⟩,⟨Z1128,Z4603,Z7633,Z1128⟩,⟨Z1821,Z5298,Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R Z6018 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z504,Z3866,Z7054,Z504⟩,⟨Z1316,Z4966,Z7820,Z1316⟩,⟨Z2035,Z5437,Z2035,Z2035⟩,⟨(R u120 Z2776 120),Z6370,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4190 u84 84),(R Z7195 u80 80),(R Z614 u80 80)⟩,⟨Z1424,(R (R Z5080 u84 84) u103 103),Z1424,Z1424⟩,⟨Z2219,Z5552,Z2219,Z2219⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6748 u4 4),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3512,(R Z6860 u4 4),(R u1 Z100 1)⟩,⟨Z959,(R Z4474 u100 100),(R Z7462 u80 80),Z959⟩,⟨(R u64 Z1624 64),(R Z5221 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2382,Z5733,Z2382,Z2382⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3680,Z6960,(R (R Z349 u72 72) u103 103)⟩,⟨Z1158,Z4654,Z7665,Z1158⟩,⟨(R u109 Z1917 109),(R Z5333 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2553 113),Z6081,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z539,Z4062,(R Z7078 u80 80),Z539⟩,⟨Z1348,(R Z4992 u100 100),Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R Z5463 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2873 120),Z6485,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z695,Z4235,(R Z7298 u80 80),Z695⟩,⟨(R Z1462 u124 124),(R Z5105 u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2242,(R Z5598 u100 100),Z2242,Z2242⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z6774 u4 4),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3564,(R Z6886 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z998,Z4520,Z7503,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5246 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2441 64),(R (R Z5782 u100 100) u127 127),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z3724,Z6983,(R u8 (R Z376 u4 4) 8)⟩,⟨Z1198,(R Z4911 u100 100),Z7706,Z1198⟩,⟨Z1954,(R Z5364 u84 84),Z1954,Z1954⟩,⟨(R u113 Z2603 113),Z6162,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z561,Z4122,Z7100,Z561⟩,⟨Z1382,(R Z5021 u103 103),Z1382,Z1382⟩,⟨Z2164,(R Z5493 u127 127),Z2164,Z2164⟩,⟨(R u113 Z2933 113),Z6694,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4310 u84 84) u127 127),Z7381,(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),Z5132,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2262 60),(R Z5627 u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3327,(R Z6794 u4 4),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R Z6824 u4 4),(R u65 Z25 65)⟩,⟨Z793,(R Z4367 u127 127),(R Z7419 u80 80),Z793⟩,⟨(R u93 Z1529 93),(R Z5164 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2313 109),Z5674,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3616,Z6920,(R u8 Z261 8)⟩,⟨Z1107,(R Z4564 u100 100),Z7559,Z1107⟩,⟨Z1772,(R Z5277 u103 103),Z1772,Z1772⟩,⟨(R u113 Z2508 113),(R Z5966 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z483,Z3811,Z7012,Z483⟩,⟨(R u29 Z1255 29),(R (R Z4944 u84 84) u103 103),Z7771,(R u29 Z1255 29)⟩,⟨Z1995,(R (R Z5411 u84 84) u127 127),Z1995,Z1995⟩,⟨(R Z2731 u125 125),(R Z6318 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z593,Z4156,Z7146,Z593⟩,⟨Z1412,(R Z5063 u100 100),Z1412,Z1412⟩,⟨Z2199,Z5533,Z2199,Z2199⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6735 u4 4),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R Z6844 u4 4),(R u65 Z62 65)⟩,⟨Z907,Z4426,(R Z7439 u80 80),Z907⟩,⟨(R u29 Z1567 29),(R Z5202 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),(R Z5712 u100 100),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z300,Z3651,Z6946,Z300⟩,⟨Z1135,(R Z4620 u127 127),Z7637,Z1135⟩,⟨Z1829,(R Z5314 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2525 49),Z6034,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z509,Z3881,Z7061,Z509⟩,⟨Z1328,Z4970,Z7835,Z1328⟩,⟨(R u8 Z2043 8),Z5445,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2801,Z6410,Z2801,Z2801⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4203,Z7212,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1428 60),Z5089,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2224,(R Z5561 u103 103),Z2224,Z2224⟩,⟨(R u60 Z3067 60),(R Z6754 u4 4),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3530,(R Z6865 u4 4),(R u1 Z104 1)⟩,⟨Z980,Z4486,(R Z7472 u80 80),Z980⟩,⟨Z1637,(R Z5225 u100 100),Z1637,Z1637⟩,⟨(R u45 Z2386 45),(R Z5746 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z355 8),Z3686,Z6964,(R u8 Z355 8)⟩,⟨Z1172,(R Z4671 u127 127),Z7671,Z1172⟩,⟨Z1930,(R Z5340 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2557 113),(R Z6111 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z545,Z4074,Z7084,Z545⟩,⟨Z1355,(R Z5002 u100 100),Z1355,Z1355⟩,⟨Z2136,(R Z5467 u100 100),Z2136,Z2136⟩,⟨(R u120 Z2882 120),Z6538,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4252 u127 127),(R Z7305 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),Z5110,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2246,Z5602,Z2246,Z2246⟩,⟨Z3237,(R (R Z6781 u4 4) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3570,Z6890,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1007,Z4527,Z7508,Z1007⟩,⟨Z1712,Z5252,Z1712,Z1712⟩,⟨Z2453,(R (R Z5795 u103 103) u127 127),Z2453,Z2453⟩⟩,⟨⟨(R u1 Z408 1),Z3737,Z6990,(R u1 Z408 1)⟩,⟨Z1202,Z4916,Z7725,Z1202⟩,⟨Z1962,(R Z5368 u84 84),Z1962,Z1962⟩,⟨(R u113 Z2613 113),Z6258,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z565,(R Z4127 u84 84),Z7111,Z565⟩,⟨Z1388,(R Z5029 u103 103),Z1388,Z1388⟩,⟨Z2175,Z5509,Z2175,Z2175⟩,⟨(R u60 Z2962 60),(R Z6717 u4 4),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z776,Z4318,(R Z7398 u80 80),Z776⟩,⟨(R u93 Z1489 93),Z5139,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2275,Z5638,Z2275,Z2275⟩,⟨Z3337,(R Z6799 u4 4),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,(R Z6831 u4 4),(R u65 Z29 65)⟩,⟨(R u8 Z797 8),Z4378,(R Z7425 u80 80),(R u8 Z797 8)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5171 u103 103) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2318 109),(R Z5681 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z281,Z3620,(R Z6933 u80 80),Z281⟩,⟨Z1116,(R Z4572 u100 100),Z7572,Z1116⟩,⟨Z1811,(R Z5284 u127 127),Z1811,Z1811⟩,⟨(R u113 Z2512 113),(R Z5982 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z491,Z3818,Z7019,Z491⟩,⟨(R u93 Z1281 93),Z4952,Z7780,(R u93 Z1281 93)⟩,⟨Z2000,Z5422,Z2000,Z2000⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6334 u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z600,Z4167,Z7156,Z600⟩,⟨Z1416,Z5067,Z1416,Z1416⟩,⟨Z2209,Z5537,Z2209,Z2209⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6739 u4 4),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R Z6850 u4 4),(R u65 Z66 65)⟩,⟨Z929,Z4443,(R Z7446 u80 80),Z929⟩,⟨(R u93 Z1581 93),Z5210,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5719,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z314,Z3658,Z6950,Z314⟩,⟨Z1143,(R Z4630 u103 103),Z7643,Z1143⟩,⟨(R Z1840 u4 4),(R (R Z5319 u84 84) u103 103),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u49 Z2529 49),Z6046,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z518,Z3885,(R Z7070 u80 80),Z518⟩,⟨Z1332,Z4979,Z1332,Z1332⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5449,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R Z2810 u56 56),Z6426,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4211,Z7251,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1432 60),Z5093,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2232,Z5572,Z2232,Z2232⟩,⟨(R u60 Z3072 60),(R Z6758 u4 4),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R Z6870 u4 4),(R u65 Z118 65)⟩,⟨(R Z985 u84 84),Z4496,(R Z7484 u80 80),(R Z985 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5229,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2396 45),(R (R Z5760 u100 100) u127 127),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u8 Z362 8),Z3710,Z6971,(R u8 Z362 8)⟩,⟨Z1179,(R Z4691 u127 127),Z7689,Z1179⟩,⟨Z1943,(R Z5352 u84 84),Z1943,Z1943⟩,⟨(R u49 Z2579 49),Z6122,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z551,(R Z4083 u100 100),Z7088,Z551⟩,⟨Z1359,Z5006,Z1359,Z1359⟩,⟨Z2154,Z5474,Z2154,Z2154⟩,⟨(R u120 Z2889 120),Z6569,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z724,(R Z4266 u84 84),Z7320,Z724⟩,⟨(R u29 Z1472 29),(R Z5119 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2251,(R (R Z5609 u100 100) u103 103),Z2251,Z2251⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z6785 u4 4) u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3577,Z6894,(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z4533,Z7516,(R u29 Z1044 29)⟩,⟨Z1734,Z5259,Z1734,Z1734⟩,⟨Z2466,(R Z5810 u127 127),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z441 65),Z3756,Z6995,(R u65 Z441 65)⟩,⟨(R u8 Z1209 8),Z4926,Z7738,(R u8 Z1209 8)⟩,⟨Z1968,(R (R Z5375 u84 84) u100 100),Z1968,Z1968⟩,⟨(R u113 Z2617 113),Z6278,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z571,Z4134,Z7121,Z571⟩,⟨Z1393,Z5036,Z1393,Z1393⟩,⟨Z2179,(R Z5513 u103 103),Z2179,Z2179⟩,⟨(R u126 Z2990 126),(R Z6721 u4 4),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z781,Z4327,(R Z7402 u80 80),Z781⟩,⟨(R u93 Z1494 93),Z5143,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5654,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3393,(R Z6807 u4 4),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3455,(R Z6835 u4 4),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4387,(R Z7429 u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R Z5182 u127 127),Z1553,Z1553⟩,⟨(R u109 Z2324 109),(R Z5692 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z292,Z3637,(R Z6937 u80 80),Z292⟩,⟨Z1121,(R Z4591 u103 103),Z7605,Z1121⟩,⟨(R Z1815 u100 100),(R (R Z5291 u103 103) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2516 113),(R Z5998 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z499,Z3830,Z7028,Z499⟩,⟨(R u93 Z1293 93),(R Z4958 u103 103),Z7803,(R u93 Z1293 93)⟩,⟨Z2030,(R Z5430 u127 127),Z2030,Z2030⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6350,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z607,Z4172,(R Z7188 u80 80),Z607⟩,⟨(R u60 Z1420 60),(R Z5074 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2214,(R Z5545 u100 100),Z2214,Z2214⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6743 u4 4),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R Z6854 u4 4),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),(R Z4466 u127 127),(R Z7454 u80 80),(R Z933 u84 84)⟩,⟨(R u93 Z1593 93),(R Z5214 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),(R Z5726 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z340,Z3674,Z6955,Z340⟩,⟨Z1147,(R (R Z4647 u103 103) u127 127),Z7653,Z1147⟩,⟨(R u45 Z1873 45),(R Z5329 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2549 113),Z6062,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z531,Z4051,(R Z7074 u80 80),Z531⟩,⟨Z1342,Z4985,Z1342,Z1342⟩,⟨(R u45 Z2090 45),(R Z5456 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2867 120),Z6458,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z686,Z4219,(R Z7293 u80 80),Z686⟩,⟨Z1445,Z5097,Z1445,Z1445⟩,⟨Z2238,(R Z5588 u100 100),Z2238,Z2238⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6767 u4 4),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,(R Z6875 u4 4),(R u65 Z128 65)⟩,⟨Z991,(R Z4515 u100 100),Z7493,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5236,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),(R Z5769 u100 100),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z369 8),Z3718,Z6975,(R u8 Z369 8)⟩,⟨Z1194,Z4904,Z7697,Z1194⟩,⟨Z1948,(R Z5357 u84 84),Z1948,Z1948⟩,⟨(R u49 Z2589 49),Z6138,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z557,Z4104,Z7093,Z557⟩,⟨Z1370,(R (R Z5013 u100 100) u103 103),Z1370,Z1370⟩,⟨Z2159,(R Z5482 u103 103),Z2159,Z2159⟩,⟨Z2893,Z6586,Z2893,Z2893⟩⟩,⟨⟨Z747,(R (R Z4276 u84 84) u100 100),Z7355,Z747⟩,⟨(R u29 Z1477 29),(R Z5126 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2256 60),(R (R Z5616 u100 100) u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3319,(R (R Z6789 u4 4) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3591,Z6898,(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),(R Z4551 u127 127),Z7531,(R u93 Z1082 93)⟩,⟨Z1755,Z5263,Z1755,Z1755⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z5831 u103 103) u127 127),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z459,Z3761,Z7002,Z459⟩,⟨(R u8 Z1218 8),Z4931,Z7746,(R u8 Z1218 8)⟩,⟨Z1973,(R Z5385 u84 84),Z1973,Z1973⟩,⟨(R Z2651 u56 56),(R Z6302 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z578,Z4143,Z7130,Z578⟩,⟨Z1401,(R Z5046 u127 127),Z1401,Z1401⟩,⟨Z2184,(R Z5522 u100 100),Z2184,Z2184⟩,⟨(R u60 Z3005 60),(R Z6725 u4 4),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u8 Z785 8),Z4336,(R Z7406 u80 80),(R u8 Z785 8)⟩,⟨(R u29 Z1501 29),(R Z5150 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2300 45),Z5658,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3412,(R Z6813 u4 4),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36242 ok36242)
