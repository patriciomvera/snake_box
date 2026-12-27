import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s40988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1908953) (lf 9002902895471056437256) (lf 57349)) (node (lf 12282290311) (lf 783715955829489692) (lf 12282290311) (lf 12282290311)) (node (lf 12819292335) (lf 7379481341585722294300) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 936833943771676680) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490004101) (lf 3227913) (lf 9002983967960930648086) (lf 13490004101)) (node (lf 130304007577741) (lf 864791194952532022) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 8264952087519248678956) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190509587) (lf 3506497) (lf 9002947965552190685254) (lf 46731190509587)) (node (lf 8929043885775664726162) (lf 1144037461594194016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 9371900848231422787630) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057823949) (lf 1130517866685792292) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10478164980977407000588) (lf 3178869) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719541) (lf 138550545711156) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 1135017065582280776) (lf 5973401685) (lf 5973401685)) (node (lf 9224480056519836713138) (lf 936857584546742342) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335435) (lf 14020088513050675216444) (lf 9076861010750892507148) (lf 1335435)) (node (lf 15637733513) (lf 774708756708950046) (lf 15637733513) (lf 15637733513)) (node (lf 12953526449) (lf 9298059818845317169180) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 698136016963354636) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887797112474035109892) (lf 3391773) (lf 7674674287159932289060) (lf 9887797112474035109892)) (node (lf 61026049810447) (lf 1135014321366990912) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044953874766045320) (lf 9298059827641410191404) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638257831) (lf 1130512368053829652) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957683957892) (lf 3359055) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 138548935098396) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 8265042163909842763828) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324303) (lf 1130512369261789222) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12819095703) (lf 3473789) (lf 12819095703) (lf 12819095703)) (node (lf 1548467) (lf 117660629778496) (lf 1548467) (lf 1548467)) (node (lf 1008925627905638600) (lf 9298113888429124780108) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16980549861) (lf 972891876976427088) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 9463472261) (lf 2089201) (lf 7674521155976508391444) (lf 9463472261)) (node (lf 1044936280432214152) (lf 918828892922937388) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12027736550504854519879) (lf 7822203200455068467230) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 942187) (lf 1130522263121756172) (lf 942187) (lf 942187))) (node (node (lf 1171471) (lf 3227943) (lf 8560262117887677497380) (lf 1171471)) (node (lf 8781505959783715651726) (lf 954875284275494988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7315496973) (lf 1080962878292787246) (lf 7315496973) (lf 7315496973)) (node (lf 16175145191) (lf 1130494776001740822) (lf 16175145191) (lf 16175145191))) (node (node (lf 118208171532423) (lf 3473755) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508531) (lf 98967589650476) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269854716114) (lf 9298059833138968330294) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144046262788374702) (lf 828759098861748272) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 352291) (lf 13087637548) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 16107798604) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 1135039061855010902) (lf 1826971) (lf 1826971)) (node (lf 13798732086116386390102) (lf 1130537661385048152) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4764917767) (lf 3162371) (lf 9002983966861419020308) (lf 4764917767)) (node (lf 59926672416811) (lf 131953073610798) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047028807) (lf 9298113863140357341214) (lf 7047028807) (lf 7047028807)) (node (lf 8929278100447367282850) (lf 1130493675953225742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206178758790) (lf 3424565) (lf 9076861025044543668262) (lf 783713206178758790)) (node (lf 132504104607919) (lf 1008922875703066708) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028331806735) (lf 7527172397661583638574) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1130534358420930582) (lf 16040943819) (lf 16040943819))) (node (node (lf 5972860937) (lf 3178857) (lf 5972860937) (lf 5972860937)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 9298077853035035983936) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177905) (lf 1107982275759226928) (lf 16175177905) (lf 16175177905))) (node (node (lf 15369281669) (lf 639011) (lf 15369281669) (lf 15369281669)) (node (lf 16980091037) (lf 138552827412566) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 698136016694919176) (lf 6241755165) (lf 6241755165)) (node (lf 2023669) (lf 1130538762238869612) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 155659) (lf 1108019664322756792) (lf 8781623031379431981064) (lf 155659)) (node (lf 127005875364007) (lf 864780749122306076) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 9297942725255005323292) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 972852294557827080) (lf 8523604047) (lf 8523604047))) (node (node (lf 80396297311661228071944203) (lf 3195149) (lf 7674593222366639472676) (lf 80396297311661228071944203)) (node (lf 8707709976289488486564) (lf 131954483052598) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 7084369473998944649260) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 1130538755930636302) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801187861) (lf 3195205) (lf 9076770970644182138950) (lf 46732801187861)) (node (lf 31339638464533) (lf 1144052854756982908) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 9372080992216517935150) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057627309) (lf 1130531060825522212) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10537312397) (lf 3162487) (lf 10537312397) (lf 10537312397)) (node (lf 12953526455) (lf 112162400469046) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 9371900862525073948744) (lf 53332287332425) (lf 53332287332425)) (node (lf 64329148440629) (lf 1044943975603830854) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 7158066364012550996100) (lf 16980549821) (lf 6493992582353198022670) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 918823944785068062) (lf 12416491657) (lf 12416491657)) (node (lf 1630403) (lf 131951864954908) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 1130485979237498892) (lf 1843423) (lf 1843423))) (node (node (lf 112710479093899) (lf 3359007) (lf 7674737337554715590692) (lf 112710479093899)) (node (lf 131403519221931) (lf 918844288233209928) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302214667) (lf 7896125292435443646508) (lf 5302214667) (lf 5302214667)) (node (lf 16577781959) (lf 1130522263658627092) (lf 16577781959) (lf 16577781959))) (node (node (lf 3691241495) (lf 3211601) (lf 3691241495) (lf 3691241495)) (node (lf 103915996881045) (lf 98966650126366) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433491) (lf 918833285265195060) (lf 7852433491) (lf 7852433491)) (node (lf 69826438291503) (lf 1130522264866586662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12953313437) (lf 3383707) (lf 12953313437) (lf 12953313437)) (node (lf 1564851) (lf 139650862661696) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1135039061183922252) (lf 761883) (lf 761883)) (node (lf 16443547829) (lf 1062963871671484496) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074117765) (lf 17114603713) (lf 6493992585651732906004) (lf 11074117765)) (node (lf 7181033515) (lf 131952939393068) (lf 7181033515) (lf 7181033515)) (node (lf 127008023060679) (lf 9297969747952281223198) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 1071941932861472780) (lf 1990885) (lf 1990885))) (node (node (lf 43433863667727) (lf 3162411) (lf 9003056033251550101540) (lf 43433863667727)) (node (lf 35737416622125) (lf 1008918479804039244) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 7527091332868290822190) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241481) (lf 1130504671606538262) (lf 15638241481) (lf 15638241481))) (node (node (lf 963857191810515078) (lf 3375457) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65424767508503) (lf 112161729380396) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 9298077847537477845046) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194349) (lf 936845489918836784) (lf 16175194349) (lf 16175194349))) (node (node (lf 1400995) (lf 12080021539) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 14362001486) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 85221547401228) (lf 2056395) (lf 2056395)) (node (lf 16577880279) (lf 1071984265065775208) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 6789140491931134230550) (lf 11208302727)) (node (lf 26941055082509) (lf 819754099167117364) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 9372080983420424912926) (lf 44535120453641) (lf 44535120453641)) (node (lf 860261) (lf 1130500273023090702) (lf 860261) (lf 860261))) (node (node (lf 5570207763) (lf 3506487) (lf 8560226095687728234544) (lf 5570207763)) (node (lf 16174817457) (lf 1135023667417153620) (lf 16174817457) (lf 16174817457)) (node (lf 61028197523471) (lf 1080973873409228846) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478797) (lf 1130538756467507222) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1261056275651919880) (lf 3309929) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 7010591510958326464662) (lf 123156980039726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 1144019866924728384) (lf 135804116164807) (lf 135804116164807)) (node (lf 8892402629997261095088) (lf 936849887965347896) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8412526040113556504708) (lf 14228676692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 139653010145376) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 698140414741495816) (lf 15101304989) (lf 15101304989)) (node (lf 2023657) (lf 1130538762373087342) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1204357) (lf 1007731) (lf 6051171644292049518604) (lf 1204357)) (node (lf 12416508069) (lf 954852741669879836) (lf 12416508069) (lf 12416508069)) (node (lf 11806208975238779568176) (lf 7527091322972686172188) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114587351) (lf 1062934733338279944) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476787339) (lf 3244303) (lf 9002758795676143108132) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 900825489529700416) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668971721) (lf 7527136367765052981292) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 1130493676355878932) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339626117) (lf 3342661) (lf 8781623070961850581072) (lf 99516339626117)) (node (lf 93089501971846011145191444) (lf 100066027552796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080987069898653896) (lf 7896026217641687826484) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127393965) (lf 1130534359360454692) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14832345229) (lf 3342711) (lf 14832345229) (lf 14832345229)) (node (lf 1515701) (lf 123157516910646) (lf 1515701) (lf 1515701)) (node (lf 123709622509781) (lf 1135039060915486792) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724936101522781798484) (lf 1071965573368102982) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483101701) (lf 14093884496544902398014) (lf 7969732108252646506510) (lf 2483101701)) (node (lf 15637881009) (lf 1135014319085289502) (lf 15637881009) (lf 15637881009)) (node (lf 1459221260487196744) (lf 1144046257217454108) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 15101272273) (lf 1130494775330652172) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552835717) (lf 3178789) (lf 9002902910864219226148) (lf 112711552835717)) (node (lf 96218744414351) (lf 954873085252239432) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 963864884029276204) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 1130533258775068692) (lf 1908841) (lf 1908841))) (node (node (lf 47832446984211) (lf 3391829) (lf 47832446984211) (lf 47832446984211)) (node (lf 6936804533563976614036) (lf 10603839518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385237) (lf 9371864822732938641460) (lf 5973385237) (lf 5973385237)) (node (lf 132507192090799) (lf 1130533259983028262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12886196380) (lf 3506559) (lf 12886196380) (lf 12886196380)) (node (lf 1466539) (lf 117661166649416) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 1135023662652096590) (lf 1827037) (lf 1827037)) (node (lf 134705544077493) (lf 1130537660848177232) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1006706695) (lf 16980517089) (lf 7969732111551181389844) (lf 1006706695)) (node (lf 15772000427) (lf 864786796906020910) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 7527136360068471586846) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990887) (lf 1107970729880502284) (lf 1990887) (lf 1990887))) (node (node (lf 9961593105864873598982) (lf 3457327) (lf 7674638259462424887334) (lf 9961593105864873598982)) (node (lf 1369129474381430828) (lf 1144026468625399884) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062963875027697804) (lf 8264961095818015064110) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175145161) (lf 1130517865746268182) (lf 16175145161) (lf 16175145161))) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 123156845821996) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1135039059707527222) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 1044931880975925296) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10773348923200854310916) (lf 12886237248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107741) (lf 17046683726) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 129752774959212) (lf 6510321749) (lf 6510321749)) (node (lf 17114783927) (lf 1108013062084804712) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 8560027923010472411158) (lf 13355835527)) (node (lf 59926403915789) (lf 954862087988478004) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973352521) (lf 783720898397323308) (lf 5973352521) (lf 5973352521)) (node (lf 7315693605) (lf 1130512367651176462) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3473723) (lf 9076861030542101807152) (lf 12013707411)) (node (lf 7717969971) (lf 131955758227542) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 1080976072432517166) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 1130500274499485732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 237595) (lf 3244397) (lf 237595) (lf 237595)) (node (lf 9076653869361651826838) (lf 100067638165556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1144046259633373248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896979) (lf 1044936279022436408) (lf 7986896979) (lf 7986896979))) (node (node (lf 10846928735012479320070) (lf 15033983072) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523341879) (lf 7526983236581629083676) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 747682759421771784) (lf 16980353229) (lf 16980353229)) (node (lf 16577798329) (lf 7674521149379438624776) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1204359) (lf 2056435) (lf 7674584201973245181964) (lf 1204359)) (node (lf 11879637129) (lf 1134996726765027356) (lf 11879637129) (lf 11879637129)) (node (lf 1441187618913452080) (lf 9298023790048298139676) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 1098963530357309448) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957888523) (lf 3375385) (lf 7969786163542802956324) (lf 24740957888523)) (node (lf 61026184060967) (lf 1008911880586788928) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874766045382) (lf 9371810775139363586092) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 6912794663) (lf 1130500273425743892) (lf 6912794663) (lf 6912794663))) (node (node (lf 810733704834072708) (lf 3293511) (lf 9076861052532334362712) (lf 810733704834072708)) (node (lf 101716973740181) (lf 116558702215196) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151123) (lf 9371765743541136310324) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368015970476) (lf 792724804284579878) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10551960965571011592206) (lf 3375485) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516147) (lf 109964048269376) (lf 516147) (lf 516147)) (node (lf 14564384969) (lf 1135019264605536332) (lf 14564384969) (lf 14564384969)) (node (lf 16980549875) (lf 1107994370387132486) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 106501) (lf 9408965512754617893054) (lf 9076536752677232869390) (lf 106501)) (node (lf 1044936280432230564) (lf 878297596391964716) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1459221260487196676) (lf 1080958479172468766) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 876645) (lf 891797947766325260) (lf 876645) (lf 876645))) (node (node (lf 918828891447050372) (lf 3309861) (lf 8707800041680603316260) (lf 918828891447050372)) (node (lf 131403384938639) (lf 131954818703432) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996941) (lf 1135039059036438572) (lf 5167996941) (lf 5167996941)) (node (lf 1621353597059760200) (lf 1130538756333289492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985488019) (lf 3490135) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 16107421726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 7527172402059630149686) (lf 7852433429) (lf 7852433429)) (node (lf 140203773452463) (lf 1130537658029604902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15033958558) (lf 13087506460) (lf 15033958558) (lf 15033958558)) (node (lf 2056363) (lf 13690847308) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 1144052852273938510) (lf 1810587) (lf 1810587)) (node (lf 69826975260727) (lf 1062968269717995608) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1543626759) (lf 1974465) (lf 9002839851673342902292) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 918829992434565166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 9371864810638310735902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 1130485979371716622) (lf 1925315) (lf 1925315))) (node (node (lf 86871016292486) (lf 3309873) (lf 7969885243834116915238) (lf 86871016292486)) (node (lf 106114751783085) (lf 16107724878) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523139655) (lf 7527136368864564609070) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960491) (lf 1130531059885998102) (lf 7449960491) (lf 7449960491))) (node (node (lf 3825393673) (lf 3228003) (lf 3825393673) (lf 3825393673)) (node (lf 93696104730989123407855638) (lf 98967723868206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 9371846814931498893376) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507191877809) (lf 1071953478740197424) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11611185285) (lf 13423370312) (lf 11611185285) (lf 11611185285)) (node (lf 12685058205) (lf 138552693194836) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 138005219033115) (lf 6241820749) (lf 6241820749)) (node (lf 135805995245751) (lf 1130537662727225452) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7674674279463350894614) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 131954483036212) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973286921) (lf 7379508371979579588652) (lf 5973286921) (lf 5973286921)) (node (lf 15906709733) (lf 1044920335231418382) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 9076770962947600744504) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 1144031966183538774) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632502292552) (lf 963865983540903982) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057873069) (lf 1130512369127571492) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302683) (lf 3244399) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 116560312827956) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 7896125307828606435400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662515) (lf 1071957876786708536) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120685952352403462) (lf 16912769148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 6420241642551826022428) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 828747552714588168) (lf 1826911) (lf 1826911)) (node (lf 2007225) (lf 7674674271766769500168) (lf 2007225) (lf 2007225)))))) (node (node (node (node (node (lf 90117) (lf 1908921) (lf 7969930263337716285448) (lf 90117)) (node (lf 15503646887) (lf 878297595318222876) (lf 15503646887) (lf 15503646887)) (node (lf 12819292319) (lf 7527055294175667142684) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1130517864806744072) (lf 6376054863) (lf 6376054863))) (node (node (lf 109960357789828) (lf 3293449) (lf 9076861016248450646038) (lf 109960357789828)) (node (lf 130304812884133) (lf 900819991971561526) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 1080962878158569516) (lf 57730333745161) (lf 57730333745161)) (node (lf 1099008067021611172) (lf 1098963530759962638) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 3557007381) (lf 3522881) (lf 9076734941847163109446) (lf 3557007381)) (node (lf 1482805) (lf 138554572562556) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 9371909855430677545006) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057823917) (lf 972867689868099620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10478164998020038606868) (lf 3195253) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416639157) (lf 139650057355316) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 1144024264971239496) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 1130517868967493702) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 14020088513050138345532) (lf 6051198666989325418510) (lf 1597579)) (node (lf 12416589989) (lf 878296495940796446) (lf 12416589989) (lf 12416589989)) (node (lf 12953526449) (lf 7896125283639350624284) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401323098192) (lf 1130481581190922252) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9887797121270128132100) (lf 3440925) (lf 7969822192339821985828) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 1144019869408149568) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 9371846803936382615596) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 936833944576983060) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087519248516) (lf 3408207) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973625493) (lf 139648446742556) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1080973873811882036) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 936839992360697894) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14966579351) (lf 3506557) (lf 14966579351) (lf 14966579351)) (node (lf 1548459) (lf 123158187999296) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 9371900864724097204300) (lf 778333) (lf 778333)) (node (lf 16980549845) (lf 1130522267685158992) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10000343173) (lf 2089185) (lf 7969669061156398088212) (lf 10000343173)) (node (lf 1400875) (lf 918841537910636588) (lf 1400875) (lf 1400875)) (node (lf 12027736546106405347334) (lf 1080959578684112926) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13060808272824844976162) (lf 1044920335097200652) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 25840603750411) (lf 3260711) (lf 8707836070477622345764) (lf 25840603750411)) (node (lf 8781505959783715618958) (lf 963882476215304227) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 9297969756748374245422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 792718756635082774) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782210711) (lf 3490139) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930791) (lf 100067101294636) (lf 34638441930791) (lf 34638441930791)) (node (lf 990910679573217428) (lf 9371846809433940754486) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144046262788341934) (lf 1130504673351368752) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 417827) (lf 11677319203) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 138552156323916) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 1144052859924365436) (lf 1728715) (lf 1728715)) (node (lf 13798732086116386390070) (lf 1130538760896692312) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 9076861015148939018260) (lf 4765048839)) (node (lf 24741897609229) (lf 131954482987054) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528713) (lf 1080981568916996126) (lf 4899528713) (lf 4899528713)) (node (lf 1876069) (lf 747682759824424974) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3359031) (lf 9076626843361478115376) (lf 1204243)) (node (lf 12953460909) (lf 1008922877850550356) (lf 12953460909) (lf 12953460909)) (node (lf 61028197556295) (lf 900815588220796974) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 1098963531296833558) (lf 16040943787) (lf 16040943787))) (node (node (lf 5973155861) (lf 3211625) (lf 5973155861) (lf 5973155861)) (node (lf 135801968418967) (lf 11677581358) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 9371864829330008408128) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145169) (lf 1130538758212337712) (lf 16175145169) (lf 16175145169))) (node (node (lf 99517413499013) (lf 1335374) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1130481580922486792) (lf 8389369885) (lf 8389369885)) (node (lf 16577896681) (lf 1099009161364930670) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 9518673074317735018500) (lf 2056315) (lf 9002983960264349253640) (lf 9518673074317735018500)) (node (lf 127005338427527) (lf 878307490923020316) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114325151) (lf 9371729701549977747484) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 1130522262853320712) (lf 6375989279) (lf 6375989279))) (node (node (lf 9597722763) (lf 3244301) (lf 7969741127546529169444) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1135007172595253302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 7379517379178834346028) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 698140415546802196) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626131) (lf 3227973) (lf 9076861042636729712710) (lf 99516339626131)) (node (lf 64325255864357) (lf 1144052856904466556) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 7084369478396991160372) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127590605) (lf 1062939682415673380) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12684861589) (lf 3211639) (lf 12684861589) (lf 12684861589)) (node (lf 1515703) (lf 12214452278) (lf 1515703) (lf 1515703)) (node (lf 6510288981) (lf 8265105225299742343240) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 1130531063107223622) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1089541) (lf 9335178535360133824700) (lf 6789140487533087719438) (lf 1089541)) (node (lf 15637880997) (lf 131951998820382) (lf 15637880997) (lf 15637880997)) (node (lf 1663171) (lf 1080980469271134236) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 738675560435449868) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552835723) (lf 3408159) (lf 7969885242734605287460) (lf 112711552835723)) (node (lf 97318524477583) (lf 109962102161480) (lf 97318524477583) (lf 97318524477583)) (node (lf 12175328513094859710474) (lf 1080976072298299436) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16577781927) (lf 1044920335634071572) (lf 16577781927) (lf 16577781927))) (node (node (lf 5838725143) (lf 3244369) (lf 5838725143) (lf 5838725143)) (node (lf 134702859460773) (lf 105563719991326) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704933397) (lf 7896125296833490157620) (lf 5704933397) (lf 5704933397)) (node (lf 69826438094895) (lf 1044926383417786406) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15100797085) (lf 3408255) (lf 15100797085) (lf 15100797085)) (node (lf 1564843) (lf 112163608428616) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 1144046260438679628) (lf 778323) (lf 778323)) (node (lf 16443416757) (lf 1130533262801600592) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074183301) (lf 2072817) (lf 6789140490831622602772) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 131954482970668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118210990497927) (lf 7527091324072197799966) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 1130534357749841932) (lf 1876163) (lf 1876163))) (node (node (lf 9961448981879698046982) (lf 3309867) (lf 9076843009546522525732) (lf 9961448981879698046982)) (node (lf 1369129474381430828) (lf 131955086876748) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306155323533) (lf 819750794927980590) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908965) (lf 891797948437413910) (lf 1908965) (lf 1908965))) (node (node (lf 963870386419851410) (lf 3408225) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 30239992635415) (lf 11543363628) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716052) (lf 9371864823832450269238) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507192107217) (lf 1130517867491098672) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1466531) (lf 12080930868) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 15033172046) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 137998775836694) (lf 1663131) (lf 1663131)) (node (lf 16577880247) (lf 1130534363923857512) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 7305649325995941199894) (lf 13355786375)) (node (lf 59926672416805) (lf 864790095440904244) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 6641611587432091074604) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 828747553117241358) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422740499) (lf 3277113) (lf 8707800048277673082928) (lf 3422740499)) (node (lf 1080969475564880044) (lf 1144030864524427348) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364644900102929465414) (lf 918829986730311726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478765) (lf 747687708499165220) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1261056277933637652) (lf 3342697) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 9076653869361651925158) (lf 16107552814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 9298113881832055013440) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 1130517868027969592) (lf 1990771) (lf 1990771))) (node (node (lf 1368103) (lf 14362001443) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 16913399932) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 1130485978969063432) (lf 14832804045) (lf 14832804045)) (node (lf 2023641) (lf 7674512142180183867400) (lf 2023641) (lf 2023641))))) (node (node (node (node (lf 1335429) (lf 1007723) (lf 6051198665889813790732) (lf 1335429)) (node (lf 11208532105) (lf 954870333855924252) (lf 11208532105) (lf 11208532105)) (node (lf 1441187619047702584) (lf 7527136358968959959068) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 1130533257969762312) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624270987) (lf 3293455) (lf 6789194542823244169252) (lf 13624270987)) (node (lf 1433647) (lf 900827140743299136) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 864785691690139692) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 747682760227078164) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108525670533) (lf 3162439) (lf 9003056057440805912656) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 105563585773596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 8264961099116549947444) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 1130537657895387172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 121506572181645) (lf 3449251) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581241) (lf 16107618358) (lf 1581241) (lf 1581241)) (node (lf 119311441764553) (lf 1144046260170244168) (lf 119311441764553) (lf 119311441764553)) (node (lf 13724936101522781798452) (lf 1130534361642156102) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 73733) (lf 14093884496544365527102) (lf 8560027918612425900046) (lf 73733)) (node (lf 15637815433) (lf 1144003926154002462) (lf 15637815433) (lf 15637815433)) (node (lf 1459212463857270788) (lf 6420241643651337650206) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1843417) (lf 792718755963994124) (lf 1843417) (lf 1843417))) (node (node (lf 112711552966797) (lf 3195173) (lf 9076689887159191650340) (lf 112711552966797)) (node (lf 131403384971431) (lf 963880284506996808) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 131952938696748) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1621353597059760200) (lf 1071941933398343700) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 30238650327047) (lf 3424597) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857885867424759972) (lf 116558836432926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 1135039059573309492) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192058031) (lf 1071947981182058534) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15033680028) (lf 3539327) (lf 15033680028) (lf 15033680028)) (node (lf 1466523) (lf 16107765832) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 131955757334606) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 1130538760359821392) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543577607) (lf 16980517057) (lf 8560027921910960783380) (lf 1543577607)) (node (lf 11745452171) (lf 900815587817930787) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 1080973872335487006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892547) (lf 698139315632504846) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 3178801) (lf 7969786164642314584102) (lf 96217938911371)) (node (lf 167130062790702) (lf 116561319460942) (lf 167130062790702) (lf 167130062790702)) (node (lf 8707854109071898132620) (lf 1080963977804431406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908937) (lf 972862741730230294) (lf 1908937) (lf 1908937))) (node (node (lf 1543675913) (lf 3539297) (lf 1543675913) (lf 1543675913)) (node (lf 65425170161703) (lf 16107536428) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254295) (lf 900825483825446976) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192074417) (lf 1130531061630828592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10773348927598900822020) (lf 13087801408) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559221) (lf 117661971955796) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 138004682096667) (lf 6510321741) (lf 6510321741)) (node (lf 16577781975) (lf 1130538761970434152) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 9076536757075279380502) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 963869287243235380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 7895990184446622285868) (lf 7047094345) (lf 7047094345)) (node (lf 958565) (lf 936833944174329870) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 3506491) (lf 7674737348549831868472) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 1135024764781297750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 9298077843139431333934) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788191944845590604) (lf 828752501791981604) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 253979) (lf 3309933) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 105565196386356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 9372081002112122585152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395719213236274) (lf 1130531062167699512) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10847144912193109418018) (lf 1966115) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228243487) (lf 1080950782456741916) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1130494775062216712) (lf 14832738461) (lf 14832738461)) (node (lf 16577667257) (lf 7674584199774221926408) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 1335431) (lf 2056427) (lf 7969732107153134878732) (lf 1335431)) (node (lf 15637815463) (lf 1135014318951071772) (lf 15637815463) (lf 15637815463)) (node (lf 12953575601) (lf 9371810766343270563868) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 1130537656016338952) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932939) (lf 3424537) (lf 8560081973902582349860) (lf 42333143932939)) (node (lf 61026184060943) (lf 131954281570368) (lf 61026184060943) (lf 61026184060943)) (node (lf 972891882211819656) (lf 7527172396562072010796) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040927463) (lf 828747553519894548) (lf 16040927463) (lf 16040927463))) (node (node (lf 954848892909928580) (lf 3342663) (lf 9076861061328427384936) (lf 954848892909928580)) (node (lf 99517816152213) (lf 117658213859356) (lf 99517816152213) (lf 99517816152213)) (node (lf 12470512451469814947858) (lf 7379562419573154644020) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 9298226494919463764140) (lf 1130500274633703462) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10551960982613777399830) (lf 3391869) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516139) (lf 112163071557696) (lf 516139) (lf 516139)) (node (lf 123709622493385) (lf 1144026463994495052) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443662549) (lf 1130538759688732742) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483200005) (lf 2089213) (lf 7674638246268285353998) (lf 2483200005)) (node (lf 1044931881714614408) (lf 864785690750451747) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 6641611579735509680158) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 1130512367516958732) (lf 942181) (lf 942181))) (node (node (lf 918828892453707914) (lf 3326245) (lf 8781587017975575740452) (lf 918828892453707914)) (node (lf 7010555477762724118670) (lf 1135017070347386952) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7315529805) (lf 6715425586424339398702) (lf 7315529805) (lf 7315529805)) (node (lf 197919140266056) (lf 738675561106538518) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 118208171532435) (lf 3359067) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 138549069316126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 7822320307239519846454) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374758) (lf 1107976778201088038) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15033958556) (lf 10940039198) (lf 15033958556) (lf 15033958556)) (node (lf 2056347) (lf 116561923440716) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1135039061720793172) (lf 1827027) (lf 1827027)) (node (lf 69826975162455) (lf 1130533263338471512) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 2617368583) (lf 1843393) (lf 7969885233938512265236) (lf 2617368583)) (node (lf 1417261) (lf 918841538044854318) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 131951999172638) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 738668406630473742) (lf 1925283) (lf 1925283))) (node (node (lf 95667109314694) (lf 3326257) (lf 8560181054193896308774) (lf 95667109314694)) (node (lf 132503030849709) (lf 138549404860494) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232238784583) (lf 8265006131814288850990) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040960235) (lf 1062934734277804054) (lf 16040960235) (lf 16040960235))) (node (node (lf 5972877321) (lf 3260771) (lf 5972877321) (lf 5972877321)) (node (lf 101717107859607) (lf 100067235512366) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 918839882334961728) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177961) (lf 1130534360165761072) (lf 16175177961) (lf 16175177961))) (node (node (lf 15369347237) (lf 13690830883) (lf 15369347237) (lf 15369347237)) (node (lf 16980091061) (lf 139652204838996) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 135250333098102) (lf 8389369941) (lf 8389369941)) (node (lf 140204310192311) (lf 1108015258624950299) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1122313) (lf 3383707) (lf 7969822184643240591382) (lf 1122313)) (node (lf 97318390243469) (lf 1135006073083625524) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028745) (lf 7527082324569524437036) (lf 7047028745) (lf 7047028745)) (node (lf 15638241445) (lf 1130531059349127182) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3408193) (lf 9076861034940148318264) (lf 1220629)) (node (lf 12282388627) (lf 131956429054048) (lf 12282388627) (lf 12282388627)) (node (lf 1513254010252525640) (lf 1135002771931119662) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104127639757) (lf 936838887815544859) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269907) (lf 3285391) (lf 1269907) (lf 1269907)) (node (lf 4362543159) (lf 117659824472116) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 1080976074177347656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 1130534360702631992) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282355879) (lf 16913031292) (lf 12282355879) (lf 12282355879)) (node (lf 12953575599) (lf 6641602571436743295004) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 1130504670667014152) (lf 6510338135) (lf 6510338135)) (node (lf 16443580633) (lf 7674737322161552801800) (lf 16443580633) (lf 16443580633)))))) (node (node (node (node (node (lf 155653) (lf 1777849) (lf 8560226073697495678984) (lf 155653)) (node (lf 15503515783) (lf 810737553593761820) (lf 15503515783) (lf 15503515783)) (node (lf 17114325175) (lf 7822203199355556839452) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 972852292208517128) (lf 8523604055) (lf 8523604055))) (node (node (lf 1138699) (lf 3326217) (lf 6789149506826970382372) (lf 1138699)) (node (lf 130303739076749) (lf 900827140072210486) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 9297969755648862617644) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 1130537656418992142) (lf 1892455) (lf 1892455))) (node (node (lf 5704491029) (lf 3547567) (lf 8560262136579375169606) (lf 5704491029)) (node (lf 31339638579237) (lf 138554572824700) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353737) (lf 1135039059170656302) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091597) (lf 1130522264732368932) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10478164998020038606860) (lf 3228021) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12416639157) (lf 105565330604086) (lf 12416639157) (lf 12416639157)) (node (lf 6510288983) (lf 1080980472223924296) (lf 6510288983) (lf 6510288983)) (node (lf 68727329415253) (lf 972886381565771846) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1335443) (lf 114852565098911132447113276) (lf 6051207674188580175886) (lf 1335443)) (node (lf 11879620745) (lf 819744752982736926) (lf 11879620745) (lf 11879620745)) (node (lf 1581241) (lf 9298077833243826683932) (lf 1581241) (lf 1581241)) (node (lf 15101321425) (lf 698139315498287116) (lf 15101321425) (lf 15101321425))) (node (node (lf 81000834017453136196747268) (lf 3490077) (lf 8560118002699601379364) (lf 81000834017453136196747268)) (node (lf 61026049777679) (lf 918844280247222307) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 918828887218683948) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 1130517865612050452) (lf 16040911047) (lf 16040911047))) (node (node (lf 1237015) (lf 3457359) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 94568603549726) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 9298059832039456702516) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 61030076637231) (lf 1130517866820010022) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12819095695) (lf 3539325) (lf 12819095695) (lf 12819095695)) (node (lf 1548443) (lf 16107700288) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 9298122895628379537484) (lf 761939) (lf 761939)) (node (lf 16980549813) (lf 1044949473161969744) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11074084997) (lf 2089153) (lf 9002686729286012026900) (lf 11074084997)) (node (lf 3154485291) (lf 94568939372588) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858438) (lf 9297942726354516951070) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1892581) (lf 1130531059214909452) (lf 1892581) (lf 1892581))) (node (node (lf 43432789794827) (lf 3309863) (lf 8707908128071660404772) (lf 43432789794827)) (node (lf 8781505959233624260750) (lf 963882483530252364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 7084369475098456277038) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908967) (lf 1130500273559961622) (lf 1908967) (lf 1908967))) (node (node (lf 118209782145159) (lf 3539291) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772698647) (lf 105564659515436) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 7896125297933001785398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144045712696983726) (lf 891809493645049904) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1351843) (lf 11678277678) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 139651667968076) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 137997836312584) (lf 2056403) (lf 2056403)) (node (lf 13798700558169410289718) (lf 1062977065811017832) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9597689991) (lf 3195139) (lf 6125057705276382412822) (lf 9597689991)) (node (lf 59926403964941) (lf 1135002774548742190) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933703852103) (lf 1135039058096914462) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 1130494775464869902) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 3408183) (lf 7674737344151785357360) (lf 1543675923)) (node (lf 16174686381) (lf 131955624009812) (lf 16174686381) (lf 16174686381)) (node (lf 43435743043599) (lf 7822320302841473335342) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 1130537656955863062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5973155849) (lf 3228009) (lf 5973155849) (lf 5973155849)) (node (lf 105015642742935) (lf 116559910174766) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 131954280874048) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145137) (lf 891813891691561016) (lf 16175145137) (lf 16175145137))) (node (node (lf 125906229502117) (lf 1597518) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 16107962464) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 698139315229851656) (lf 15101305045) (lf 15101305045)) (node (lf 16577896665) (lf 1130537662861443182) (lf 16577896665) (lf 16577896665))))) (node (node (node (node (lf 1106053) (lf 1024123) (lf 9076770936559321677832) (lf 1106053)) (node (lf 8486322024707295297670) (lf 900827138327379996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 7527082315773431414812) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 1044920334828765192) (lf 8523603999) (lf 8523603999))) (node (node (lf 11476770955) (lf 3162383) (lf 8560036937906308562980) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 1144014371850010678) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 7527091331768779194412) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 1130485979774369812) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670547) (lf 3260741) (lf 8560262142076933308496) (lf 117108525670547)) (node (lf 64325255864341) (lf 94568469331996) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 7379517383576880857140) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127590573) (lf 1130533259848810532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (node (lf 12953526453) (lf 116560447045686) (lf 12953526453) (lf 12953526453)) (node (lf 5973385289) (lf 9298122893429356281928) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300533) (lf 1062958374113345606) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 872488965) (lf 2089087) (lf 7305649321597894688782) (lf 872488965)) (node (lf 15637717129) (lf 131952335372318) (lf 15637717129) (lf 15637717129)) (node (lf 1728707) (lf 9298113862040845713436) (lf 1728707) (lf 1728707)) (node (lf 1843421) (lf 1130493675819008012) (lf 1843421) (lf 1843421))) (node (node (lf 95118293049477) (lf 3440927) (lf 8560181053094384680996) (lf 95118293049477)) (node (lf 131403519221927) (lf 109964249645128) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 9298077842039919706156) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1130531059751780372) (lf 15503777959) (lf 15503777959))) (node (node (lf 5838921751) (lf 3277139) (lf 5838921751) (lf 5838921751)) (node (lf 134702859460757) (lf 109961766567966) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241853525) (lf 1080976072835170356) (lf 6241853525) (lf 6241853525)) (node (lf 13503584176538450182190) (lf 1130531060959739942) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 15101075615) (lf 3441023) (lf 15101075615) (lf 15101075615)) (node (lf 1564827) (lf 13422411848) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 9372081008709192351820) (lf 778315) (lf 778315)) (node (lf 139104664461525) (lf 1071971070926241872) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 738671712145571973) (lf 2072801) (lf 7305649324896429572116) (lf 738671712145571973)) (node (lf 11745468587) (lf 1135001675037114412) (lf 11745468587) (lf 11745468587)) (node (lf 127007083520135) (lf 1080963976730689566) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876131) (lf 1098963530625744908) (lf 1876131) (lf 1876131))) (node (node (lf 9961593097067773902854) (lf 3375405) (lf 9076861023945032040484) (lf 9961593097067773902854)) (node (lf 1369129474381430828) (lf 131955087138892) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062970472298815690) (lf 7822239238048180518958) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16175145161) (lf 1130512368188047382) (lf 16175145161) (lf 16175145161))) (node (node (lf 963870385950048390) (lf 3440993) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65424633258023) (lf 116559775957036) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1080981570527608886) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 972874286937866288) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351717) (lf 13087703092) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 1966158) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 90170356359204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783975) (lf 1099005862830047336) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134610055) (lf 3326211) (lf 7674584207470803320854) (lf 10134610055)) (node (lf 59926672416781) (lf 918833285130780707) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 6715398563727063498796) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 1130504671069667342) (lf 7852630117) (lf 7852630117))) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 8781587024572645507120) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 1144030866671910996) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 7822338317239982850094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429645) (lf 1130494776941264932) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1261056277933637640) (lf 3178861) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9076653869361651925142) (lf 138550143057966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 9371900858127027437632) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913395) (lf 972878684984377400) (lf 7986913395) (lf 7986913395))) (node (node (lf 30239724199943) (lf 14362632278) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309039) (lf 17047617662) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 738675560167014408) (lf 16980353237) (lf 16980353237)) (node (lf 2023609) (lf 6124994647185017716744) (lf 2023609) (lf 2023609))))) (node (node (node (node (lf 1597573) (lf 2072827) (lf 6125057699778824273932) (lf 1597573)) (node (lf 15637733541) (lf 131952335355932) (lf 15637733541) (lf 15637733541)) (node (lf 1441187619047702576) (lf 864776895597117468) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17114587295) (lf 1071941932593037320) (lf 17114587295) (lf 17114587295))) (node (node (lf 7453250302387237781643) (lf 3522835) (lf 7305703376888051138596) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 954868685058244672) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 7822284272944942678060) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 1130494775867523092) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136348821) (lf 3211591) (lf 9076843033735778336848) (lf 117110136348821)) (node (lf 93091568025196665124454420) (lf 109961632350236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1080963978207084596) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 1107975678689460260) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 8117414155484147122316) (lf 3187075) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516157) (lf 138550679928886) (lf 516157) (lf 516157)) (node (lf 14564384981) (lf 9372081006510169096264) (lf 14564384981) (lf 14564384981)) (node (lf 13724904574675183108148) (lf 1098987171132375110) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409392645) (lf 17114783983) (lf 8707601871202370748430) (lf 1409392645)) (node (lf 15637880969) (lf 783720896249823267) (lf 15637880969) (lf 15637880969)) (node (lf 1459221259950292996) (lf 7527046288075924013086) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1843409) (lf 1130500272888872972) (lf 1843409) (lf 1843409))) (node (node (lf 774704907278172292) (lf 3227941) (lf 7969930278730879074340) (lf 774704907278172292)) (node (lf 131403384971407) (lf 1008916280780783688) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 1135001672419491884) (lf 1679437) (lf 1679437)) (node (lf 197919140266084) (lf 1130537656821645332) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 47832447049751) (lf 3359063) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 117658348077086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852499029) (lf 7379562420672666271798) (lf 7852499029) (lf 7852499029)) (node (lf 140203907735727) (lf 1130534359494672422) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 123158188507292) (lf 1597475) (lf 123158188507292) (lf 123158188507292)) (node (lf 2056371) (lf 138551887888456) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 138554572243022) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 1044953871208480856) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 16980385985) (lf 9076536755975767752724) (lf 2617319431)) (node (lf 15772016811) (lf 900815593925050414) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 7896125284738862252062) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892515) (lf 1130484879860072462) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3211569) (lf 7969822193439333613606) (lf 96217938911367)) (node (lf 167130062790700) (lf 117660831105102) (lf 167130062790700) (lf 167130062790700)) (node (lf 1062970472097464460) (lf 9297978763947629002798) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1925227) (lf 1130522263792844822) (lf 1925227) (lf 1925227))) (node (node (lf 3825393685) (lf 3162467) (lf 3825393685) (lf 3825393685)) (node (lf 65424633159703) (lf 138550008840236) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 7896107289032050409536) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175194321) (lf 1062946279485440048) (lf 16175194321) (lf 16175194321))) (node (node (lf 88255274414894044026257412) (lf 13422362659) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 123159530176596) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 130852286586990) (lf 8389402717) (lf 8389402717)) (node (lf 16577781943) (lf 1071986464089030764) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 7305658333195195957270) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 1008905283517022260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416009) (lf 9297942734051098345516) (lf 5436416009) (lf 5436416009)) (node (lf 7852564517) (lf 972862741193359374) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3522875) (lf 7969885253729721565240) (lf 12013723795)) (node (lf 12282405043) (lf 1135024766928781398) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 9371864819434403758126) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429720636300764741676) (lf 1130504672546062372) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 221203) (lf 3162479) (lf 221203) (lf 221203)) (node (lf 1515577) (lf 109963242962996) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 918844280381472840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 1062950677531951160) (lf 16577896691) (lf 16577896691))) (node (node (lf 10847144907794593103878) (lf 1966243) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341871) (lf 9297870667660967264284) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 792718755695558664) (lf 16980353181) (lf 16980353181)) (node (lf 2007273) (lf 7305658325498614562824) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 8560027917512914272268) (lf 1597575)) (node (lf 12416508041) (lf 1144003926019784732) (lf 12416508041) (lf 12416508041)) (node (lf 1581247) (lf 7527172387765978988572) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 1107970729612066824) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217805837) (lf 3490073) (lf 9076590807967389319204) (lf 42334217805837)) (node (lf 25841409253391) (lf 131954483134528) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747592) (lf 900814488709169196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577798375) (lf 1130504671472320532) (lf 16577798375) (lf 16577798375))) (node (node (lf 954862087519248530) (lf 3244363) (lf 9076870070726705397868) (lf 954862087519248530)) (node (lf 134702322573477) (lf 123155772080156) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 7527136372163099492404) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 1130504672680280102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551960982613777399822) (lf 3416479) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124558540946620442) (lf 12885540928) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564368585) (lf 7896161338824648720460) (lf 14564368585) (lf 14564368585)) (node (lf 16443662517) (lf 972891874627551259) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 172037) (lf 17114833137) (lf 7969930266636251168782) (lf 172037)) (node (lf 1044936279761125512) (lf 878307491996762156) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 47834058006599) (lf 6715398556030482104350) (lf 47834058006599) (lf 47834058006599)) (node (lf 827427) (lf 936833944040112140) (lf 827427) (lf 827427))) (node (node (lf 7527046286980775231620) (lf 3162407) (lf 9002947946860493013028) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 1144024269602144328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448781) (lf 7527082325669036064814) (lf 5436448781) (lf 5436448781)) (node (lf 197919140249672) (lf 1130493676490096662) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 118209782145171) (lf 3391835) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 139648580960286) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 8265042165009354391606) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372026984762366017710) (lf 1130538757541249062) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 303139) (lf 13087522846) (lf 303139) (lf 303139)) (node (lf 9224227824150015983770) (lf 117661435084876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 1144046260975550548) (lf 1827019) (lf 1827019)) (node (lf 69826975162423) (lf 1071975468972752984) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 4764852231) (lf 16175079617) (lf 7969930269934786052116) (lf 4764852231)) (node (lf 26941055131685) (lf 107214061289518) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416071) (lf 1134993975838097438) (lf 5436416071) (lf 5436416071)) (node (lf 1990851) (lf 738675560569667598) (lf 1990851) (lf 1990851))) (node (node (lf 95668115988618) (lf 3326259) (lf 7969930279830390702118) (lf 95668115988618)) (node (lf 12953460911) (lf 139651063988302) (lf 12953460911) (lf 12953460911)) (node (lf 61028331806791) (lf 1080969475362652206) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 1130533258909286422) (lf 15906726091) (lf 15906726091))) (node (node (lf 5973155863) (lf 3309923) (lf 5973155863) (lf 5973155863)) (node (lf 135802102669479) (lf 105564793733166) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 7822338327135587500096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 1098975076504469552) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12148056197) (lf 13691543628) (lf 12148056197) (lf 12148056197)) (node (lf 12684992669) (lf 123159664394326) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 698134917183275016) (lf 6241820701) (lf 6241820701)) (node (lf 135805189939383) (lf 1108015261108060268) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1188989884648439812) (lf 3178761) (lf 7969885235038023893014) (lf 1188989884648439812)) (node (lf 130304007577765) (lf 1135014320561684532) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333810761) (lf 810742496161595436) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 1062934733740933134) (lf 16443613413) (lf 16443613413))) (node (node (lf 1946329107) (lf 3440961) (lf 7969930297422576746566) (lf 1946329107)) (node (lf 16308953267) (lf 131956429316192) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791076936) (lf 1144009971320078382) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104127639725) (lf 936838892849070116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 123157382692916) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 963880277192065096) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 1130537659237564472) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745419399) (lf 17046986878) (lf 11745419399) (lf 11745419399)) (node (lf 12953575583) (lf 7084324429206577840156) (lf 12953575583) (lf 12953575583)) (node (lf 6510338127) (lf 891797947497889800) (lf 6510338127) (lf 6510338127)) (node (lf 16443580601) (lf 7969885227341442498568) (lf 16443580601) (lf 16443580601)))))) (node (node (node (node (node (lf 286725) (lf 15638143161) (lf 8560262102494514708488) (lf 286725)) (node (lf 100617059360903) (lf 819744752848519196) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 1080959578549895196) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 972862740790706184) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739467) (lf 3457291) (lf 7305658340891777351716) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1008906383028650038) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 9371756731943835041836) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 1107970730014720014) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704687637) (lf 3178821) (lf 9002983994349209714758) (lf 5704687637)) (node (lf 64324987412517) (lf 139654084190334) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080987069898653896) (lf 1144046258425413678) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104396091565) (lf 1044925283906158628) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 85837127663780156267462668) (lf 3277173) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526455) (lf 109963377180726) (lf 12953526455) (lf 12953526455)) (node (lf 5973401673) (lf 9298113886230101524552) (lf 5973401673) (lf 5973401673)) (node (lf 68727329415221) (lf 1130522267014070342) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1597587) (lf 16980549869) (lf 6125057700878335901710) (lf 1597587)) (node (lf 15637815461) (lf 864780749256523806) (lf 15637815461) (lf 15637815461)) (node (lf 1581233) (lf 9371864809538799108124) (lf 1581233) (lf 1581233)) (node (lf 15101321425) (lf 698140415009931276) (lf 15101321425) (lf 15101321425))) (node (node (lf 95118293049483) (lf 3522845) (lf 9076626836764408348708) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 918844286085726280) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7181295691) (lf 7822338316140471222316) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 972862741596012564) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080563219) (lf 3178833) (lf 2080563219) (lf 2080563219)) (node (lf 134702591025301) (lf 95668115193886) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 9371846808334429126708) (lf 1744981) (lf 1744981)) (node (lf 69826438291535) (lf 972868789379727398) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 8191210140077751713934) (lf 3359103) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056381) (lf 138551351017536) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 9371909871923351961676) (lf 761931) (lf 761931)) (node (lf 16443547861) (lf 1130531063778312272) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000375941) (lf 17114734785) (lf 6125057704176870785044) (lf 10000375941)) (node (lf 7181017131) (lf 107213927071788) (lf 7181017131) (lf 7181017131)) (node (lf 12027736550504854511622) (lf 7527082316872943042590) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1925349) (lf 1062934733606715404) (lf 1925349) (lf 1925349))) (node (node (lf 43433863536651) (lf 3326247) (lf 8781695104366632828964) (lf 43433863536651)) (node (lf 1450033) (lf 1008918477656555596) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 7379517380278345973806) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 828747553654112278) (lf 15638257865) (lf 15638257865))) (node (node (lf 819742003734659206) (lf 3318163) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65424767508519) (lf 109962706092076) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070630109332) (lf 1080976072969388086) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192107241) (lf 1130512369932877872) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368227) (lf 13087653934) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 14227767374) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 85221278965768) (lf 1728667) (lf 1728667)) (node (lf 17114783987) (lf 1130533264412213352) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 6493992586751244533782) (lf 10134560903)) (node (lf 33538393350181) (lf 1144009973803499566) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874311) (lf 1144046257351671838) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 792718756098211854) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422724115) (lf 3424567) (lf 7969930285327948841008) (lf 3422724115)) (node (lf 132504104607917) (lf 1135023665269669972) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232104501263) (lf 7896107279136445759534) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 1107970730551590934) (lf 1941613) (lf 1941613))) (node (node (lf 1261038683465875464) (lf 3260777) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 135801968320663) (lf 117659421818926) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1135012667535769664) (lf 135804250415255) (lf 135804250415255)) (node (lf 16174948529) (lf 1130512370469748792) (lf 16174948529) (lf 16174948529))) (node (node (lf 125906229436549) (lf 14228414548) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 138553498501216) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130484879457419272) (lf 15101305037) (lf 15101305037)) (node (lf 16577896633) (lf 1108016360619688046) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1138821) (lf 1040507) (lf 9076861008551869251592) (lf 1138821)) (node (lf 11879637157) (lf 918823944650850332) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 7379517370382741323804) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 1130531058946473992) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 3211535) (lf 8781397866791225835556) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 1144021519950659638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1080963977670213676) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 738675560972320788) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136283283) (lf 3293509) (lf 8707836094666878156880) (lf 117110136283283)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 7527091336166825705524) (lf 131956429430984) (lf 131956429430984)) (node (lf 130307497500845) (lf 1071946881670430756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12684861581) (lf 3277175) (lf 12684861581) (lf 12684861581)) (node (lf 12953526453) (lf 117659958689846) (lf 12953526453) (lf 12953526453)) (node (lf 6510288969) (lf 9371909869724328706120) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 1130533262130511942) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409359877) (lf 14093884496544902529118) (lf 7674584203072756809742) (lf 1409359877)) (node (lf 12416589961) (lf 1134996726899245086) (lf 12416589961) (lf 12416589961)) (node (lf 5704884297) (lf 1135039057962696732) (lf 5704884297) (lf 5704884297)) (node (lf 15101272273) (lf 747682759690207244) (lf 15101272273) (lf 15101272273))) (node (node (lf 112710479093893) (lf 3490079) (lf 8781541981979301953572) (lf 112710479093893)) (node (lf 131403519221903) (lf 954873083104755784) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980235) (lf 9371864818334892130348) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1062934734143586324) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650327059) (lf 3293523) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322458773) (lf 112160789856286) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852466261) (lf 9298077846437966217268) (lf 7852466261) (lf 7852466261)) (node (lf 13503516619794991923246) (lf 1062940781927301158) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 15101075613) (lf 3473791) (lf 15101075613) (lf 15101075613)) (node (lf 2056383) (lf 116561655005256) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 131955623100494) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 1130534362313244752) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1105927) (lf 2072769) (lf 7674584206371291693076) (lf 1105927)) (node (lf 11611234443) (lf 819750800632234030) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044231) (lf 9297978755151535980574) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925351) (lf 1130537656284774412) (lf 1925351) (lf 1925351))) (node (node (lf 9961593105863866925062) (lf 3457325) (lf 6789194543922755797030) (lf 9961593105863866925062)) (node (lf 167129056133164) (lf 1144026466477916236) (lf 167129056133164) (lf 167129056133164)) (node (lf 990906280989769868) (lf 7896026214343152943150) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974505) (lf 936833944711200790) (lf 1974505) (lf 1974505))) (node (node (lf 963870386419851398) (lf 3490145) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 65424633258007) (lf 117659287601196) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254343) (lf 9371954895824997842998) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194345) (lf 1130522265537675312) (lf 16175194345) (lf 16175194345))) (node (node (lf 10773132750418740527108) (lf 12215148598) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8389107757) (lf 16912449614) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 138004279394331) (lf 1810525) (lf 1810525)) (node (lf 17114783959) (lf 1130537662458789992) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 7969732112650693017622) (lf 11208351879)) (node (lf 33538124849165) (lf 98961281417251) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259986953) (lf 7527055302971760164908) (lf 57729259986953) (lf 57729259986953)) (node (lf 893029) (lf 891797947900542990) (lf 893029) (lf 893029))) (node (node (lf 10134659219) (lf 3391803) (lf 8781623053369664536624) (lf 10134659219)) (node (lf 3691421747) (lf 1008923975214694486) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 7896125293534955274286) (lf 1712209) (lf 1712209)) (node (lf 68726792429613) (lf 792723704772952100) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269787) (lf 3195245) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 139649654702126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 9371909865326282195008) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852679219) (lf 1130522266074546232) (lf 7852679219) (lf 7852679219))) (node (node (lf 56628540203047) (lf 15033720928) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309023) (lf 139654889193596) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 1130493675550572552) (lf 14832803997) (lf 14832803997)) (node (lf 16577798361) (lf 7305586267904576503816) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 1138823) (lf 2089211) (lf 7305649320498383061004) (lf 1138823)) (node (lf 12416589991) (lf 131954482839580) (lf 12416589991) (lf 12416589991)) (node (lf 1441187619047669808) (lf 7822284264148849655836) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3277079) (lf 7674638258362913259556) (lf 1155085)) (node (lf 26941189316623) (lf 963875884313002048) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 9298023798844391161900) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 792718756500865044) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136283269) (lf 3227975) (lf 9076861048134287851600) (lf 117110136283269)) (node (lf 101716973740197) (lf 10469621788) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718232147) (lf 9297978767246163886132) (lf 7718232147) (lf 7718232147)) (node (lf 8855504637150434525356) (lf 1130538757407031332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 139650191573046) (lf 499763) (lf 499763)) (node (lf 15101272279) (lf 131955086180428) (lf 15101272279) (lf 15101272279)) (node (lf 112434676543674628493180980) (lf 1130537660177088582) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 2483134469) (lf 17114718431) (lf 8781388847497343172622) (lf 2483134469)) (node (lf 828759099600830600) (lf 783720904101576748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1459221260487163908) (lf 7895981169550786134046) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 843877) (lf 828747552983023628) (lf 843877) (lf 843877))) (node (node (lf 918820095354028164) (lf 3260709) (lf 8560226089090658467876) (lf 918820095354028164)) (node (lf 131404458746023) (lf 131954817695779) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448843) (lf 9298113870836938735660) (lf 5436448843) (lf 5436448843)) (node (lf 1621353597059760200) (lf 1107970730417373204) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84023517546408279781031942) (lf 3424599) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 123155906297886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820693) (lf 7527136373262611120182) (lf 6241820693) (lf 6241820693)) (node (lf 140203773485231) (lf 1098969578946330662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 123158188507292) (lf 10940022812) (lf 123158188507292) (lf 123158188507292)) (node (lf 1400987) (lf 139651399532616) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 139654083887182) (lf 2056413) (lf 2056413)) (node (lf 69826975260759) (lf 1130531064315183192) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4764803079) (lf 1974497) (lf 7674674278363839266836) (lf 4764803079)) (node (lf 15771984011) (lf 900827139535339566) (lf 15771984011) (lf 15771984011)) (node (lf 8486466154191170060422) (lf 9298077834343338311710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 698140415144149006) (lf 1990891) (lf 1990891))) (node (node (lf 783713206178758790) (lf 3244337) (lf 8560118003799113007142) (lf 783713206178758790)) (node (lf 11879702701) (lf 123158389325902) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472298815628) (lf 9371765740242601426990) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7449976939) (lf 1044920335768289302) (lf 7449976939) (lf 7449976939))) (node (node (lf 5972877333) (lf 3195235) (lf 5972877333) (lf 5972877333)) (node (lf 93694038668630720082395158) (lf 139649520484396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907527) (lf 1080973874617188416) (lf 65427317907527) (lf 65427317907527)) (node (lf 16175194289) (lf 1130533260654116912) (lf 16175194289) (lf 16175194289))) (node (node (lf 12148121765) (lf 13423108168) (lf 12148121765) (lf 12148121765)) (node (lf 12685058221) (lf 16107864148) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 138005084799003) (lf 6510321693) (lf 6510321693)) (node (lf 16577650871) (lf 1099008061853302892) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 7969741119849947774998) (lf 13356032135)) (node (lf 97318390292621) (lf 131953476263988) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047159881) (lf 9371729710346070769708) (lf 7047159881) (lf 7047159881)) (node (lf 827429) (lf 1130522263255973902) (lf 827429) (lf 827429))) (node (node (lf 14161207443) (lf 3350935) (lf 7969930289725995352120) (lf 14161207443)) (node (lf 12148170899) (lf 1144031964036055126) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 954858784151945262) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 891802896575283236) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1286299) (lf 3211631) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 12080234548) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 7822338331533634011208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662547) (lf 1130533261190987832) (lf 16443662547) (lf 16443662547))) (node (node (lf 10847144912192639614982) (lf 1966275) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341855) (lf 9371657643955939688476) (lf 8523341855) (lf 8523341855)) (node (lf 9298167940976408625308) (lf 1130500272620437512) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2007257) (lf 7674638242969750470664) (lf 2007257) (lf 2007257))))) (node (node (node (node (lf 1204363) (lf 14020088513050675347548) (lf 7969930265536739541004) (lf 1204363)) (node (lf 15637880999) (lf 1144021518205829148) (lf 15637880999) (lf 15637880999)) (node (lf 1581245) (lf 7822320292945868685340) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 1130538755527983112) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887652997285959254020) (lf 3375389) (lf 7305739405685070168100) (lf 9887652997285959254020)) (node (lf 61026049810471) (lf 1135012670153392192) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258696) (lf 7822320301741961707564) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257863) (lf 891797948303196180) (lf 15638257863) (lf 15638257863))) (node (node (lf 954862087049461892) (lf 3457357) (lf 9076897092324469669996) (lf 954862087049461892)) (node (lf 134702322573461) (lf 16107405340) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 7527172400960118521908) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 891803996086911014) (lf 1957999) (lf 1957999))) (node (node (lf 10671546511) (lf 3441021) (lf 10671546511) (lf 10671546511)) (node (lf 1564861) (lf 116561118134336) (lf 1564861) (lf 1564861)) (node (lf 15101272265) (lf 1080980472492359756) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576213) (lf 972891879123910736) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 303109) (lf 17114833089) (lf 9076861011850404134926) (lf 303109)) (node (lf 1044936280432230536) (lf 918828887084204067) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 56630687899719) (lf 783713201815928862) (lf 56630687899719) (lf 56630687899719)) (node (lf 942183) (lf 972862741059141644) (lf 942183) (lf 942183))) (node (node (lf 918828892453707908) (lf 3211559) (lf 9076734923155465437220) (lf 918828892453707908)) (node (lf 8781442908838841073806) (lf 112163272900684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 7822230230848925761582) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 747682760361295894) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 100615985488007) (lf 3440987) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796967) (lf 95669054717996) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206549) (lf 1080973873946099766) (lf 134705007206549) (lf 134705007206549)) (node (lf 1080995317913796782) (lf 828759092217905179) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 319523) (lf 11544059948) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 123158993305676) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 9372081013107238862932) (lf 2056415) (lf 2056415)) (node (lf 69826975031351) (lf 1130534362850115672) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617434119) (lf 1144052859925168320) (lf 8560226080294565445652) (lf 2617434119)) (node (lf 26941055131661) (lf 954870335063883822) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286983) (lf 1080980469405351966) (lf 5973286983) (lf 5973286983)) (node (lf 1990819) (lf 738668412469018638) (lf 1990819) (lf 1990819))) (node (node (lf 95668115988614) (lf 3391797) (lf 8781623047872106397734) (lf 95668115988614)) (node (lf 16174686383) (lf 963886881576763476) (lf 16174686383) (lf 16174686383)) (node (lf 44535523106831) (lf 9371810776238875213870) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 1071941933532561430) (lf 15906726059) (lf 15906726059))) (node (node (lf 3825377289) (lf 3342691) (lf 3825377289) (lf 3825377289)) (node (lf 135802102669463) (lf 109962840309806) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1080976073640476736) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175177937) (lf 1130537658700693552) (lf 16175177937) (lf 16175177937))) (node (node (lf 15369412773) (lf 13691805772) (lf 15369412773) (lf 15369412773)) (node (lf 16980091053) (lf 16107880534) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1130480481410842632) (lf 8389369933) (lf 8389369933)) (node (lf 9372058511608756486326) (lf 1108015258960576620) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13490004103) (lf 3211529) (lf 7969930271034297679894) (lf 13490004103)) (node (lf 103915728511117) (lf 1144013272338382900) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852041) (lf 7822230229749414133804) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 1071941932995690510) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004465171) (lf 3473729) (lf 8560226107782356140102) (lf 29139004465171)) (node (lf 16308920467) (lf 1135030262339436640) (lf 16308920467) (lf 16308920467)) (node (lf 1513262256791060552) (lf 1080980470479093806) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 130307900154029) (lf 936838890701586468) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (node (lf 1405158271937331252) (lf 16107601972) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348821) (lf 131954817744968) (lf 53332287348821) (lf 53332287348821)) (node (lf 16309182643) (lf 1130538758749208632) (lf 16309182643) (lf 16309182643))) (node (node (lf 15503581351) (lf 17047249022) (lf 15503581351) (lf 15503581351)) (node (lf 17114341567) (lf 7527046286976412385308) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 1130512367248523272) (lf 8523620447) (lf 8523620447)) (node (lf 16443449529) (lf 8560181037701221892104) (lf 16443449529) (lf 16443449529)))))))
set_option maxRecDepth 524288 in
private def p40988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ab2957c47b006649bc4b1815902be265c836904f1212062421b8527017d4ab60ac906ca5570c9c08f52a9928e2312953c6650d714a9635187df0cae1d12951c6b92543485c4b0529f853207d294ec6730a5e10da2ddd02f0af3067c0a545778aee16ec2bc529b80ee466a94cc51d0ae94a5e2988436a52b0d5493c529391ee25ac35a529188b64a3e33486b8a51b00c40169018a5171a542ac8444a49b011c00f808d249a0ef21d4c94711050dc6354806b08ad0dbe1b783a906e14a260209260a50f0164043800aa40b06f49025279837e49e2942d22b0d754a0e39f88410e894a060df829703ea032c93fc8c111232634448527d8aca115a93dc011001a051a93cc68d00be07da228c42908a149de03884548677077408b833786760e8419b52758c2615d2939c6430f82255c4cb898a829f0f141df83c11909052e0a78019029549c61f4860123ed1c7607781188e331c743238718919f25f4467526f8d161ae2936c40106d149ae0778148a4d323dc4b541d1837a00dc13881d0a4cf03bc08f5265822a0cd2931c08b01ad498604580b8a4bf03bc0458028a4bb071c106c6ab041947ce1fd91f2a4b7036c127808b051d23d61ce890511e949663098570935b0d644d688e79326239a92bc81722a5495604580b6a4a705f40bb80b6a4a3265c4c1524f81160362926c3190231492e0e4824f0051489e02b9226a4930d1c0fb524785261cfa922c01b0cc1490e34c8442a483018c22247978cea07543cb923f916e261e4bd8986a47b0bd41de523b874a0edc1435239838e1a9c33050db80aa015c86d52378e8221f291ac29716c522ce03e88b32467265c43f523192ca48be4c688d6a45b1adc0fa922b8e822582914c99511a5489e221922580fa244c4ca887ca44712042338dfea443093415d521f9efa0c2475a4933932624ca3bdc66110321dec2e6521d873a23e44d488ec93370f9c2084871933621c490dc94b0c3948662ea881ea42f265448952158b72172c2675213837a0742908c0670105483e15d873e8eef20643bb520d8cd211cc21a520b911622d2904c73f240f09341de47778eee1732902c3090cd600ec0e952038cd211dc35c40bf81de046a05dc0bb001e02fa8fbd1f70c3948062f584cea3ff05cc1f78129033547f60b983f3019206728eac3e723a91e7e3d6879f0cc147ee1e786f1104547e630f91f7882a47d64a78951120147ce12682d9058121ce2e885890c31048e2ae8873115904760b8861d0a66060a004c11d0022048a002c009000a12f405048678016219c43251f18dc212ca8f4c07523d147be30f883323db449c4a451eb9326226a8f4c4290ade1aa422c51e7881220e28f2c66b03a146ce21491b2a3c71cfc36d828ea3c3158c22b463b8f8a18ec35c51df833e052400f80d88bd306e42f481b0a35f00048d751dd85fa0ef28edc7ab1011476621484870d3e115a8ebc2f506d5474e0cf91d301ad47561e28414a3a7007c0a451d1932a25828e7c633037146ae0bb91aaa39b03bc0a64839902e20e2475c97b11d546e621491b8a39714742e651c9a38a1ae24bac99512e9471e7408e7f0b9947168de8962a387251c48751c1833e051c8dfc01f01ad46f64cb88b2a377067c06e51b98aca121422951b7890e46d634f91a6a36715942428456a36303bc4d7c04b065e047a45dc19f135d21be43788ba812b05f404a51af8cd21ae48d6d167086d024e04980d8a35717341d38194a35310a422951a7885211528d2c6ad0579466e214919aa3470c7434087790f65463e0ec80289153463c45451a18e3e0b0243dc87b1151207e406881e935f036400f8146924b26bc492519f8db61cea8b6c68922d9467640b820d0d4e1aac41c519b8d5a11528ccc1c70419465e07a8146a32b03bc0a35193849a0b5c160519182fe06ea8c7c9a912914636089810d0051462e2f58542a3131aa48c3c42908b146168bb861ea30710a43568458a303071c356820ca2ff179c28084cea2fb242c445c98d111524864d4892092e326344b8517b932e242249ac9a9126945e6450894a90eb21d4492487b90f6252430f5177a25e252a49cc951127121ce439893691d324e44a888e8a2eb243c4a388b8a2e70f548a851718da612828b7c8e11326228a8b6c0010cd245ae21a91698d72459e484899712c545960bc817d01b1458e36d8714a2c323844c9899ea2bf093415e515d8ca2195c39d515b8c8a191c39d51598832268a8abc0970dce45428aac1170a95454e0e481cb07794546126828ca29f20541ef87111055240e4068902a29b44dc20948c991f622864ce88a090c7218c464824aa297075c8a4c3d7050d32861e283c11941237e4ce88dea28f10ac21685cca28b27644eb8028898f131c2e651438a2a15728a0c0fb0f06151289fc07508a944f617a913b849a0f5c1de513982e2178c0c15137a25e23ea89acbad01922cb2481c5e310411d0e4588741932a22f206fc7410c9e1d0a06ec0dd002e037a43cc8791205255643189550c8526be4be89ae91a325f4468513381de00a2898c51d0a8944be4ce899aa25b23e4895c9a9115144a64d888af92a222ba893c9a9134d449604b828c914b0f5c1444877882a269c4d488f8883321dc452441788320e5420b512382e2175c1e181828c4705cc30083e90335188631185a30c4144861bd83e5082d) (ReplayFast.packedGroup 6 0x152c8e6833d06b642240df92ad03ed49362a58885249a23dc844896b25b31a3494752c3921e152c92690890d1a4a4485f9295255b231c47b896b25ee1ae2948c7f3121d49369ad890f9fe64284487804f00a6014497e906c921f152c850924d217e1a2489f92d9121e1ab48449249118e23dc4b586b90cce4bba487d13f00ea493485f929108523fcc22b815f209e00cc487928ca49b0c8484b8ff3249a01540298051211241b481782ab0419493689f92911fe6152c0af8159209e41b403a80ef029a0cf41b386690066422492681bf0d1a4c340fb5291a27e10a419090971fe6152c44292ad11ee013c02a805300a225ac844906d205e1ab41558457041a42fc3449290a55b44fc2148321212e152c442888311ee251c4b588c5255a01d496190bf0d12492494890890d5a115a961c54b0d524d4494886870d1a42ec9619088a6cb06fc0fb5327837e1a3499352f78cce4bda89fd0a9227e3fcc02b9303806601f289fd0a9227e152c44288f712d64c0a9adc321042e425a981d2c925ef1ffc85e52c3855a083295cc1bf26760a9496152af8d464b8a946d2bf249944fe2a590a11fe6015c96c913f11ee22140af904f249a011c95f9303255d4936946807ca27f4d6c2a5420d80e6071c1b3820c93231a340df81f7118e23dc31dc96b132218ea190d3651fe644fc95c854d25ee42a4214854b09060b1c3588f011dfa08ec0e3807702b641b42b7835b217e1a240b0904f01de46540d0819f205e01449b5807d00564a340148189249a0c8438e536b8a9622149b4c8f712d6480a97bc54b09061a2c02b84451232244c4a3899512d221f496492f721794b069608ff2a573152c7f9913f058e1ac49b2823b2572056c836807306b647329b3c55108894d967f992c1227d4a7e0df929ea27f44fc85a53638b5e24de49b8993127d4d8634692c6a6bf023c2e652ada55a3fca9aec6690d0e1ada9adc96b25924bbe3fb90bca593199c93752b18db620d439d52698dba173289fc54b058e1ac44028240921f152c344845b2592243c4a38969252142de8b3926e92ef221493486b68a974bbc2a5845b216e1a7c214913f256242dc3fe90bd0fe242fc3b689770d2e201c85a81bf00be154c1aa87c5131e25ec46181f6a6b3231c32188f712bd49f603a927ca6af1a7c9a9c42926a544fe89f906ca6a310a403a856f08ad25de85b92ef0d3e10a42a5845b26a242224abc6d70e5e190c4bb899712ad4d562f58544a5634bbc85b869f0a96116c21492b100d611529a9c45b08a94ac68508ff325de4ac49a952d780aa1a5c96b5353a5de152c22d91b5216d4d4603b8454a3df17fc8f7534d881a06c24b7c99712dd4bbe854854b216e4bbc403934ca5df42a49a8854b216a42dc2368ff32142088484480630d324d4c85f854f068e492446388f713221f143b692eea6a71fa485b5351900242da9a7c6730a721e529a6d0b508da08d47f9488d932a22324bcc98d12f14d2e136866f09824c7a9a4d229059d4d1e22d8082a65706fc9955311833e0522983c06326214bb699b904e91db26a4476839ca5b341b485081591fe5152e85b92d90a9601d4035906d1fe64c1c40392eca60f01ac7f98075260d4d163658660a68712d498d534187ae0ce2963c1bf258d4cfe059811aa6671544999533d8cf21b6c3a38716a5934c0c964533b8d2213a422153338d324ccc99cc34525954cde0218082a66b209c38953238da6020a97ac0830086055482752d9a5b23fcc85b854b08521a7c2478454a5af49243b687c525ea231a943c7d706dd152e96c8ff3216e200c94345478a8e16cc2a55287a152088484490a1100242d496b886d80c64c8a432c7d70aed07e634c8063037e021c14b928710da21ac43288f7128e265c48d88c5111e11140fc813501954cce9548444a6234b2c924833d262242fa998c443265f033c4488916a65b170c2de8570a65707d41699229a45222f2994c041010518f631e8637264f0d140fb53038a7a4c0a992c38d03610c66190831907794c8e95d92a924914c860cf9194a49306fc92450b9886a130485c531f8dae1bd298ec32700114c6e0c480b6a4fb1a7c214848b24f94c660cf80d8a62f194c32a8028a62b0d5494592cb25534aa448c5313833e493a988c56702994c3e0cf9262a61b22fc4cb890902b2057c836904f01de011c0c492c902354c2e0fa93098526036a8f0c4290d3a122c8f05307a55a4282982c189008e02da981c67321794c063e38660a5ff015c95d52fda05e057c82792fb833e49aa97cc74725c54bde03e816502b60584015928d214241b48278189064e1c7296cd2d9216d4bd647b8990a5e7265c4ab8642a5e326544c452ef8fea42f296cc801216a059496c42778116036a046c0470312023413b80b4a5db056c85a52eb884e06e2974c1bf00aa492634b9248a5cf1b6c38b52e5806610da971c6db0e7d4b863a3869b0e7d4b7e2a692dd867a053296dc7470e7d4b6640190a0a5af1fa485f52d5906a037a969c8a111554b4612a83bca46748cc48452cf80664a72966c69f0852122c22a52cb837e1a640fb52c98a4e10da963c29703e94b1614980e0a587246495481f4a583059485052bf83124af602380bea5771a542a78444a5274a4c463427f84fe09dc1de52b982c2413a95bc12d08894ad60c481baa56745ec48a52b180ea)) (q (ReplayFast.packedGroup 6 0x4cea780c06325953bf623692fe931310a493b41d18ce207424a1c063248524de21591f09213182c8fe490380ea46e246bc075236503e60bd80f88f0320643c0425983920962259c42b096506560bb819483d307140f446e590361b9222bc42908ad0c060e583008a4b10b429241a782f2069a415c815105522f61e889028ed71aa49a845bb80ee46022a5c5f1229d116602e8063204d0a461d883ab06d504de14890a90b76018c844805d205e3fcc09b806708b222ec29fc14303f6037222ccff3052242a42dd805d205e477c09b44558a3a15c2148cff3026e019c148821d21424c1c10c854b23d242fc34486ad085211642a6866908b61ae44b1896112ca265c4ca898d1212262446b84550f8a0cf41bd918105260b4c84b4455826e0a4435684291fe6019c22c856d0ad647a485f821d21424c1c24690b502c6413c07781c7008600a42a5866908b63bf4780876b0eda42f422a85cd0962023c33090190cfa00e485c4455831a14fc05f44538eda1e52148c54b1fe6114c24690b508b6422434681bf026e019c49b9203209e258c4b08997132a242445e845521420a4400081f5052608bc84b8297205e4aac06d44558a9619a422d868d037e04dc8f490bf068e4a440f9805b052646ec8174453a11210a47f9813700ce114c22a85650caa1a9485a90bb20da42842a5868d08523fcc09b8067128640bc23b9203126e258c8278997008603bc48492ab005141b67f9813700ce058c97649438a961a340df805b054a4ab40fa48c788ee24da31cc6390e5d0a4609b80ef1fe6010c2a58669128507de34681bf251a07da09bcff320da04dc03488c7214205548279337118e4284836815d216a3fcc22d848d227a0184854428b85160e8c14848c79fe6087409bd06d21124bd409b90b502ae413c2a58ff300be08bc84b8137216a1a340df92c1205e0a5c0fa88c711ee25ac901854aa58316ec7f9804300d6152c34681bf0106116c33486b712c625844cb8995121222f498592ab9fe6010c2a58669003e022c80c8039128710dc94e8527255642f2479c5af073a23cc4a151cf88ee4b0244bc6a9234d04de7f9805f0b7601ac2a5848d06e242fc1aa9279118625ec44b935b25da039409b8197084a473a9adcff3091a01ac214854d08a54bd6836908900be4d6c22d90a11fe6422402f85bb00d64bd29add13d216a41b40ae90a0a60f1ab47f992fd80d6469a97bc03d258149360c48119003e02d289ecff30b76152c97e8371217e1a2489e930721764934844922d25ed4c1e246806b25671a948d3524d891a01ac8cd51d18d124a3494a513d8a963fcc2dd8371217e1a2424692fd00d64284948919b21110dc624684290ac60dc277dc6db0e25260e95984428b773fcc4c190b50b7644f48278163045e428244cc68b26d6474493745bb8a9642a44c190b508d644f48278163214216ec4ca896125921fe485e45bb930642d444c854b212e3bec83690a908d606fc34585baa27b3fcc44c854b1df641b403390a90d16260c85a846b01de4dac4ca8eff92c21aea77dc54b2152260c85a846b1132057448993152142199c85f87e72179260e4028982922706fc345926f12c2265445e8913256e07da66dc4012279260e854854b08c2152c44c90a125fa15f4854868b1dfe3bec983929124de413c0aa852a9133152c8548461113123ce4a888f291333fcc8448983043a413c8508899216a05749b4906c91331fac44c49a781de4d6a44cc899217d226e181811e913342a482792fd0a9649bc4b0899512264a2c836868b088a15347f9806901de053419e89890fee42f43b687c30a9642a4345904f25fa49bc4b08995122611142a68ff300d241b4077814d03f620b4836854b21521a2c22184450c0615342be8ff300f63bfc8ef863302d240bc44c889b267626a44c990bb134e253406f88330c4221641f583f519b5260e7f99089043a42a48508163216a493485f90a102c642d42a590a90fee42f418692c90eda258c4cb8983269d4dbe47b88c6a6db101c0dc536b837e22f448981f725bf4b7c2225369a16a42a407793691232251c4b4854b0d16480a9b4cff300d2152c235868b088a4aec2a690bf26b70d9c0a6530d80864842983d2fd1fe6152c34586b912c2265445e932720da019c0779306a5fb19a42a552f7845e425a977c06501054b0e00780daa45b06fc14c922c8b7722f448981f703ea111419e82970a9a16ea8f3c61123cd24de01e920322ce4b02295c03d12c625844cb89951212244c21a8437088a110c29b852b0c0612942d789370ab94a46924928da4561ae28efc06723bd493601e854b0cd21a2c35c8963132e242421b85390fca42f289fc4a1234d3fce7f9854b08f60c82498c077234d220e4ce893086433fcc89f908900aa152c89f90890d1a0c8485a8ff32522413c926906d0a9619a4019920312c625a44cb89471212220c21b8527251944fe9ad913ea58319a494b52ada6d2231a948c321216a05847f9524d864242d40ad8ff2a27f0c8496090b48eef1ddc2e680f70a4926460c4890f884e06ea190c321212e3fcc2a5913f121e15342b18565217e41b40298159214249344c89290a49b0d54948463b8d1218ea487c321212e3fcc487924d00aa4a4610b9088a49b243c89f8ff30a964b0c836924d252242fc34492ad209e00bc03e52ad80ea) (q (ReplayFast.packedGroup 6 0x10c4486917b130e258c3ca863f2405223e02d868d111e19a4976833d029a1ae400f80ef12c6260c828917b007a4832447c05b02c619a444792ec850310cc21b84b50976198c86282810e9a4b9a80dc4e1230e1a948474983896a12ec05c82812185223e4c6833d029a03bc8f49054800b41a403f845b026e001444792f72036260c843501b837e406a97bd017202a47f6827866920db485c4b0926ea037021c02d9315007241b2447d0ad211a407402d808709be413c8aa8917067a22440a5819701990016117906900fe116c09b848d000a03bc935814d032e0cf48fe901b211a407402d80870072223c06690bf89c2461c35290c6911f223c448917b118210d431b9364a037406c97b9014a03719a4849917b12c61ae4809c685230d00160029013217d00168459051203643040df805b006a021c84989071216218444580fd0009404e0b190472026414c34690a0a5ef016c97651fda3fa12f402d901d25db19a40fb50bfa10a412e852868d209541b684989070e8221849b280e325b941a609b906d20d242fc034822120661aec4b1917b2652424c80844ff8c2e12d427f50bfa0d2088409b906d20d201a44d3922d217d47c608780f8a27b199c35c50bfa15a4ca480b86bb12c642e68bd9093807244f2834d06d217241a48499291205a409c34c902500be08d48158941118a2464222855123e1424e834906d217204dc99c9092a17b19cc21b5093846a4bdc26f92ed212642140ae8801217d424e02e90bd2146424a97bc235252241ac84f880125ed4ce61199069a0d24ce411c90b920da40941c58b86a67341a481990b920da4094813805f045e1af48155069a55241b409b9069175a137c8569087212a4cce3469285236541a6954906d217204dc117906900b24ccc26f90ad210e427c35ed3270e821af2999d06d175941a6117813720d6419483484df22aa0dec2138b98a38319a44c74b87976204b45c3400b8016033a836d1c1100241b298ac68d0d3242b28e0c13725524702985c12b171d425e14b9096a0db41b409b530792324bfe0958446a5ef057485552ed80ba4bb483252f58d16110c95086baa5db42f483350a3868a4552825d04b214a231c85152d785ee03e2665ccf9026a332a965c6370869002e448800aa583150c95cc5c3099d260e34584df00ba00e44c1913c9afb15446be52ad9256242a839d07120d241cc832866900b62632836d06d00d62674238847321811af64b086bb8d7a18dc35d52ab92c21aca857c4e109be42ba954c06b23514a46035899ca503278c27a89eea4ff18540d35277895e0252926cef71df21732921c345068e41ca8fdc86b118947c64009030a3a712f421a514f886a18dc22150b980ce4844008814d067a05240cb91f123a626740218041005604dc1198221046a47ec8a784df21724044813902b097a3c0445f816322f640c42198527020a16840d58b14a29f40b480b9095229e421a8fdcbad23e3019c8e9899d026e2004836514f810e016c14b914ea3cb218448351d3a42201040158067026e474c8f891fb206640b4808868b23ca44f28fdd1f1026e019c9088041002205348e9804323f648b626f8baca3fb12f480a51fb805642b480b904d010e12f489e890b11160284081810516ea2ebc1c187ab067547c603391a8a3cb459c94751d3a352470622e8473215946b69478669007a46b28dcc68b088546ce02d9360a33b1a340fa51818d4a115a068c05b052e07d493f80d0a2ab250c9548f00a29f032c93f81f0a27b12f490650bf88b240c484c908b217b1a6414b9089a112250a85dc6cb0fde1fec3c08660a17311648249023208e42d6827869921530a5c84450a1897a00e43349169241940de26f84dd206d425e067927f03e9422648d936f03e941b6238845d215526a619e814a934f1ab422b499d8d3e115a08ec5d702391dde8a38776932f01948d3499580b64a023cbc1bd0f2d264e023924c931f1a34916498d8d1a4a424bfc691257125f6031933292f701b48e0495f80da474a45dc06d117525760e3919c92b701cc4d3495988d64b224a8c05126c1253e1a392d6928f0154963463d80be18f24a2c063262925060319338927f06f48f2493d901a47ea49dc5eb22a9060e0b88182833b05cc0ce4825901a20920eac1bd03a9073e0de81ce83a706f40e9418582e206120c3c171030d06060b88180833705cc0cd419982e606620f8c1bf03e107d60df81f483e706fc0f94831901e20c2417c80f105d20864068820904720344114833901e20ca482c47725ed03b648280ec914f241445348f792a2253a44ec95111390bce47b82f291b723dc46d488591ee221228dc9470a3521ae4a3886a9233251c48c4893928e224a044c97d0111247e4be891e8ee7264c3b948e19326238244ac99d112921a64ce8868919726a446548e39352238a443c97b110d24be4bd898e89572634255492b931a24aa444c997111121864ca88608ee725fc3b9464392be190a496c95d0c8524764ad864291e3256432145af928a16ba477c93f0b5d23764a085ae919724ec2d74895927a16ba28dc92f0a35221e496851a89572474255439d91e20e72434c8ef07390bce46e82f28497232c12540ed912a03b2044c8870111002e434800a90c32184005486b90d6002a827c69900c640be26f8442a0331a942284ff380ba) (ReplayFast.packedGroup 6 0x89444dd0cd09af00fc21b81d30a4e226a268c4d10b6a135a818c74120523c0400f92dca05b1a6403181bf0e82485c8148f01088a02140988860a0571a64031829909ba422277fc03d1dfd40a634c8063204b1d04811d30903e940763848768a02f19a485b9092a0230ae472fc6a72331396e01480d705f614de201836c896f109c0db40cd8a4e0c0c004400580c24d9a001c003000a41a409b9051205a033425b44fd92c61aea25bd02500c2116c110821d010240cc815815d20621aec4b1896122f6485c849928b202240e42ce815520460624004811b05ee007c05a83d70fca0cca066c00320a240b472d8e5f000a01a4834845b026e088410c8081206640a434586bb12c625844b2917b242e48bc4958537206219a48499011019a167495f9023007a483425a84bb206a12dc14981fb059e053412d801f017112de353874925c5033609b9037019a110c27e84fb000217ec2e984b7086e145483245378afa126227fc58b17a5033609b90371791000e0028221000a087409b906720d2116c00284ff0a6e0cb409b845b09be429480b8bc9179a167400184bb0e924312001c4df00ba41ac80e84fb2096249c001803d111a414c06692bf025641c2835c039097a412a832c61d209b22544a5504b89f624a4493917b242e453a80bd09b218e419414d837b16c607ec5c5495b80ba3fcc14d932e8a6f14dc85290c109fe04dc26f800502ba41c45e4854f02c6432c4ad90528a6f04dc27f84df00ba41a422d92f489ff001410e90690a6e15f4825848d000a01a422d8137211a41ac3538219212a1aec4b1917b2126405c020845b0d762594917909f0b3a13fc19e91990526259e1bd82d289ff116c35d896322f6424c80b896711d62594495908b209a0624004811b0606007c1bf931b081a13fa845c45b211542368348537091a15f4825845b026e1aec4b1896522f624ac84984fb202e12d4020908b209a062498d801f0b3a046a845c6bb12c645ec334803d211610dc344853921661f94858508ba35a14e43fb90b08a6f00140349069026e14dc83586a7230e126227fc4ff0375421e42c81ba8a6f41a422d813720a242b435d8965125613f429b90aaa10b09543305073a2ce1aea835d183215d419e10c8004a0cb2e7442c8bcca0ab0a6c5b15051800a01a48c1504ba09642b424b90aaa097123424790c0a0931eac2a0504789be2f22817c6170371409e9569092a03719bc043803904da028c8be8434a02b150408f50138976483277fc5310865260e20283bc8c7f185c0d945378b0a2f2226dc8a12245038e352918681a3017c993408d864e1502002d0690da641a409b8005011a116c819908d21360a54856848d218201fc85f823901c641c406886970fda432a068c05b258e034484b88bf000645ec94e90c909b61f9c86544db86aa0e2c985429580b642d2071c07f202640cc85f908d213608e406881970716052a046c005047241a409b808d08b60a540719027205a017c334891281c70164071908709b3137c97a40e3a66642544a287ed01c50a5603f845b091a0a54813866923a21fb481c4295852a406c84586bb12c625948bd892b120a424c27e9047202a185c0c4842503750a56999866923a21fb484e408d800a41a4046813681c7016c85990b52139023611c807f08b6023431f8e5f1cb640948139029205a06fc34684590d76258c4b0917b0e82485c78081f51286111419e829509b2136c8e6814d2046038c849803d235a219c29b85150112237231fc63f266647f484a408d80fe020422d848d011a409481390310d1a19a4463902301de473419e838303ee047c29391ae811b0234832901b21161aec4b1896522f624ac849890509fa40548238617239a0e1c95a408da6664264346805b0cd2480c46381f712c20cf43a091b320ce47348244005a0d2116c09b822f000a0234819908d214a3bfc4c190ac9dff137c8514983845e1234860815d214924360c48008811b0014117906908b60234813902b00be1af2046c00520d201fc09b808d121a1a143459187210d2436334805908b61ae44b09217121a40bc843490d845e4214246815d21150236046822f0cd21a3403f845b0d7247444b090a7242e413c8c4909e811b016422d86bc800b08bc834807f08b604dc0028e5f1cb64094813903320561a34046902d08b212642be8669131a07dc19e814d01de408c447c52b0d710236346807f08b6123481888c72406408c4b180ef22f60534849833d20224bb48d78527257d0016834845b026e00148389065011a41ac827921712c209fa140c66924dd09fe22d86ba811b08bc03f845b231241ca002c22f20d201fc040845b026e0014046849904fe42b484690a509be0174827897f22aa2454863833d068e45ec0a690cb01de414c01e82810a721f94864427f826e18fc98a805b04fe053419e928526c909fe02d8137003e05ec07a80ef250a4d9419e814b04fe413c90b8efe84ff3be48268669007a1ae44b181a122f609fc21a84b5017118fe843832d89be017497a408d800a08bc834807f0102116c246808d210a429402d8669209603bc0a6833d03ed023609b808d2182058c82980ef24d6062408c814d03420bd48f4836a811b223c7758eed2116058c334904701de49ac95f8189023202340a681a10a4e0c0c17a83bd04fe0cb405d9091096a)))) (q (q (ReplayFast.packedGroup 6 0x117414a50a5a546110a851c065011640a280bc473202d423e01b8269242541b6836908f2235427e01e830903a5426e0318067092e43c4041800f0056011402090cd204209a49099025a04a22c2845c05f068a4d92836c49721e241b487081270d1a426c885806b091a19a435a89610e82422c02f9083213b1594954508b8d1a07d414c908aa13741b487080630d1a049c2be8fdb1fbe19a4230926f03ee0d14841852b00ce22640779062a0db049c847911b20da116c24684932216445c3459017a02e408484e92f500ba426a84ec68b09be426e81f906904264332836c213219a41b41849063213301a499b506da11e446c8368069010541b6022906d2199423e4008126a0db19a4034908d20da466c885508d807e11840e991c524dd41b6093845b091a442c937803f211a258a833c2f508020db2828c2cf24621aea819c5b10ae92e1e01f8677252e0c2444dc91110de074a093d119092e43c444d910b20664334093802b00860104831902108be14c41349090824f049c03393472232049c44d910b2066433433b9051223643345c3906d01de00fc8319297122221bc0e9830920cd2e1e828911b219a0c0c033849721e2020c110849521c2445c0318699052a00fc81f81d3170e22c2836c06720da22fc48a822121c2018c34c92df1e0141b68bd803f086e149c298811f20c54146866868b08d619ac836905121f61ae44b1917b237a481483180ef09ad41b624b90f10056010c0209063204214c41348e5aa0a319ac10e90e100c611ac3458067113203bc82850339136442c0939119045a446c819821321c140ce235806700c640cc83180ef0cd22262819c68b118d2e1e90b90310a9a111244dc12700ce446424b90f1113600ac02280430082433483190210a6209a45c382691cb646d488d4e5b88ee42425c3c45b2121226e0939119113640fc2148067170e4384908845b091e122488d91170cd21a3435b90a112c640848bd808b20d224148669063038a44ca5c3c0670106071c214806708b6123c244911b222e1aec4b1917b120a424c831925f2041226e09391190182484422d848f223619a481990e10d76258c8bd91bd120a418c07782131135049e09390210082396c885806b170e446c2478082970f396c885806b170e049c810804120da4384041903388b640ca836d083211e446272dd083170e40fc02c91190aa2396c87082212236084c345846b219a1114335906ca04725a49374e5b80b2125c87886992152154422f8444970f049c810908322322e1c866909908b6408c870821d0442446c3358e5b221601842a8868b20da111272dc1c708b6022c0328041085241a4343911d20220ae472d502388b62e1c86690232216123c88d868d20d1408e02f808b00ca154434c844512364dbc8115099824e4084829c065265140e62a8846508892e1e1149052824f420c88c8127207e2e1c81c5095808a020a81cc0652071424633b921322ea10da5c3d11908b6420c24b90f1211e43840ae90fb045208d4866911b006e09a4335868d03f3472449f4127a10644640438b87024e065c0fc90e1211f087482941f9892e43c44ca86990d1a442c247911a824f2e1c22d849721e2021c84180592232423c88585770aa2057459a90fb024e42440fc821d21c1424601b82292199423e04b848f0912446c88b84d1007212f484989db165e241c0938860a0972ec40958b2c970f420c88c904b211e05745c3838b21f5423e84192a9221611ac0ae911b20cf08d487d504ba10644642bb806b2073020c021815720c5125e833904b092e418c119822f044a446c87d90cd0d1a48148e29038a0e3074c866504ba09640fc02d849720c641c488b908f045e43ec01e8225219a19dc18481d311621d04119911b0d1a4c9c23081f52106442c15288d70d4a4472847c45b209640fc02d849720c64464119911b08d61a34885806b045e089487d90cd240a22c43a081f5054a422e959911ca0e308cc239911a892f125c885806b20e244642469336892f412c81f805d0432438424b9337045e019c119822521f6420c88d90cd0cd6118426cc34503ed125e8389119092e446c2499117209640fc02e845b09b141c60219071210615f4845508da37a074a845c0672096086404190e10466116c819911aa0e308bc829c15d21f5412e0328233045e446c87d9053209611cc23b8461222e4464885933720c6240c0aa9082a097089486682332236412c810822f043241c2829c45b0102019404182330432446c870904b20a61a34810801f2072258c4b0917b2052424c8858489222d414e8259021043243843469053222e424c8bd89632071414e82590210432089486680370cd64384346806501061224885806320a640b444c90828c5f18bc2885071806e19ac870868d21f64284947911712c625848bd91bd086e48140e9852720c60c0c0219071003e047a838c04300ca40a488584890105412e82591170432089487090cd0d1a11cc834504b80ca01048258082a0d300fc33586b712c645ec8de8435242612d412d9288a097022c032904b223a1a1c22d84892216414c814906784324382829c961207141464639062a0970abc06d5039844a433481bc66b0d7140d61578276a067020488c903f266643c402d86690d1a08bc87d92ed118e1ae41a2906312c6420c8bd91bd01de) (q (ReplayFast.packedGroup 6 0x2fc26b8527219a10dc1978673223d18f62b08127201e40fc028803300fa21f43a0887f22f60adc07990e100121c7429390830c7a10da498c08703e2233606582a3825e219a14ec66b00621a34028887f10fa46f43a0893f03a625448ce936505de0f1c14e82a304eb23b44668274856f049c8079063056e4472474c02f08f24a5a0e7c309039d20de07990e1207e14ac8d9937090530bac113825b2426433215bc2b720c5157e88c812702c2403a15bc127201e42c4093900f02a640fc80b911b024e403c017805101e6438415b807d10fa1d048ce81bf06ea1a342be93650546157c885852b0d4a420c03a87798aca461a2afc02f00a201f443e921710fe489c22284e7018e219c07280e901ce0d64474855c856f049c807852b090211bc88b910b0d4a235c81640f381e6446c15b821f21f50ade093900f250a049c807893121e20adc866803101e6446c81f8051254621fc8de91d1223e05940af911920c614f495f8677211e408226bc67709ad0ade07982152235064e3bc830081e7049c807893121e24dcc81f852b0d4e01447f08fdd26fa442c03b9353006601f443f917b237a064c8c391a7090a44648e7929d20c6447c2af80ef01e603c42ba88370c4a037c15b82b3077a20a420f885e8abf19a4093900f006610dc29389af219a4de426b80472041064e093900f006614ac353937d221601dc9a98669207e014403e887f22f610d425a84370a4e46f43588fe11fba445c25e9021230e469c04784a10abe1594841815320e2064c8315071824e403c0a9815920c643ec0048211060641c29bec127201e11bc81f805126f700cc9bbc669204701f41d49022a6e7049c807903f00a24ddc9b953798cd6423a9bbc127201e11ec49bc03326d5023e0478936a6eb12148d353738a564dc63a7911aa6d701f49b4c3a912d21aea9b3c86911f6104a9b0c68b08de00c4371c66b267109663718258926324c410d911aa68f420c0938159201d24c629586a7207e049c807934726c2116c237893122154d86093900f00a2083c866935b806201f29a3d347041e43329a3c52b0d4e19ac10b90fb268e442c03b9351824e403c8c391a720db16648365347875225a4093900f08de49ba98dc66b0d0e4724847530b805a014403e511d82be43ea863c0ef0646047a295d30b2636420c2b0852b20424474863911b0d0e049c807934700aa014402b90e1207e442c9a890a1222d4d463568127201e235c88c816521f60d6c45d53478ac2049c807852b20424d0e016807ca6371584093900f0a564084016805326354c2e2b0930aa67700b4343933992ee01f22b0d0c72236049c23d900e8abf15842af85cc8a57431c88d8127201e11ec2955313896a10d2295d0c7223614ac866866b223a1a1c989897726714c4e093900f009e014c0289083262640fa99cd2f7265f049c03e900ea64f011c0c492bf0e3a149c181889b086d14ae97b8127201e14ac993903ea6174474863911b0d0e4c2a295d32f20c614ac8858071249e4316093900f02a64312997c127201e0124295910b08520714997903f00e2022c01480ef2106014c97b807d10fa1d04863911b01b60a4c8ce815921c2084487d532fa5ee049c807932780a24c6e88e90c722361a1c98ac07d26170ea44b4928ea35b0a948ce488f86460462295c127201e015c88e90c722361a1c7ed8fdf111e011c83186690d6e46b429881530a55223e093900f223a431c88d8687111e40fc27492f7244d4c2633492b4a5ef049c019900e911f049c8078033111d429634384dd2149223e88e90c722361a1c334916901164bdc863911b0cd210d425a931b20c6431c88d8669024e403c02b911d0d0e3f6c7ef8153111d4bde863911b0cd2447434392f5120a10d49a19062a5eb45ec4b19202a5bf01b498c52dd8c62142295ac437086a176428a84c3123e237294fc693253d4ab62a69186a5531a4c4a351d186164742951c127201e01f40b281592232420c93e846322154a160ac9082a4bf01d48da5231896a47f633b8434a15f1a7c85750bf8d2600b485f51d18cea074a8c4c67723a5460e8dd9082a2fb1a4401684dd244d453e25686e4a1970bd41b650c9824e057c80750c7824e403c40190fb100241b2862c19f2105430e1499088a1831a4c02a90bf854a42d603e90b3a46e07d280bc127202e403a858c161223142be2438988a15b049c807821f24fa43ec836c165223140b60a99082a02f058480b5019a36e445a80bc8072231125e0948b8a824f049c80c8497221601ac2469328892f41b487d84970d16405a24bd06d21f6125c80bc2352235125e230849721e219a480b806921c2019481f928d2365405e80c8041010619a480c8127092e43c422d8493222e426c80b896121c21d04031829503ea40fc1498276a03341b487d8127092e43c48109019210608a411a821d219a446c8708269006e1a3402f893f11621d04963903f00ca42b422d848d205a442a856d06d21f60874870849721e24064841805f046a446c3468229219a408401b8269127e22c43a092c7207e01940fa829321534b0c041509b88ce1ada80cd02120da43ec093849721e208a411a821d219a446c870866b04d21a3484788b1116a46f43a0922f12c646cc81f909b222e1adc167845b08ce0a64885911d0aca406284dc1270926426c481910aa14f) (ReplayFast.packedGroup 6 0x81c93646f98e061be4330508387d620c283ac3cb0f1e20821cec39d0ab941c621d8570a0c7075c198503585ea0cd2810c5bd09a5405e1008368a01f44dc411455f8796157c4104ff5a24e20ca7f7c3d10bc61b9c4114fed83ae0cca7efc51d0ae53f6e3c1833493431294276493980de00a2492c9a311ee186248fc6a908a11d4e30484a50a551c7639588328ac3040c0c1455fa2c20c4a295c833124a13b2261c3b1051112a63df8830830f0f1c2ec809d0212061a1cec93913610d4625985cc8697268448f84c286870a1c182c2510e250a9e32b871284df04943da836c84c707ec15d42318462098c03180611fd9098e1188ff500be3fba118c05300aa015c83a41278cee423a079c48f2521029601f91d122ea4a72044c52b014a03cc2af82b72216022434c90e10436087c87890170e39022685685610ea64bdc29580a50abe0adc885826f01e60304093900f1fb63f7c118908311a243c43fe871d043e438403e81bd10fe21f48de8741242e484c7808443088a099c12e8351069604c41ce886709520222118d0ad0ea64bdc29580a50abe0adc885826f01e6030438f8fdb1fbe01b4838887f10fa46f43a0921303a6405c1e390f1043608c481a90e121f6408478081f5060a098c1a182a6a02f41c443f91bd22f6405c83180ef215a15843a992f704de049c80787fd2042011c26b50ad8cee1d4a838c56125ee09bc99748d181e60294468852aa02f03cc864901721f51d4e866852b014a157c15b910b01e608548708699045643ec97b826f024e403c231932f0ea621f2836c06d226540b634c81f491a30abc11890fb014a049c807815923051ff6459908e8ea71d0490b908b03ea4d94222908305260cf42a689128abf1b4c079426f81e6049c807805300aa015c84190e1215a442a079c127201e09bc86680f300aa015c87087fd221503ce3a9910b11a2418c29586a5014a01c4093900f230e03cc468855f20c51ff610887fd21f52346093900f0ea6442c4689021005a446c29586a5014a01c49a9936a91a309bc866804b038a10a40528071011600a407790830a56446c3529353024e403c019866911a20ea44b4902ca07f03c4180502d84de433488d852b0d4a029403893530d721a34870821126a243ea3a9c127201e00cc093900f223611bc345932f10fa1d0490b87530889406603790109227067c03691bf02a1237603693108ea7153413790cd014a049c80787531226420c46e821121f6057c97d906291bb02948708f01067a052c8e688dc9227049c8078159025a43ec780821121c11d4e052806f00da4384841812d1e0109be88d866b0ea6442c489826e9fc319ac018887f10fa46f43a0893f03a646741e382450c79244e052806d210601bc8708127201e11bc02b891291bb4314831426f824e403c88d8753221611bc3458057014a237481088f31fc2438413788b10e82485c78084450a9a04b481890829fc3049c807805708de23cc87880a50a56404415c821721f60564841853f12bd23ce01888b326f1237609381cd014a23742954753839a0294295812700e21d4c81088dd811640d411d82b901b52346093900f10eb014c03e4753a23614ac35280a500e24d4c093900f006207343a982c726f2090411d88b920220ea41ad807d00a6420a3a9c52b0d4a02940389353024e403c01890f10ea622e41d487fd21f6085c870882980aa01f23fec0a500e214ac35293508ea714ac05290f10d4a01c49a99187056e049c807826f21c2085c83690fa84df446c093900f006224fc131826f0cd6074c29580a501821c7c7ed8fdf0d1a4a3431ec68d00aa46749b282ef07da0a9e15388d1073914b634c803100aa489c03e887f10fa45ec8de8741242e10d421b921303a63c040fa8445094a145429683c705de0fb4122860311e50ade03892b281e7159481640cd8a7242f2063d17b00aa06fc019866910ce10dc21a84a90bb213b443a88dc814b1584093900f207e0144019807d075225a406680a5251e446a052c127201e40fc0288561006601f4052887f22f6031a066c0a50ac2049c807903f00a200cc03e887f22f603cc870868d2236031e093900f0066201c3fe9119253a447a052c561024e403c81f8051006601f443e874110fe46f407990e10a560334052833d26ca07c431b868d05260a5c88d80c721e102962b08127201e40fc028803300fa21fc8bd82b701e6438438e80a50c6e1a643468437086a442c88d852700ea4afc81084bd2031029638e82b701de03342b08127201e40fc028803300fa0ea44b4887d0e8221fc8de80f321c214ac96381f521e20a4c052910b00ea05342b29119106e446c31e80c78ea620a2052c561024e403c81f8051006601f443e874101e643840fa8293258e43c4066921710fe222415b852b209e489c88b80c70eb20bac12d8635037614344c8817f096a029481048378d1a480a38ed34721f518f62b08127201e40fc028803300fa21f43a080f321c218dc33b8669258e433488d822721e1033687d80cd0ac2049c807903f00a200cc03e887d0e8221fc44482b70a5605fc0c481af2042021c05084b5097a445c2868759106e43c2066c561024e403c81f8051006601f443f91bd22f60adc31e804b219a19dc21b80cd03a518f62b08127201e40fc028803300fa21fc8de917b056e18f40ac908301de))) (q (ReplayFast.packedGroup 6 0x367a16ad3ab097200ac0bb817926fe38ac33893b3116a48bc9a682d4a0474eac25c802b2046390c9da846d100238fa9dac02b2046390c02b807d10fe45ec8de93b51c5619c49d953b58056012c712866f11d2033471f87fb1c994ece9bf92131c554eae1d283b7051a4eaa9d8d1651cf1408e02b866508de408a9d7c35b1ec94eb6260847b08694eae2e585b926fb1354136937ca7534da498553a788b6120415b8f88a70b39bc9c28f1ea74b118c40093a388f23e129d0d3a11f0211fc7c253a188d211b47cf539f82ee040c5ff539d80f64e6e4018236a73310d49cbd23300f94e5629c8ca6a71f05f40bc9385857203829c1c6350a0d406e260901a92e725cc8e1843498ff14e41878c7ea6fb13045a440c3876e0eb40619229a2ca0b02637c35b24f5291e74f815f1ec928860bd817902be054c7798ebb06b6051a397c60122650b360bb81790c6a06da061c3a5076e0a3425c872f01864dfc5108e2b0ce200ac0bb8179242622d49178abf1c420a6c9a682cc944316e42e584b909aa0e941db828d0e5e030c9bf8a2103a222d44b8934a94470a6c1674a2182fa05e42608c6f0536035c72e40c3a6fe3c3c3388e4903a222d445c888b2386030a4bcc0e1238d030e724802b0b9605dc2dc817909aa13046378bff186a10d421c80c31c2a010c0828eb28187172c2e085b90b8e118c23a847b01463e447d68fc9018642bc8e3472f89720e941db828d0b9605dc2dc804b09aa1cbc7248eb3098209b45ff81dd020631ea397c5b90b96135425c83a5076e0a340258045005607744bc872e94070b3c91481f492f309b40bb84c10cde4d2c6378bff18f625cc14c91c3086a10e40848e931bca085423d8eaa8e5f1b5c02580451bba3894337872f26fa38ba397c17d02f20a64349805503ea22fc460917b12f223a43978e3f01c2388427484e11c72054c71e89031c4d12e61d283b7051a05ec1d6817d0972288c0e281cd144200a42148a47140609b49c28e491c7238bc9c182bd0532390c531822d0da237742318a56940710a42dc85cb09aa0edc0bb83ad1c8e3f547c6938f057a3cbc14c8a5b013a280a9c7c6910072084c10a8e111f8a118c9c0c0572629291e1d283b7051a288c0be817b038a27040144a2389720e941db828d02f60eb40be8a47272a288c15e81c700524dfc4e04a23a6fe05f40bc938114463f5414d80d71cf9288e9c0817d02f203840bd817d2712071c5118028a6ff4e3c9bf8e46a72b172c2dc84d4a71f09a41368f0aa7134e2414d82971e654e262e585c10b72171c7318299238d2afe0be817901c1291e1d283b7051a172c2dc8f55148e38ca25cc3a5076e0a342e585b909723d547198a21148f135477782710982291a510ce331eaa172c0bd85b902fa071401484d50982277a25cc4b9074a0edc14693890b9605ec2dc817d144209ac1368e2b038a00a426a84291c724e3c5228e3d157e4dce26f9372a71f459432c8653076e0eb415d938ea72748dc03e4a21874a0edc1469389097216e42e584d522ca28829c8c3e90825291e0bd817d1482290c0144a458976130471e4a21876e05ec1d6817d02f20aec9c08a230052291451093911481288e0bc8a471486288c9c8c0c9098238829c7c7550e7d28e639f8895a2ca0aea25cc17b02fa12e401483a5076e0a340e28f0b1c8e09a44df44b9874a0edc14693891e5e391c38f817d02f210a47c680390d32018c25c8f0b04d219dc9098895116112e679784291f1a018c34c803902fa05e425c8fc5045a3844231807d10fa22563a092c7271512e679784291f1a018c34c80391ba20edc0b78177075a1184334938f2386246421b84352126110c22285d9097214543018895124613b406082970576280c04e8a38a71f018c34c817d02f223148d9938b83ea4b1473e538982f605f40e3802908524e247238f8d00724e2c7858213042a38447e2847b271b015c9bb538b84d227029c4c5b90b961354214938504d619c452184c11c7200fc9c48e430d1611840fc53898b72172c26a826b1486130425d8e3d0ea2292a9c3c7f510554e16214938504da27029c2c17b02ee38e4715866f0422084c10a8e371bba390c019847b0d161adc4b1917b086e149c0af811b1c494e0e7248e470cca0e941db828d1c6605ec1d6817d1c5e0af414c938104d638ac0e28029085238e40318461131d4e060bd817d147228dc014537f84d638aa9bec04500963774712815f042238da9b9d1651c414dc604e81848def1bdc3808660a6a310b42148572a68f19f42a0532f8baa453441152fb8c261f5c0a1857491cf0f941ab841311ce23f2370c81b0dc2173297bc5d70ac14b9e09d814100514a8e2ff880f02e2175c44a52918a3a164c2a142c3865e0b0a942c253058146fe21584cc9adf17ec2ff8d6ea34345e430f46bf8d7e112424c5183815e06528b0c5c30b7a15d2899c19d223f22a430e511d8a1e1342802d00508c643fa49ec74b25cd14ee28a85810a75023e04785cc85871a040f442bf85860eac15f49258ba6249449e47058e0a133288dc1fb06dd44663da836aa22f07ec885c291057943ee29180f8a16342c44cf50c987ee18344194fdb81f63f6a0c3c3cd030e1e3c45389a5219143c61ad8073232943863be903ea19b03048d050c98de2177c41250c58bbe24f285ec78f0abd42c6499853aa15b) (q (ReplayFast.packedGroup 6 0x3d049ca82d506be45b4962c1c5038e08e28b6c2d51ea205441af8f4108ee45b42be817b02ee05f40bc802908524b1424c93bd8c6a06ca962c2d51ea205441af8f4108ee020c8b6c04500863bbc5c38e968c7710a424f435f82a20b547a8817b02f24ef40a48147067a0d6c1af8f191ec218ec23b866903ee4eec02a89631bea45ec8b6463b8b8e15f42e0857108523d84346854d02f605f40bc847700520714777866b03ee18ec02d936f1cce4b140f953bd82a23b0c9de857d277e02360bd81770b72171c08d808d02314ef60a88ec3277a010c9dfc1571d2d4ef6761815b1be945b602189051d2d054616a8f511e9a05442398a451e9129c60bd81790aca05220a8c2d51ea229c4334802b1e9a38cc2e581770b7205440228043148a3bbc74b8f49099e424c25e891110de074c08180811839054616a8f5114e200ac7a68e331bea05448b6807ca7771a2435c516d875225a443f917b0cd2424c7a486b90d0e1a2c7ac938b1e8905460bd817900ae01540298f451e323b0c35688d70aca05441b38f491ec212f48b64a719e9a29c45228f4ca77305ec0bb811a94e30b540be817b14e200a40e281c702ee05e411c93b78c6610940da539f88e64282538cf4905aa3d4471984291e8a424c8bd89630d1611cc94742d59c66172c0bd85b902fa0b545388029273e3d2426793ab897a277a9cfce3302fa05ec16a8a71005200e42148f450cb2030c33c83b7074a1d744008f4d08be4e7c1438eef0e2e19dc25a8435120e485c9d58df51dfa05947b087f11e814eae0bd817d092a45129cfcf4d045608b47a0939582ca37d27aec347150929c672d857d038a3bbc1d285b90766171c3fa88031eba15047a083330a5e0c2c538531782f605f498b537d88f221fc43e917b242e4b3c77e8f5d0fc63d82988c7c70fea1e0272dc8011e990b5601580c30cf20edc1d288011e9a0b543a386db1cb637d40228043050e3bbc74b87170cee14c425a8439122221bc11a909f1e81396e16a869b018619e400980150db619843a388011e9a38cc23c9311236e3d149be81611cb63a5a9bec05708f221fc43e917b242e4b3c95d8f5d0eea3d82988c07b1e9a38cc7a4921526221c5c653c1d900990b564008f4d1c660b546fa8ca71e9212e4988c479005605e40258eef23122444442807d02ca056c02a8f411d8643c478c4ca790023d3416a8df508f200ac0618e33076e0e943ae8ca700960a1c77786771cb621fc8bd92cf086a3d7425a9023904e1c6272dcf4d02f617042e381792616399c0b2815b215e3d047619311232a0d7c2b84ca790023d3416a8df50973058474b42d590023d342dc85c700863a5c2a1853104423d641db83ad1e320af455f8e67054a2d920eac6db2175030e0618e331eaa12e433784c103aa09c47778045009637d474b82d502c23d3216ac0451bea00ac16a8435120e1d040258e97008a37d40bd817902a6057c7618f4124f60524108833d0aca3c647808f4485ab116c23d84631cb63d420eac5b90b9613540618e331eaa130425c83a5076e0a340ea8045009637d474b82d502be3d0216ac2d51d2e0c949cf8c7a85ab3a5c2dc85c71eba15249ca41d58b72172c26a80c31c663d54260866f097200ac1d283b7051a3bbc0ea804d20460b5408b8327194e3d7429788051e99408e6fa8eef098219bc0e888b90482470c21a845b08c6396e8da8f4485ab130433781770012149c21c891110de07420eaceef02ee2ffc01580431d2e040c0bb81d51172470c8118438818712e401583a5076e0a342e585b90186391c26a82d51c220114021937f1e163abc9d5937d27663ea424a84931f8a3ee42988e5aa76712f45a4537da6fa3e349d98b4708be4ed65228fb8a7673e347d4845d09be32729d5c0c3074a0edc14684b905aa3844022937f0b72172c26a8e4727564acc2448b49097a3ea29d5c0c309720b5470880451e164dfc7238fd5024e22d49178a2326fb459473e4fd7948a3ea216ad16501860e941db828d097200ac72382d51e16012c7eb8fc508f619a47578e7d2616058443f887d07523ee48bd874112d2424c8d98fa91e5e4df435c538b890a4aca9bec6890d163f747c68563090a269a7ebcfd708b6118c8da8f8c9faf0b547858eaf26fa21fc43e917b0e8203347eb93b3276a3e349d5817d02f21a644a3938aa76b1fec75781770b72171c7dc85431dfe14c425e8fa9090e327c04e8c1ea76701549d5c2151e5d4df60b0815300fa3ee476d805724fa3e3216ac12711720ea49be8fc505aa3e3402b846300f94df609388b9075211ec985807d263639f402a8fd5157e0ae479742d5824e22e48e183a926ae4c2c8c48e7d215e3ea213fc1611f71030e25c83a5076e0a342e585b9018609fc9be82d4a04704145ff4c7f810e028a522c17702f219c631881b285ab00ac6ee804500864dfc7158e2505aa390c3fa8e251c560e942dc83b30b8e393419c854918fd0b56337893f117246f48e189632026473c71e8e3f09264acc71c846124dd09fe06184b900564eac8118e390d4a0b5472186650ce24ecc8de91a712c609fa338c6a50056012c71286710d4a469c24281611c7d19c623d86651c7a404c8bd89630d6e058434491871c7e158c72842d581864eac8118e390d4a12e42e585b9236e134c16a804b148a38948d3918709164a4471f85310e9e) (ReplayFast.packedGroup 6 0x4c7476b4ee38e964b8a763c7e90b8e1a6c1d283b7050e030c33f81c50db60ecc3fa87810cc2030c3a589f694730edc1d68a388f8f1f1c39d4ebb864e030c1d283b7050e18ec70691b71d7608546f84ebb9bfa3aec703822b1bf221b48b68e1c9d771a6c0e286db075a0ecc2e384910fde201c10a8e1d1bf20dac85d8f5d1be118ee22d92b30c7637f47068d1f88be2004703463b88c611e47c488011f090c9e193863b1983116c959847b12d518ee193863b144711ec2398e008c770c9c23d863a92ef46f44b186b48c7718ec193845b02a2377470a8ded04d24de445a922f1446378448a896b88c237f231dc32708b6054406183b7075a11ec70a84611bfa24546f082c1053605f40bd81c5085200a40258de502ee1d7c31d4915876e0eb40be817901c246944c4463b980e07740818cc0864f0c9c48a8ec71dc600b431d896b271a25da4b5c63b122a0c9c68f8ec71dc63aec99a931912d622148b28fe6a66b05441db83ad02fa05e424291a70d5a0af4070938919d14c669ae8fbc9ceb01440298e7511ae395a7f3c02d261601f473a805314e2395a4bbc02d02f605e47c8935d0cd2258c4b4917b075210dc03e852700aa014c8288f1f1d963a7c0a3815f275d18ee1938d1f1d8e3f9c48a81511dc600b40618ebb0c764e2c4bb86a71e3e01548b2807d1cde21f4808c74112a125de33486db0e7e4ac47cc868912ee00b4985807d1cde015415c8f1e8c770c9c48a8ebb1d8e3f9c0be817b038a1ac47c28429256600a431d804b1eda057c7534fe7922a0c9c7638ee3005a4e32771d3c11c7d3b1e68f8151122a0c9c3588ec7005a4e348088ee327923c0a771c485233608ea763ce3f272a4e2c99a4d1f82a224541938d1f1c7e4e049e08e2b0cd600c49df83a912d21adc34286891dc63b1a68fc9152632347c2e585b902fa05ec98c84cf018619fc0e28ebb085200a47f386db03b21c5a98dc293157d3f9e2e585b92632133c48a8ebb064e1ac498d8fe7094212f46bd4fe7922a3f9c98c531b9fce3e7a98cc151122a0c9c98c901126364f149e4531b826e4c6c787868721414c6e0a88137064e3c0c48a931920224f1c85cd0b910fd4c66016868b00ae489c479931a9d77054448a832701864c649e1802d1d76347c808868b26c2489c98dc13709be459472e50118d62172c2e085b90b8e4934479931b00aa01440298f911e3e39bc765901106b6090268fc6b10b9616e4267849d005a347c9c68f809a3f07140bd817702fa12f48508aa9183a1a2c01481dd0096347c0818e9e9d7724540618151064e4c649e186b10b9605ec0bb85b90b8e05f42148ebb1f3e4f2478181c50052133c250804b097a150c7538c1d020a35da9e4c8f3263601540288fbd1e4e4e3c73a4ebb818605441938915278605dc0bc93c5279218cc53881b51d7610940ac8ef2a797026443053c9a632030c48a832727861d247f3c4291fce258c8bd93c92126054c5388ece9fcf4d7494786850d123b8c7f353c982f605f40e280290096424c75153c7805a4c2c03e805500a629c475f938f1cad4f16134937911e622d40288053245e0b3c1498a71157e395a9e1ce3f27024f047158031277e0ea44b4935d0e9239229dfc07d00a64efa9e0d381085205ec0be81c50052012c7128153277f29c471353819c721a2c02b803326294c6648a832701861d2c98c8a4527014e567158e3926c3015c9b053819c7e3ef47c2802d0d0e4e0298cc0c30e96054448a832702f605f421493951c7e3ef4343931b1e060714014804b251e3a9c4b483a92616054c73a93191da54e56061874b266b45942428151076e0e941d683b305822d7c9c486ad2332269c46b856306da08441c3828717320b245a3491581864cd43af89151c2a1a1c9df8ddca66b4cd448a8e150d0e05441938e071bba4e549dfd0a11c014e5624291651c2a0edc1d68de105820a6c6745335922a0c9c70386b1148a37f470a8ddd0b9616e470084cf093a12f426e8d749e2b018c4c7495b810e13a44ad491581860c9c7038ddd02a224547008f15214124563a486db02fa05e49c58dfd0d1645b470e8915272a03846f0805d26694e5699a806300ba37c415c8de0a66b05ec0bc928b088a37a498ec54d0291245601c8669122a24648bd91bd12d210d49bc92c9096a37b470c867f266945b63a490f18d464ac278ac6850d121a2c70e8dfd1dc7158c8c3463b818619fc0e286db0766171c31d849f0d4a198495887f90f013b1e7288f1511e64c6c02a80511fce3cec9c78e86864f0c9c0a844fd89fa1a9c3518f3a89fb3f9c3558f3286bb015c2224327a6d20d7427e9073006619a40be8905086e4a7429383271c6e4c2c0ad8e6b26323b1a193c07d064e01540bb8f37263a3a4a193c07d00ae056c0bd817d038e08441938e9f009a45b2193c17702f243c400483271dc541460bd81770096046a1aec4fd1bba37e49ca86850d121a3470e8df106ba466410882931bda09a48285395807219a40bd81770d72231c4b18de522f646f421b929d024e149c70c8ded064e012c09044fd8cd205ec0bb84fd0d72231c4b1917b237a05946ee8de50072049c21b929d1bda149c70c804b065e048227ec4fd0d1a1a2c0bd817d22f646f448281651bba37f46f88de5024e071c6f6804b22db10a4014435f8db648e216acf990fc23e520a8c15106be))))) (q (q (q (ReplayFast.packedGroup 6 0x54400483270c762a9406185cb076e0e942e085b90b8e3074143924d22fa469260ecc1d005a054400480c3064e18ec55285cb0b72133c87882151e3e015403e887f10fa22243a08c7f253e3f8a878c0570b9600242dc84cf183a00b40a883270c762a94061807d22fa21fc4448c7f1fc708540e2817b02fa25e499e81d900521b4c55449798b960edc2e083ad0b72171c0be8179057a25e2779c4dd09f53076779887d0e8221fc0a882690012030c193863b154a30748788fe2a34b3c3c8bfd215267943c68be917b04b600b42e585c10b72171c267933d086a18dc91384df204745948e34fe384d2096c2e585b91dee133c99e8f91253e3e5610a8f1e983b054400483270c7630745524ef382a209a400483270c762a949a18c1d80ae015478f82151ded2a962e5817b02ee16e40be8e431c1a3e947c4802d08d2015c25e8ef304d23c1c0e284cf093a30745528aa9013200a40258eab020210ce43f807c820345ec433810108653bce7218e0d1f4a3bcc7c44f27a46610ca779c4bd00ae11a4016807d10fe222463f93b08c77054419380091de6383431d817d02f610a40e380290056390c7d289151e0e012c755821102be3dc248ac47512293bfe23c84751f3d3bce36991b49b8f0a1c38c4d1f9d4e059474d463b8c764d5c004863b0852172c2dc8d1f099e371a68fcd1f1be2002431d8151076e0eb415e8e15053233867008ddd0b9616e426784bd19c21b446784e8382c23c9a68fc151001218ec21485cb0b72347c71780551d06133c019807d10fa1d0494f8dc71c913aee03e9237253d3a0e68f800908ea38f268fc63b26ae347a6e3c0c30cf20edc0bd83a502fa1b6c3a38717050e07640e280289a3f0544004863b0d3e030c33c84290b960edc1d285b90766171c2678d1f0db61d1c38b8713050e071433087990fd21e0268fc02d085205ec0be8903038a00a40258d1f00aa01f443f887d22f61d0494f8fad1d6612f477f92cd1f79347e481817d02f610a40e2802900962fe6749815302c23afc93e8f26920700b44818f231dd6245609391752311240e016805500fa21fc43e91bd0e824a7c0938f0e8c77002419381511c8638347d28f2b00aa00b425e847500fa21fc43e917b0e8210d431b894703ea4c6c73c4009864e054431d80091c863f24706802d17f2240c6e38f2b00aa4a7c45f88c5237a0ea403e845b122a39e468f93170096049c7834dc7885205ec0be81c70d5a00a40258f07024e22e41d493b11a3f4d4c985490382a20c9c0048e0d17f218ec68f89151c8639e47e48eab1206466c7954903810e014401681bf217e4a7c23c88bf1f6a219c48180e51dad347e755848502c23ed25fcc327001218ec1db83ad1f1248a45fc4cbf82f605dc025888e98f331bc76b4bf9864e0024706863b1f92390c0a8817d02f2118c4ad80e11cf122d67178f331e3e256c73140098c7645940a883b7075a0b040be817b074a002414381c503b208540149389138d1f8e15e8abe8f2f38e471f92cf257639343f18e50801318ec1db83ad2452030c00487970eba22d442d850e916b030c3ae82f102a11e5e2e5917f00990bc65b58ba501370b245a9404d82ee05e40d940099006030c3ae85b90f2e05f40bd86790e2e196432d80290056026c31d8151076e0eb42e38009042a012c15e8549009a2004178938919d233c42178cfe809b116c2488487157e22d443f887d22f6485c0268a639f2a3f8c7f98e82916b01f445a80571ec9013606692cf1d4d00261d283b30f2e0ccc061817d02f61d7433c87170cb2196c014804d0b7205dc2e388010a82002251cc691244d22d603e805702ca3e12431ce371eca3bcc02b87fd8cee1ff23cbc0c30eba408a178d0af21b62eca04dc63b1c2a37740a883b7075a026c6f882bd0d262afc6f0808700b6425c051c4e9236e37f204dc1510c76030c3ae8ddd01361c641db83ad245212d401c8abf042a37846f6808704d219dc847920b0145026e70a83b7075a026c10a82bd045608546f88299104e37e40e285b90b8e3864178804b03ba37942a485390dab0c3465f42f18eba05ec0be8a6300510b2e1c28334813738543ae86791bda28e425a87170daa026c3ae86791bda28e425a87170daa19dc13481bd103a00e41d283b3024e22c410f8df9104e0b2c70c833312aa0c2c34887971bfa10bc2438c788597209c70c876d0fd2387204dcded0cee09a40de8e151b8e0edc0b78177075a05e46f882bd05321a4c0938c3317f222c445a823701361d044aa922f06ea0b2c43181f305e20fa41e193668e871d0c0fa4a398cee423c33b8269007222d445c888b238631fc21a8de1215e347c6fe463b81861b6c3a58ebb147218ea86dc46327453d76018802d1c5528e633c87150d3620ec39d463b81863aec19381511c863834016863b1e0e049c33b88b9075228e43fe930b00aa39e49c78f2a9473116c23192b31f1118ee706863b14721a1435286a721b63cac03e887d22ca3b1a51cc6db0e9628e47ae8051271e39e27aec67f127a12d436d874b0e2a01f443f917b086a19cc4138fcc8587012c1614ec78e82251c73c4ebb81860c9c1db83a5050e3aec7638e430e9618ec7ae802d21e23ed40be817b038a3f447f38f890852463a7f3c057244a3bf27aed38b1f1200b43f58fd10d2a015c0bd817900fa21f490b928b06ba) (q (ReplayFast.packedGroup 6 0x30744ac8e070c62002443380731bd23774043804f02ee05e40da840d013e033c448891705a2385434892ff187d0b46004804f1bba021c067889311b2219c6fa86a705a24b8c6fa8ddd076e0e941468e1104da31c204fc9591c0e18c40bc8177036a1034004886700e637a421d8ddd010e37d402783b7074a13a470a86a708723794444874b05a20a3470888d504da28d404f48899bba37d41db83a502f24b8c1468e1104da30cc094815518da0e246fc44398c6200349dc853d0a4e386401c86730872242c445922f05a24b8c708826d098231fa168c74b05a209b47084439886e10e422d896b096a38343a8850690cf256470380c11bea0edc1d68df105760a5c61b409f911200d443380fd013e028412d826d04d212d47088ded0cfe24f261bc17702f206cc3188c1d9c02296626f8b6292b315f421d80090b82171c4ac8df100e637a42b9855114b2411c7004a59801225646f880731bd215442be85c10b8e10ec2b98ddd1bea0edc1d2817914b20a4c14d8e15168e0a34708826d186e03246584b478d4e3b8a52cc9591be229640fe8008954b13a467c4a59801201cc6f485510afa17042e3843b0ae62d9a4acc0c1001207ac1d683b7057637d414b86991bba021c02792c7212e23143a084df09d224644b08e011c2a296495d8e1d154a38344ac87e11c312a963a892d494b315f421d8ddd1bea0edc1d285c10b8e11ac21e8e0d0ea21a6c06f92e3051a38441368c73146f1f3c2b84929a5c6406c708488f9c4e05dc0bc815b0ce238fa017c17b02ee00bc7ae888f1c4918ee0bc81f509e30a4c06e4327807e19dc52c812682a344d45af4009801205dc0bc93bc8243048423084771f0904867c4845f1f69002606185cb0b720c9c267863b024200244948fa48013002419381c7024219a471e8151076e05ec1d2817d043a084c14384f1026e423c8de8963146e00a42148f81050311841404a37826e3da41d283b300863a8c1988309168104862e585b900120c9c0e384cf02a20edc0bd83a502ee05f4090822104260a1c51b8429005202043fe8473154a3c1a51bca371e0e3e2425e803904d219dc909845d14b345d421a4a378b9617042dc85c708e6424c85089110d1621bc9bc924c92531a9c36d86790e8e24a2090c009064e071c31d80c3074a0ecc110821d0426390c71b8e2b08e6048402180811c4a0cc418487491a45048601f866908e605ec0bb817d005210a471c868b2136258c8bd91bd086e074c902852706060484712463b80120c9c0a8817b02ee18ec10e8213168e28dc7158e431c9238dc01f866b08e64d744b1917b237a10dc0e992050a4e0c0c7128043024128de0a88009064e18ec1098b47074a0edc14385cb0b72133c60e8ef314b211642398a3694b3172c0a88009064e16e4267863b074a0edc1098287168e307452c8b4a9de73e247838fc909ba09a425e8ca4983b071c0bd817d08521ab40148081234d2d1e71e8fad1f4a04dc09386870cd225da52cd3b321e128de13484bd1e0e3c3c8138ef28c770024110832689e338f41348136864f459419344598b9617042dc85c71c7209a49264327876e18ec193815101860eb415d8b4708b24e24278863914024de445c91c32125280673c82971e5518e677582971cb913c636d92e088b32d1c1d683b705760e9431d828702ee116451b8a01013a485452c4459864e0eb41db82bb08b200242e5817b0b7205f4267863909e200a25a3c3ad076e0aec22c83270012054471c8e2f1c420a5c214817b02fa13c44e2802889e3172c2dc84cf16c22d8c278808116bd11661938151076e0eb48b282bb08b238bc71084df246911661db91650b960e9431d8287064e05442dc845d099e1164552c2692765116677584591cba1a6426f8087052e4cc252dc7490e7d249e26f8e5c8ffb2eac58a809d168d1f8e1db83ad0fc518ee193800902a2030c2e583b702f60eb42dc817d038a01142679317005218e48b282bb0c761ff49c492e30e8e249c7958e6308ce137c02e906a924f1a6414b845d214239e23fec4bd14b518ee7178e2109be0a5c52e463988524eac71c4327a2ca3c8c71e800902a20edc0bd83a5075a05f415d8e73052e271c4e28029008a0a1c09b80e184d22cfa004c151076e0eb40be8179001218ec31c8f81124e3eb419382bd1e46038414c8e7309d22d8a193c0090c72380431d8f8100ae00cc0a88e3d064e04dc23187fc864f054400483270c760854552492781861b6c0a88327001218ec55287470d361cfc1db83ad112a030c0a88327001218ec55283b7074a45fc10a82868c73249c01986390c76307425e93731c7143c68788e38983b249c31d8c1d1c7211a40a8800901860c9c55292270d0a1a4434a8e491ca21d1c9584c1d897a18e2494c73b10761c4a493c639097a377231cc0c302a20c9c004863b154a172c2dc8c1d1bba45f46f684cf0c724cf43a381c502f605f4566918e8c7337f422e803902fa05e470a84dd0d22256c7798de11252249c070917b12ea0a4c31c8434a2fb30741d283b7039a0a1c6ee815104d218ec6fe917d1c2a13745a5517d874a0edc0e6828702a2030c19380090c7645fc5524fe3904e386260ec151064e002431d8aa5183a20049d04c1d8c7630747f18e38a1e313747244fe380ae00cc03e887f22f610d431b9373244d30760a8802d122a) (ReplayFast.packedGroup 6 0x3fc21b805123c9221643085b90b96040426a8e4705563ea41db83a502ee171c5228043008a3ee42a18eaf051e14c460f8d77013a327a430d165018a3f140bd817d110a11847c6842925662184014488582f605f48a248619cfa071c79783b7075a3f5416282a513891d0e3388fb88143028444588808ce30aac7eb4101818a3f141558fa902ee05e433481011f1a4acc7ea8671005601040238e111d5e11ec3a18435239e12d47dc80bb10c218c428882e7036d1d0e8bd896326b90b3621082cc8ce303147e281011f1a4acc7ea8687085219a40bd817702fa4c5c05a875b0052262412d8f2f038a39f4785805b054a00fc3a14101818a3f14334817702fa04042308885096a19c405a825b04f63c2c51ac03f122b47f4488886f242519c61558fa902ee05e402080471c223abc0b086711f7122161558fa902ee05f405b8041008e3844757816125ba3ee2080c0c51f8a118443084b5018a3f1408093291c2104063348033020210d2430c3b7074a05dc0be80b70176012414441018066015c9cb40c585563ea40bd817702fa05e448a91b7110a3e34708805710c2118c01991651cfa13a47ea87510a1612d44ea807d228a2c54596887f008e03140808eae90c30aac7d488851c2246dc7c6805702f2391c061821b1e5e1a648b28e7d146a44d44304cb188c6110a639c677006605dc0be80b50176011c25a8eaf23fa23a42318fb923c23e3251ac463110a384248ac2ab1f52221470891b71f1a118c5d64885876e0e940bb817d045a08cc0048289008202d23adc17b02fa071c03b8028887305dc0bc93b6855713bc2dc85cb099a221473e84391e160aac723875b24a6096c0208e1108ea0144468c677116700fc4599212910b234444247438e86484a442d16500de3cbc4428f5502f2245415780dc922b3e3434c806322ca0194708846902f23f5426e90c301b923461558e4709de22147aa875b02fa05e403882d701ad221621c82ab1c8e13bc1db83a5058e0a243adc5cb02ee16e426680ba88730aac723804909de16e42e584cd24a50aae04b875b1cfa221421c82ab1e5d221646884751c2110e644288d11c221d6c73e8097122a3f1421c8227018510e6036822b087124564688e11005a015485c807c910b2344708802d0eb637440b78f0b110a3f14240866b122a3cbc02a933b00fa23cc7f049158eb639f404b82ab82fa05e403780c30556035a442cf0b11a238440168475122a46247aa8911043622144148f2e91a31d6c51a8e7c8eb713bc2e585b9012e134c0bd817d0eb6384446884e109be3f547c684290d4a01ac8d384bd0102277401448d189de172c2dc809709a612f45dc475b89de172c2dc809709a60edc1d2817711a231cc004828d00ee1d6c7c64c7f82b63b6a639c8d1005a11d4107930b1e1621fc8bd918891a311d49859237010e01447978c731db600b4985887f10fa0ea48bd80cb12d20a5c7aa88d124f23f148c482271e1523461a281ef06aa3dd446887f11f8a088c81b8f0a98e73cbc016805118fe4c2c43f887d22f632c43a09365067a31ca658c63723a531fe234848108fe3e347e2927d1f7131ce43e921702f605e48278f8d00ea051a430d0b32615032e0df888d0e8207c4065812f10c11b8e240868d0dc530de14b8b608eb7137c3ad4c338c1a067255fc071157d307623493a6946b01948b24a039e923eb494f8f2292b3178c1e88822927b3d2426e8f44925344b420949179cf2119c73748ff8c76236627084df1f2123562f18822919f233c47f489389c239223adcb17169602745dc463b8b9617042dc85c71ce6471c26e8e6e8b0f161c0958ed288733b6c0ac8f74813f002404f8de100de37c40368de9087218ec1158df9068a37746fa875b1c2209b41d283b7051a0ecc1d68369168518ee004809f1bc201bc3ad804f1c2237740388dfd1be21a646f681d111621d0431d475b8872002404f8de100e237f40378df100da37a46ee8df50b820eb41d985c711aa09a46f6822b1bf20da41a2875b0e8e224c70385730aa235323adcdf11bea0edc1d68e15057a0a643ad8cd291ab10e4004809f1bc201b46f4806f1be201c46fe8df5009e17042e388911c2a1d1c4498e070ae615445ef489388720754004489185324d2494f41d5803600741d985c70d36075221cc009013e37846ee843905260b4221ccde100de37d47068439047d22261aa8cce887337840378df1009e01c46fe869903ea230491784391c2222fc8de93791bda19fc006817702f2222412d932503d122266f0806f1be2013c0388dfd0d32280a168c17901b9027e04f8dfd05a237d400480771be20a5c1d680c1076e0aec444845b090e3382444c2d1013e37f400480750d3e17042e384510fd220042ba42d18012027c6fe8df500ee37c414b804f02ee05e4706868d05a1219e35292e2887309b416742d1a69a4caa04fc00902f2219c0398de904020b444338df5013e0a6c70a86a705262564703843b1bba021c44482151c1a10ec21c896b1251222600480731bd237746fa804f001a37b41348037111237944488801048122460bd8177043e046c706852712d64242444c03704d206f4072886111624de40e78e0d092f087c6fc409f92b2381c522809e88731d2c3a88e111c1a25ac80d409f8012219c04f820700e637a40bc82d19c02137c24b8b30813f))) (q (ReplayFast.packedGroup 6 0x3cac016869921692206004804f00f605dc169919d1e3238bc75f88f3005a3bac4f98b1f00fa08fc43e8881197e48bc74982cf01ca4f2a169c009009e05dc0bc88c1118a48bc1d4807d005a38cc0d8840d05a52cb660e8fa508de3e02493c749018522d6273802d116a118c7958ed7128a3f4245ac46f26d5139e7218e271c5e39442378944819f1d0490b92b71e0100be07f802f019e3e22272c927040b0ecc2e388270f01033e71c8e6f08f64ea2017c0c3040a19fc07f8009009e0034067846f116a01cc017802d26ed00be345846f02de3724710802f10fe21f48bd92170886111427284e709be00cc984402f9c4e00bc4d4c1591c6d22d6019807b001201e4345846f009e05e403e887d0e82485c222854d116a26a47314aa59d0e1a8c49348b588de1a2c004804f00fa21f490b84450a9a0ea44b4874110fe45ec03d807902f222d478c89a993523c0245ac68b08de489c26f80c3236622d479186db0e964b2479b88270e26256e25a89478cd210d2067c009009e3d447218e79005a118c03e887d0e82033c76b80731e561a644a340cf81863d4473c8e430012118c4ad8fc9009e00b403e887d242e03fc03d8125251601e47e886a7019e296e14989278db620d43a4873c819f030c231895b1f921a9c36d804f005a01f443e888d010e033c26f8fa50e9607f439f420581fe002402783b7075a3d744ea807d10fe46f4493820503fa0aea493cf891e8a116449f8ef6840b002403d823b040a013c7ae80ff13aa01f443e921714b61a2c913892726c22362493c07b01861b6c39f874b26c2249c1904a5b8012013c7ae80ff13aa01f443f91bd1ea23c1c0938e4293ab118c23d8f8891b339747f98f0e911713a491340ff801201ec03b80ff04751d0e349929f03ea0a9473340ff875a002403883b700ee0aec03a804f001a01ec061823f01fe21843a18f591e32399c7a88e3308f642fa3a1c743111639fc73c91c11cc5222e017887d07521d044b4888512a24aa47e448859e564d7479948618db61a943a5873e8e8711ec3a140ff80f6002403b823f075a01c41db82bb00ea218407f807b14461d0e76b8cbf02a63aaa07fc07100ea01dc02787431c863b5c73c8f2b140203fa3a1c00d009e01dc03a8071019605e43a19389164e2d7c5b1844b16ce22140958e56910b00bc270887d20223cca065ce731d9e38f4791802f005a021c14b80ca805f01f4985802e90c300240388e671ea238cc7a4848121724c2a3fed18510451d468bb88228e87030c36d86a514b519c645a8f188c63200c7a0452d8e9a1a9c15692e2896f132c9294495999630fa210c5c1076e0eb416285c70ae63b4c72b8ebf1d963b7c773854f054a2a92155c17b02fa196432d802884ff170409285c70af60eb41db82bb1e92399c7a28f191eb23d8446c82a50ab233e2062c6a30e7d030e06282ab1f52030c70884891f1a12547e284b71e1619dc22d90b7018a0aac7d480c31c22124c7dc84b71e1619dc01f845b02f605dc21b92970a4e3abc021811a818705dc0bc80c31f7206cc15586311f51030e63f80c500f6030c2be849f1f1a015c25b8f0b0cee00fc22d8dd102de14b47f3807d11a23cbc7ee887f04b601cc8bd821b18e60022061c4b71e1619dc01f80c508b60aac7d4817702f212147dc827f1d5e056c0b28edb1eea06c403a93270842030a13fc2ab1f5209fc06244b7818a0aac7d484b7008a012c7088eaf0ce23e3413fc48504fd19c625b80451c22031422d82ab1f5219c47dc84911f8a1a2c3a8887d242e0d742a684b700963abc0228e11001a05ec0bc87428ea3031425b80451c22015c015845b00f91d0e0a981491db519c625b80451c22012c3a144b7818a0aac7d486711f8a12542488e111f7208ac25b4671818a0aac7d485b90b8e19c470884930ea2150482882ab1f5203143388e1109263ee42448f8d0d16231c7574751818a0aac7d486711c22124c7dc82291eea1d440b18eae8ea305ec0bb832f023119c60e280c505563ea40bd817d0ce23e34214848500523ee403a8c7e8ce3031403d86b1087619c424f4101852604023a1c1611d5d04063a081f481ff00b498580870197032c43e40c5818a1d0c0348e11006604047aa80771f1a03fc027800d076e0e940bb817d00fa21fc8bd91bd0ea218dc34584351f8a12d410a8f0b0512484c05e937e8ea303143a180771f1a01bc73e80ff00d23844019804f00fa21f490b8ff31faa0ea44b480731db60aac7d480051f7218c428782ab1f521d449478fc48e87040407f80c50e863844019886105563ea47aa8f2f1c223e343fe93b490c304047aa8f2f01fe03141db83ad00e239f415d829716bd1ff6027869902b63b6c0368e7d2726251a3a1cf2f02023d5407f80c505563ea41db85c1075a171c032806b00ce291473e82bb1f1a3b6c7dc8573052e1544673410181fe03141558fa90b82171c0808e1100d6019c5228f8d1db63ee42b982cd8aa22ec2080c1011f720b3425bc1651ee90b3615582cd1f5104061558fa902f205dc31884b681ff031407f8e1108f6118c23c8fc51f1a3ee403a8edb02b2201c7ba40ff818a01ac7c6845f0e8503161558fa9018a3f1407f8477276903fe0808e47018a3f1443091651cfa021c33480390b72172c26a83b7074a05dc4428e110ffa2c544ea828f0096078c7578b750212) (q (ReplayFast.packedGroup 6 0x34004845b0a16118c23a8f808a171d74265850a853b0034004802f00f60a740f58101259a015434f8049008e00ac0618eff0dc63a3c03e88d110fe21f412d917b0e8247f494f84b5267a3aca371ceff00aa012401580c300fa21fc43e917b0e824a7c37188e9086a3c0c7de84b511a2096c99e46e38092030c31b867703ea3c3c14984e58026005433c86db0e8e198427283258e2602c438a429d805e0a7419286e3043e05840af8f6c8fcf19dc84f46e3805e0034004829d008e0c947538165043e3a6a1adc00d23690c9600692cc853b00bc0068009008e2fe2080c00d001201240bd85c10b8e05e48ec82370fe20e2c40381470ae9031e4038236805f031c23d80c7005e030c23a8fa5096e11e47da84631f1200340238eab02a629c476b40c7818e3d44019829d1e560d6c7c483250d32015403e81011d8e21f2192c0c7053a3cac02a802f006601ec06180ff00fa3c1c43f867f050a07a48bd823f06460c9475580cd1f990d6e063829d1e5601540178f510066030c0bb817d06b6003403880ff1cf201f4783887f10fa0a148bd8741017a4b1c2aac4b525950d6e21480c7005e05ec0be835b1e0e139e0e2804900510d6e017829d018e3cac02a803300fa21fc8de917b0cee03fc21b81d3008e041c755429d818e00bc0bc829d08521d6c0238eab02be0d6c7b8805318f10d6e063802f053a10a43ad80491e0e19dc0238eab00ee00cc03e887f22f646f41ad8436853b030c0bb817d1f120a747838285009202d214ec05701fe011c755867700ae00cc03e815f10fe3dc48bd80cd252e3f343ff8fb481ff19dc019817702fa01f4468887f04b645ec98980bc818f00cc07f80c7005e030c273829d001a013c03884b71e921f9c791429d89ce03fc06380c3053a13f479180550aaa1b8c8b287e79ce64e4c4a846e3818613f61db83ad09f9155606183b7075a3d2427ec89510c10a76273866901fe00bc03d829d1e9213c4024823a89e312dc061429da2ca4e2414e805100fa21f41d4874112d24674442429d9cc60a7402a898e89cf00bc06384290eb6012402386ad0cd203fc06184e709e23a8c9ae8eb30e964eec9588eb689e3031c017866901fe13c443f917b237a10dc03b84290eb60124334835a89e310a43ad8047009219a427386ad00ee01f4028816109e24e3c9ae829c89e3014473a8e72853b172c2e085b90b8e408a07fc0c7005e00cc07f804700920a7433486bb09cf00340bc896312d245ec8de83a9086e01f4029835b1d1631bc5388d1e86b705bc51042d182f2493a14ec02f01fe011c0068033018e0a7403e805500a63a4c75f8a711d050a7601780ff0092011c0098033018e0ea44b4829d05a2015437142d1875225a443f917b0852030c4428e930db61a94066928f1e6e1a2433e8f3b0eea198214ed2d91dd504c634686b681ff00cc06384290eb603fc25a8131053a01f443f917b24190a760bd817d009e015401481c51dd504c606384290eb601ec0e6823a81ff494c01740c7805e031c019807b018605dc0be829d01fe02dc25b80b512b6096c142891102620c8207fc29d01fe21fc03e804f05a103fe04b80c30b9605dc2e085b90b8e05f48bd91bd241a12d405e825b050a03fa169c28501690a76006835b053a12d4169917b128d0d6e024800d012e172c2e085b90b8e096c169917b237a03fe49f80ff24990b4e21982d182fa05e402b805500a24e1214ec177017505be08381d281ff19a40b780570d1601f4913887d0752485c4b4844501fe20444098dcd037a2552098c86f127d031e017817b02ee05e4063803302623e449ae866912c625a48bd83a9086e01f4293804f00a63b2c0a3835b1eca057c95e8e9e8263025c0b780570d16489c03e887f10fa0ea48bd921712d211149ae8dd501ff180c3458669213610d425292b4818f0edc1d682bd018e015407f8f451eb225fc1688e66820300348b240ff818e01541db83ad057a00bc04b816f01fe3754080800d0056012403e8f0f053a25e2080c0c3096e03fc7c885cb0b8216e42e381791f5a0a5406e91c681ff01548e040c7805e01ec061817702fa3c7c799805726c23bac33f8285009208fc0f480bd064a132c79b8f230cce4292017c009009e03fc017806f018e27540808e2f005a01f41d4896911090406004802f00de031c07f89d5020201b4098802d1c6638e471384e71c923c540ac86671c6e1f9c72641318d1a00240279314820300240278f511c863cac7e4802d1d75031e07f89d5005e249c06186db001201b403780ff009e04040638e391e3e3b2c016807d10fa1d048ce9295052603147cc40c78012013c07f802f00de01b406186db124e0b4c080888f0d1603040bc802d00fa489c43f887d0e82485c0638ebf09e24672063c68b088a180c27780c30db61c7c0b7928b0aaa13f48ce8f01052604c40628ddb018d13f638f80c309fa4ac479d41019f12390c7958ed7005a1a644a2807d1fa221f408080c485a7249c06186db001200bc036806f01fe2cb416988b51f123cac76b8945018a3f4245ac0ff005e2cb4004804f116a230646283a9260522d607f802f124e2cb416980c30db60024036806f018a22d478f8ecb252a3e6245ac009005e01b4037804f11692206761928b1ec10b4e004806d00de013c14988811f123c7c169919c9103002402788811c86) (ReplayFast.packedGroup 6 0x17042dc85c71e663eb47c890a7238d0a769c483b7075a0af414e42d5807e19dc90942a39e8a018c7ac817900ca019c73387431d8613a415288c5260e30fa065c17702fa02d405ec709016d00be01780bd01964e9214ec17901ba2d8c47f863b09d23e02102cf231cc6138479940cb805e02f4065800900ea1a7c22d85c10b8e200410287f10aea1142102c4791da605647b640ff80e20b42065c0bd08b600bc92f80bd01963bfc23a8ecf02b210e47b440cb81860a7425b40bd89220a74061802f076e05ec1d6817d017a00cc06584290eb6121c85782bb10c24e2452a8029009e01d425b83ad076e0aec9c48a53076601f443f887d0e82223407f87431c5e398c75f863110060da466340ff8b9617042dc85c71c923ccc8e389311dbd032e061802f053a02f4019875d0642124433c84f10012007400d804f00fa21fc43e917b0e82032c0378f1f253e3e4436d869b0e76198439f820505261c4c2aa81f48197170419085b90b96171c061802f053a02f42788e39092200cc004804f00fa21fc8de8127249a21f43a086711f221d0c7ca40bd86420a74017817901960a8c05e82151dee03fc0278051249e39ba05ec3210546032c14e80c3005e05dc0be8f1f00aa1b8c142822b017a00cc7b284b500fa21fc43e917b0e8210d4924867305a91b8e15183211e3e0154065829d01fe3bda155c3b7075a483a151c0cb0dc60b44214829d0eb60a8c02a80511cc50a8e1d68429053a1d6c1db82bb092205f40bd86e30052071415580cb005e030c34f92db05451b8e065802f018610a414e875b09220edc0bb83ad02fa013c03882bb0dc64e241518285017a12d4019807d10fe21f48bd87410fea00cc21a86370ce607d479b46e38d3e4be2151c2a302ee05f4787803111a201f412d887f017a45ec91842a382ee05f4151825b017a12d437188c1253d1b8e7758031272e47f2151c89111a23baa065c32109220a74061802f076e0eb4004801d01964854371875b00e20a8c15d923b267a4e244818b6311263882371c29d09220c8400480cb242a013c00d801d018600bc33c8e39005a01f443e87410f8e01bc78f929f1f221b6c3a3869b0dc51f1e1db83ad1cde19c47c888ff05824152151c29d09220c8400480cb242a013c00e802f076e0eb43ad807500e20aec019807d10fe08ac15189a91c4d0a8e1d983ad06d205e43e38ebf1cc612f404389db165e0a8c5c447c78ff605643e38e568ff739ac3e3c4bd186d032e027801d1f021d6c03a80711d9e032c0ac8f68864300cc19046e38e761c4c10286608a1705dc0be82d286430a74061850b096e0c8428580570876124414e802f0dc608543e3807d10fa485c46c87fb0c7623fc7f98fac8ff7015c03e887f22f605dc0be88e904b648c405e47c782f21e5e037924e8dc70edc1d68179057a0374317843b244e18ec47f86e31e450c8628580c3005e19e436d87470d361e5c3898715096a132c12d82850f8e015c03d832100fa21fc43e917b0e8210d431b922709be1cfc72e8293057240b477547978186142c14e87968f8f015c468479782ee05f405b871101691a4600e9244840b20d410246718d361b6c3a383b7075a483c004801b0cf21a6c00e86db0cc21d1c1d985c70ce21e043cc821524761c52338c01b0cf21a6c00e86db0cc21d1c3e34631810e2332317c6910d323cca285c0c3005e002425c805700fa21f43a084910a1618bc02b807d10fa485c10a88d910fe46f48bd843b043e218c8e88a630ff6049c3cb462f887619c49c4902c8a1700241db83ad02f201bc40944b98036007433c86db0e8e1a6c330873b0766171c9884491805e030c25c8f4508c612447a480330c623d6444580090a1618ba445c033053a12e47a284631103030c0bb817d016e02d425a825b050a3bbc33b89148c6300cc24884b91e8a118c348893d244d18be7b0869500ae01f4913887d09be485c733806d1101142e3a3869b2561124625c8f4508c600bc28584911e9a00cc3178f448a17030c017803309723d142318057076e0eb40bc850b096a132c004807d0c6221fc43e8f4d22f6485c0ea91fd1eb23bbc7f982151cce204e15e80dc8a17030c25c8f4508c600bc2858f4d0c6300cc317c05726fa01f2285c75d0c5d12e628584b908f23d3225cc50b08b612e403a8ec3053a00bc34f817b02ee054c74b811b0b2a1142285c4b900e2399c214829d0eb63c6401780c30a163d340ea8f5900664302285c4b900ea204a25cc429053a1d6c017817b02fa00a4019850b0c623d3425c881382b63b0a25ccf4d038a3bbc33b800909723d045c393271d2d12e67a6808d097118c678c83ad0766478493e848b1ec20dcc76183551505142e23c8e5a853b00340048047053a3a5c017815f0c610a760068009008e00ac01780c3053a223c409850b116a087c52388f302be0034004804700563acc4458e5291e73de4735888b8d22222a474c87f10fa46f490b84430c6e1a449098f0e916b00341688008912b137451c4813805e223c350800d0012005406186790db61d1c4099238911f225414e800d0012004c00a80c3005e19e4447800d1e3e118c0158f330fc61a444458e62912b003400481eb00924e74017488f8db61d1c34d86611027204c19248858d324222409d2b104091b8e02a81eb00fa21f43a09217253e280c8278f908a17)))) (q (q (ReplayFast.packedGroup 6 0x4c9c6f485731af903fe001802f014638040658de1018a381c706847d01fe0cb46fe40ff818a00bc0018e0701463804706847d1bea032c6f0842901fe1d6c9998df081ff381c7008e0d08fa37d400684a12666466c6f840a38196031401780031c0e027c06183b702ee0eb426580ff01460aec16081011c1a04846fe84290eb600ac0238049198237946f680bb0a62096c8484121805e000c0808e0d018a381c04f846b0d16121a080c0c301960edc1d680a305821d2c36d82bb01fe00bc001809f099603147038679042a46dc99e87131bda37f412d803f08be42442978fe2814703fc06580c5005e000c04f80c30202048435082150146139425b40a3843e37e404f8ded038e37847038df502f605f470a829b014605bc6fe845f14ba2e1c01480471bc905be6fc8e07074a16e41d985c708521d6c02387f51bca150c1988e190a621b52090c101005e000c0658de1018a381c6fa809f1c1a048470a829b0d0e05bc6fe84290eb6011c4638de482df10ec23584e9093e338a090c101168e030a080c0ff005e000c0658de1018a381c6fa80c31be20a5c02d81011bfa40b4462891902423834235897f2576385470e874b255d048601780030186031470380ff019637846f8805b020237f43ae845f12fe385434d92e2820337c46fa84fd1c2a04840808e0c824319a423b898e820310a40bd817d020200a40e2939a81ff000c017809f0186003425b40cb805e000c04f80c30196003425b802f0006032c0388dfd018a381c0368de900de37c434c804f1bea030c7008465205640e44a28e15123638749b786a314b640b2065c02f00060b4404f40c7818e3e142388f80818f117c22e8f9e80070b4c061817b02fa031c00484b70006071c01484290442032a001c0c7001205e492780c700120b4c061850b0006116c31d817d076e05ec1d682bb01fe18e44e289c7005103fe001845b05a6031c07f8008818f01fc001c0c50b82171c001800900d6019c2b980c702de3d147618f4d02420b320b7c0c5000600241d68069076e019415d816f018e01ac2e085c700ce15cc0bc812120963afc14b8e5682df01ac2e085c700ce15cc0bc8b5f16ce161c59340c78006002403585c10b8e03140338573018612e40b7822d018d05be1d68069076e019415d806b1e8a3c6431782a2818f00240358065075a01a41db82bb27120c845af8b6716c610f422c400385a6031406185c10b8e12dc28580c7262e01ac034806500ce15cc00180ff02421a6c34e829d04fe108207fc17d02ee02d412d9253096a0542063c2d3018e03fc04140cba4a6030c0be8177016a1bfc06580c5024208120a8c677146903fe1699253018605f40bb80b50dfe142c06584b7018a01ac034806502420aac14e863a818f0b4c06184b7018a088411a92fd08a212e40328067053a3b0c7a0815d1e99031606380c500d6123422840c7818a10a401780c302ee027c063845b090a122c7008e0d0cd203fc3ad802b008e01246f28ded09e2386433e815112c64d7435b8e150d121b6c91c87751c3905468bd91bd241a0b5425a825b017503fe2458e0d1bea116c6f8868d26664a3c6f0896100e21d0407f86a5157e461c149856503ea017c6f440ff80e21f8a063c0ff005e030c06280c71c1a291451140c7813e10a41ad875b0a16031a07fc02f013e031406181511c1a03fc1ad8de1148a38046fa8429076e05ec1d6817d0eb637c415d829714aa00a40ea8e1509c2338a0a8c02f013e031435881510cd200340b7896326ba1adc70a86892302158c70e4151805e027c21480c30eb6172a062ca4502a200bc0628491013e25ac3348dfd0d162004700909b12c6258490b855502df46f48bd86690056011c02484371bca05bc6f64555805e027c0618555009e110c26f8de100de172e285823a8aab155426f82d11bc10546062815108a115560bd817d15562ab40144151948a124406283b7075a05e40348065057615547c08e6f08e605422aac0c5092229142aa83ad00d20edc03282bb0b82172c03380c30b72171c3718e731cc6395c233902b128a2a948e346e3818a12441d68069076e019415d817908c205422aac0651e8a3d2473384672459124652288011f1200bc7068f51018a0edc1d68fa508a201a40328491122e0aec5008a5888a34ca400440c5900205ec0be845b08a2155424982d3018a3d447c48fa509221b8c79581c70052459473c84df13c91b8e24882952761124603480651e560a5473c42d3801a010400440c5818a030c0bb817d05a61242062c49108b6030c1db81770b820eb42e3817d016a02dc12d84b50dfe18ec102806900ca019c14e82bb018a15ec001866b146908160be817b262e08144fb8028840b4594102467180c6221231dceef007e2202102c1c70556278c47f863b040a3e047d6863180c625fa2aac801005e37f4706849d0d1600bc04f845b090d13c6066830f1135121e33480c3099605dc25b80bb0092096c6f691c905a9114622d8801005e030c22884871bea37f47068df100c613c43a591c11c2913c624388010939121e243849180fe0022243c48701851146061845100d20024243c0410195114622d8801005e030c0bb809f1bfa3834345849d0996032c05d8049251e096c6f68963237a0b5221cc69900c61d0492381f486430edc1d28b3f045a0a1a14ec29d0b96) (q (ReplayFast.packedGroup 6 0x39061eb81e31ba138fe32986590e7538f61eb81e31be938e6353873c98ff1ed40928c7e9c6f1c7c8644e3387a244e24d4c5210f921e744d44e2f8fda23a2715c4611ff5376e1fb8dda9c4f0bd41b448ff80ce23fa708c0971c2138968958d4c986f0f442f18c36904b269441240bd817a0a1a710c7f5066d22062f7888098f303ec19840d7801e035a292c5250b9904d630383f7092a04d463c4e1d86360ef270cc1e3066d38564d184190935384620c82aa9c1b0f5c0f181110661380617a87d106d5339e6738df980ce05326fac041050d376e12682bb22be030438f8ddb186537c610482bc9bdb01a492e4de980d2397a6f2c03f264d378699b83369bbb010c19b4ddba25243226eac13f202d1f3638187cc9ba302b41434dcd824a37262c091429afb1f5c0a1836c91b317bc46c4d4d8c1a47fa25fc5df097e208a68fc7b90f7a25549554cc185ea2fe466d8819198133e61f2837b082533de91f879492bb1854205895c99cf0bdc077833099c70f144104ce18fb620e2665c2130575330617a8cdb0802206c4094cbf8e120a2a658c1dd0661288e0ee833692bb257451188e88e3b182438e4c9f913626ca63fc4b718f344a40cd426f896e09bc0cd4c738b66170c26a4c6f839625aa596c3eb165930fe86490cd186530de41191590555307e2d89020983b206c12883bc97f30f5c0f287a906652d1e38f8768965b26644d284911135250e059894295f707943d48336957f1e0c31c4aad8d9e0b940eb8238955744bc4114aa582f60bdc89d4a5d8bc60f4452e818295071b243d4880893ab03544ea4a7183ae08f2531c111230529768ac88bc94b7078c92a4a59851e1d84143408f832202cc0474a55821604440144a4791921052522c3d924c90676896819c94731b6c1444a3587ae0ec418d828692bb08344ae806f04fd288e80c895d00e6069a510c713008e4cfa501c3b107460edc49c4a0183fa01fc11e49db87620e8c19949d581a600a24e3c0d503fa0b124d4c2f90f01269e3698808913b05ac44e890092ff2bec57e866092f31f3c8f3496b85ee00a24adc2d7050d25461eb913b22a60be4330488b8bd6222c2a049438be6065249ec1fd01aa0afa49cd153210a0ef2498c2f9077924a62148498924f0ef48a982510cc1246e34880da922f24a48ff491592c2485c7f94903803e0532265c4cb0a1923fe032827e91e7128424c806b230d22162f5888491d31854205883891b304540ca47398e72198218bc317051d2336128914e918316742a348b587ca453244dc8790825224e45e80fb0f06151a448c6d105be1da2447c3dd01660a32446c4030779222e2e184cc910b06ec440c3d7022a02cc0ca48678b3a04542a3486383be0902430c2e5059920d617a81fb06d5204e33087d504120daa408c1df0cc11fee17a86388fe30c6c14747858f0a4bca3eac7cb0faa198229bc2f50a6d1f8e0eb82408f9b0f5c16d81e50f8f093414447758e621ccc3304773901e47ba10fc461043d05be241816e8187119c061475d878a4cba3adc46d1fcd1d3623390a48e9719dc84647478d16426a3a1c47326651b8e02d90be8dab11dc97642cb8f560b2a243c5ef090d0cb62fd832c8ccf199c9dd40c58cea031231dc057196115861e485608c730f5c7f641cf8076073a317c0612071172e02a91ac8b7300dc8c445af807e42420bac05b258d03b60ba80ec8b0f20443b942f383860bca125c1c10495130e1e684c2896f183425b449587e21252155c3d10555155601f91fc8a17018c81644fd8bb641d2278c479259d033601e80cc89cf01849454205863e0812272c077134d135e1fb912b224e183425b819b0f6a04942ba44c38bc24dc225cc11303290b2e17a8115059512de1fb883089530f442f188a1225e060c7ed88bc8937176c08283d10305125e0fd926c892b181425444918c1a44ac893819b069220c2245c5ff0c39121e08a87ab0a8911662fd85d70c3911467208e3f0b99048e091819a8843181c095819a875b1614310435d8c3a0d6e8f68830865b15fc8a142638802098a190c4a50bb216ba169c3b10742075c14442d1857a0b040458938859b0f5c1c881d709863fb2155c5e303090a8e1d5839f05ca1c24146429d80de497214ac7cd260109fe205927e843f1a2c334926f0066258c4b0917b242e10dc2c0835c840b03c40c941d580aa46720b7c66922d24b3a090d17b237a135a080c067239903fe0bd817d09cd032e3a68866818b0c3c0e940c380c64292051c4dd1285027e1118334811b185c42f402fa51a07d2001c0c3076e0eb401780c5000637d470380cb1bc2028c70080ff020237f434f8471024237c415d8297013e0234671409f89c24be470a408d805e000c6fa80cb1bc204846f88297075a0edc15d81011bfa10a407f80c502f60ecc0be8179013e02340e2822b005201d42258de906d21252046c02f018a000c1d680cb076e048415d8df51bc237c414b809f02de023411b416f9c0e16e42e3816e813f37d46f08df1052e0eb41db82bb013e381c2dc85c7008e05be6f285430a6233da090c0c5005e000c70380a31c0203fc04f81011bfa11c4214875b042a011c6f68de5170e125a080c0ff000600bc0518e01019637840628e071bea027c26f8465052a37c410a8ded1c0e3804232843b0b82171c33b803f0936087c6fc8b871bca) (ReplayFast.packedGroup 6 0x45be8b79006a36f0f6c41551ada14a26c27facff5129146962ff9082a33b17fc1f591f8a337007c00880b8a3131eac2a4517d838a45f252dc3d70512296c146518587d61dca8c1c5d50bae2c828c0c3d1192d23661ec88d8a217147c885488d82f222328bfc3c30309441623d8463220945f60e48288a2eb11ec8b7c4611ff945962ea85d115d139be1e28e6ea2af3a8c93051458b162e7a8a1c6e7000544e62e985d1177542de85b8b9aa1f317542e88d6aa1ab0fac72f507ba0f643e41aa90d4a26f2d5c5b782c9175144d62c58b3286bb17fc1ae452585ee149219cc7f9067114961da82f90a4944ce1ec8c6f066a0ccc0e28a54a18717cc266487b838a430a0ccc60110f6066288fc9c5059226fa885c2f723e143c63d88332a1df17542eb85d31849437e2ea85d31785249e1eb8926a19b17542eb85d11859430e0e38236a17f43f4886846f200522a6454819aa17b180488f819a833b0fa40ce4983902e0bd44c140f9833e03e2592cb25165542e630b81ba9c4f01b40378e26a16f2d841648b48a16b17542e98c56949b0f041e28a4ca15f17542e98d60a14f0f640bb896ba2a625ac1de50a591ee187a850c29b052e437a84fc2a521dd397e1e28e5f19c5426e1bd875ca12f44bc8624b25964a0b2459350918baa174c2e88da0a11f18041f49132975f162c5d7506b87820f145aa4903802e240a781c79b1e053f360bc906b034d23561e888a1225e0aac46a80971f994236330801503d1035e03280d70105422634087b2a10b01cc8cc506b86c60ef26e8c1d91ba10d8e1b1906a9edb003c7b6507586020ef2835c0f50efb1df418050558bda15024a1c3dd128512e62f783dd015a12e2828c61325313d262008f48a0971f5c0a4410985de0422823c40d037140e602582869fc30bec7f0502d837e4d640f95027a0421eca811c3c5104540863e485210ae1406e3e487d30df13bbe77793288ef71aa43bd5017808a4842808c245078e21a27f6c709111d3f9e322867f1ce93f8e2bd85a09fc30e2c24b4fdd86f20c4a63fc40103f60fdc306849718fe0daa2d4c5a910453de68b186db1ef13f260ec8fc89fb70f7c1de4fd787160daa7eac5eb09a904261e481091e5d3f4600f801901b53dd63e78f748f8724bc3e14fcd8dce0a2a7e4c0b1050d3f1678a88fa8eff1dfc29183009e8b0b641fd83d51e8935361fb8d4c9f7b0bf41b54fb985ae07ec2008dda9f6b0b5c0fd840122bd3b1e1f58ec69f5b1fac7d648e785de239a7d6c7f70f013ea611c8fa5a64608da473c37711cd0bfe40c82ff07793e7e32a865b0e753e6600f8011016d30fe8959127187d3e563c785db020e157a7aed139117a03ec7ae4f919e5e456427e4f8d8c263dd2783c3d11e0d3e261be86070ac13c1e4d589b31e1e226a084c1091e0d3e160ec80b105153e0606d81a69ef3191439e49ad825a26b27bac59525313d367a688f89a9f0f941f58d4e99c310146704f718d3e19827b6c00d01b5394e2018e529ed3018c8fd850a9ecb1b4c11f4f61880207ec16e83871ec222bc4d884b721921ed438f910a9ec30e1c16e83f70c1a30cc0cd80c1024a3d667ac82629ebb1e0c7354f598762125a749ce9311453c3e1e88f0e81230ad40484f5585ba07ec148911b033e098a4d6c3f10f7e26b424a4f51840e0aea7a6d12b18653d26895912704de0ec461f4f45849a3c544d588ab187d3d0628184d09e77462c2e192009e6f1e9c3cd87369e67178c2b04f2f8792177408481829e57178c08490bc9e47228478fc8fb1e330f942094f1587a2178c450912f1e2930fe1fb8c3e9e2b0aac8ab88229e1f22848979139061a22f2785c2ef0bc6040c2b08f07a2de0c4a781c7a70cc120962f183d1104a0aaa39cc42d0a81027e04f83388e6f1cdc39c4eff8d4e1cea77bc20f05893bce19a804b06653bbe00b800d017112461f88491113d3bae30683f703353b9e1ed87af0bda20aa619c3f718653b8e2f584d50b8615226a6c413225a353276fc253015249da76dc71f01820afa76bc5930a3a462a769c13f21593b3e33e871483cf04440f383369d971d542674ec7993e20ca761c1c9038e0af275fc61110711e5e160879705793aee33f87149d6f07fc15f4eb38e3e20ba757c2f50f521e744094eab90364b42753c51d0b2638de2f585408487449c71b880f07de05cc895912718660d3c06088ed04860b0209cc13f027200a21a7c3f10c1a12dc1a7819a926320644984ea3808e012419b4cb1808e32c212cc5eb2395024604882589d3f23fc0414a638be60f645314e9b87b204446584e9787821052456c8ad1d2747ac0b54e8f908a06e2745c78301f614ea6bec4031af92b1e5638ac9005129163d58a449cf31eac2f78e789d0f21640dc426f8c1a0fdc895912704dd3a0e198868106691dde0d187769cff100c1b54e7d80ea0532179c2f30c8537562018dd4911b0bd4446427386660ef40e6824304e5204608a8a45066e0be44084e79822a39aa73ac239048201a48cc4e7383be0cca737c3eb082939ae2ca91309ccf184c0d34e638fa20db272fd1370829397625d85549cb717ac2664e57a3d605a2729c6130286069a20cc4191361209645388249ca318548a346079192104a091c6070245393612682d70511391e2ee8e468a5718242954e498bba0f0c723c1050305390e03280690575))) (q (ReplayFast.packedGroup 6 0x404224808292cf0ed41d782130452257c1b58429008a206c40c85b70b8a0714330868103be3ce40668e95020203bc2b2901492bf10a440d85c9077616fc2db81c506e21dac3bd8f29091219fc3408f251e62339479c490584260894114814b0aa21aec4b1917b0e82206c2e48819077616fc2db8817038a00044b3890508521aa41b8856f0ef61f7c340833d12be3ca494e8f3892bf46cc0f9829312be39dc94e8e84920b259c0008213044a08a40a585510d76258c8bd87411036205c84e8063251224148d88299205a3e4a8d8c1f3067a25ea482c3b910320ebc40b8293057a07cc351833d0fbe159c33484371f0e149c482929d1d4246c47cb509d8426259c00082250d76258c8bd83b9075e427415e89470d463c8402e8e6500ce206c40c8817038a067c92780d90e7638c40118775098219fc798509d9e4201748dd8e6492cf084c1128229029615443a08967213a4a24790805d1cc94a268d980631ce142761da83af2139259e4b3922f876a0ebc1098229213b0dac45d4967a13a084c11282290296154435d8965245e1d041dc83af05764a244b391b31d120d1c736496792ce3c72944c1ed251142761da83af042608a41b58001044a052c2a8874110360ee440b909d05762d6c94491b30532455474052899036205c732829b22aa3cd284ec429076a0ebc109822906d608940a586bb12c645ec3a0881b077220640e2909d03e625ec15e86a5056e1984244867f1e4a404c79851558d4a1d1284ec293076a0ebc1098229199f0dac4bd45518e823c6c7a1868d01a23b1435d896322f615447b1834724923c047a38ccf2057123484e4ccf9e9e000402288c7235e4a7474c85271ebe0cbc93345518e823d0c35d896322f603447629217103617241dd85bf0b6e07142a88f4f199e3d1c214876b0ef6122433f86811e963d5c6728f5e999f3d0c0688ec5102e142c780924105260cf42a692a51eb618c48ef8e688aa31d0440b83710ace3d1c2858f0105260cf49528f5b0c6240c4734414b844a08b44b0814b0d763d4a0a5c961120e08a4109822d008a0ebc1da86bb1ee63cb46678f8b00c615443da886d128a0d1c924836b1f6e3b648aa88c5123249042a6814b033e39ec26f8fa70926484252fc81b103207143308681019a3f3a2a8c22d0426089411489610d76241c6678f8b008a07147e992890aa21a8c9568a5e8aa33cb434c806303ea231448c92411ee60ee41d783b5057a3f2c318902b1cf63e9c06e819f06d23b642a883451f6e124c6634a5f920e206c40c86610fd61f8452f8fcea2af477c15d4a5f9f6e009c1dc83af0b6e0ed43c18673019a14bc94e87391d5a10c401c8a5f023e12d472282bb0c72455a956c22d042608a44b086bb1e5a241c6678f8b0d32018c94481f5118a2464920854d1fa6011440c83af0b6e205c1da85c50c8a1a040ef87df1f9e0da40668ead01de047c3f58540a51308b47e982131e5a206c40b829305323f2c816c6a30e893396336852f097610c2667c22d04263cb4112881b077217241dd85bf075e16dc2e281c50852333c7e9877b06e2198c33f868103b63edc2a08fc71f9e14bc94e8431007212d425d8e451f4e4a2424482bb1cf60a5c6724ccf845a084c112822908523cb47b9881b10320ebc40b83b5038a1ed434b834706d6333c33086630cfe1a047e38fcf0eda40b47e592ad256b0a4c3a252ad9e5a0d1c34b806b03e6230c49792ad0f8940b614c86d72059333e796834707720ebc35282bd1f960a646638449091a333c7db855302c63b640808eaca5634a9c89e8fd8a55f1a2c3468f20a557485c3a091b31e6a3fcc79052a99e523d3c8d98e76a52f3e2c2318e0ea51b2fac3788bc0a51714bc3398794a07f0c6c81f444780c21564223527f88ba12ec3378443000210d293ec5eb2572152293cc68d005d49b624591f51e313a4e0828e931c8d49a61f4860123f1499609491ff06f222b2923c3d72276307439f52458fae051a920c699248125ce260803912e64d2a91fd23f03a548ee5239122a46f22847194c9f993e420a8d6c5ff235a420a91ac5e50a8148c62e185b50a8148b65d984f7178106060c091790c3548a609483ef217944c62f2859122610c5e1eb83b1062d489e9a38713103649a2912c56125a6108290dc2ef13593d367a68416a42b17fc1e283eb0c3e25244a58953224e44bc43c90831042104c3da878306ea20228dbc7a5236d460e2eb918310962c7a3d6c70b0f5a20aa858c4fd0f1e42c28c0c3f506b93d561c38f549c030e1470049c7880e271a556c3911559219e3d588668e3b0f0c8c042cb87ea1c72062c3d9059500ee01d80c4876f0f2497b43a5876e000c37383a5051922660318898a06301b481842d19d860b4285dc6c521751ff62ea87fca41f13dc310520b87e233128f3c3c323cd0bfe0bd82fea1370f9484d50d38fae15c27fac5ff1fea187222bc56508ad42fe1f583e707ca335a850d105217e11cc803509fa142427c86951fd879e20828fdc5d50bae286a8f8c3cd030946061e6918095570f1455551ef8d521f7a8f3c60703094796450849aa3c347fc5cb51d98bfe180459e51d38c02486a8acd1592189473e1f48420a39701cc935512589520aac1d89124a39343145a251c19296187a22bc07508ad22a6454861e975f1ab433046e58b1e2eba12bc2570dc9) (q (ReplayFast.packedGroup 6 0xebc0e282270cf63d0c11886c10d8e1a6c15e8f7b053233a2118cf431e3a206c1dc8819075e19843a782bd1ef60a64118474f8e9e21b640b8e3e8ac70ee41d7871f05320af4118c6d314ad052e40d8819038a10a40a58f730cf63dc20a5cf1d038a033c01e8dfb00aa052c7bf8697076a0ebc1b584290d6211ec11f82310d4a3dec947805512c21d040fa85cb0526240a118c6690d2e00f46fd803300aa06fc40d8819102e0714330867f0d023ddc7be89050eda258c4b092f322f61d0436b901303ea3dec7b582930eb21cf20a5c4291036172440c83bb0b7e16dc40b876b0ade1aa43bd845b0fbe198c365833d03ee3dca067c03d10320ebc40b83b506d2052c11382311bf63c747b98ec90d1a21b47bf847b251e033c7b386a902b61f7c2b18f6e819f1a3402a80cf12c121b601e82311bf63c74764814b044e3dcc94a874112c221b423d86671efa0b0c0a98e9c920b19a423d86b890db052c11382311ee63c7476492950e822584346827d0fde3dda26cc02d0cca4eb2118c14b044e08c426c86bd029608c426c886d08f61aea436c9610e824ba4482462f82b23b7226cc227007a383c6f98deb252a1d044b083718d1a19a435a42818e76385a118c14b044e0ed41d78369007a206440b82310502383c6f98deb1c3e1a3406886a90e821f7c4b085632406382a140c90505021aa4317428180aa10a440d8819102e071433086630d020a0435e84d90fbe158c1b844d989b23ba21b8c68d00aa136435c8ee51daa0dc44b146bd82b23b621b8d17b09e10a0640c881708f63f4c3ef84790ac63eda118c14b044e0ed41d78369007a0dc4118929708f600f44368dfe846308c414089411c1e1af46f9494182b20a0640c88171db23ba476692af0fbe153422292a105010dc601e83711be624160ac8ec086e300f41b886a31c3e18be0ac8ee886e31a1401e82310296089c40586af0c5e0d146f58dcb1db23b34770846f06e2258c4b0917b242e49048dc860309c611bc3348033086e10d428a8dc90bb24d8a436c03d0d3b1184707462f8d0a4d943a08961044e18bc34e47ef8cca1ad234ec685007a3e2c34e913d0fc23e5a34ecdff09061fac7c3462f8d0a4d943a08961044e00f41b881590502383a1b8cdeb1db211bc89e87e11dc9052e01e823f0d8a07141da83af06d200f411f867b0296206c40c866110020dc22a8cf1d1d923d9c4a28f7e86e310a411486d30b7e1714214857b076a0ebc1b48817150a2acc55e87bf1efe3cf41a28ee8845308a470584631f0d08a622f84791bfd052e40d88190b7e205c34e87df0cc21fbc9a840b988ee11cc7d1403d829602e401e822904260dc495784611ece3c8476680d10cd24a4a274c5270b41124e23984611f05111e23084771f0d02e601e80b9045a084c79683711f161a641128f5304523dcc01e845b008a0ee42df83af102a205c1da83691db225041a288c512324bbc15d8e7b034e0a5c61e8cd519ae0fdc249855119a21754317857d1fea0d7427484468c5f17547db84652429154631a86331f4e18bc7db4493845a084c79682291ee63b641a283af07720894022803d08b60ed41b492ef05763d4c73d8297198a21646694371807a01ac22d909483e3206c40b9154829700f405cc45b202d00f6116803d017207c47c540b9807a08b40a5874104523dcc1098f2d044a3d4c1b88ed9242e205c03186990a163c04920929f02ea0a4c19e80b90a9a4a947e541f1807a08b40a5874104523dcc1098f2d044a3d4c1b88ed91032205c2498e7b052e016c0ba81f124921a1419e909d1fa5124e1168213044a08a401e8f5302961d047b98f2d06e23b648f4922e86e3206c40b805f21160d1494f868503e24ad47e5403d8296485c3a08229044a084c40d83af102e0ed42a886bb12c645ec01e836909261a348d98371120a20642df88170b8a3b2472c8ed500ca21b4774895f1d9a15cc03187df253e1a8c770495f903617241dd85bf0b6e071421486a90ef619fc3408edd1dca33947688489131121b676a85bf0b8a1ed41a3886d0aea07cc766829901c63b821b8d1b30d1a257c7648e5906e23ba41a38f0103e63b3414c848d056e3b821b8c81706e23b34031850b24824a7c149854d254a3b824afc68d1036205c482c05f21164a540fa929f1ef63dfc149902c8927084c1da83af045200f41b482250296154490b80451032205c7608905255e3c84002806109ce3ca422284431e7a15343ef86a325563cd473284dd00ca3c942498082920b00f41098ec104523c74022890500d61234041490582ba3ca201ec2130d76258c8bd803d0d0a1a344b392ae807b084c1128229029615443a08819102e241401e91b303ea4d94149833d0172257c8abc6a9213b15bc3ef495fa42e1d0494f9365067a07d414991b30b9220642df85b7102e17144af87df0d4625ec8e3495f8a9a11144bd8e7081730cf411480b9120725ec73640b982961d04924897b1d1100f64828213044a08a40a58551242e0ebc1da895f1e4211142a680b912060dac01e490390360ee41d788170d46455c3a240b9a556477c732403d8426040474a8f2102961aec4b1917b242e011479e92bb1e52240c80b84931e4a00f48499013128e38c479884b5050a02e24afc21304521aec4b1917b008a0ebc1da895f06d6259c84e8e95118e40ac794509d80ce) (ReplayFast.packedGroup 6 0x7c614281f084ef021410a803d0d3a088e21d8085042a00f41979297010a0854197821100ae10ec019827710fa485c28b82231f963fcc1908e7a8447015c11184430d2a0c8a28bc43b00ae0cbc0428215006609dc43e921710fe45ec7db84f11dfa3f3c1b3c7e11fa50c861908ed909ce0c8e3f58fd286433dcc037815f1d5a03bc0cf88dd0a7e465213bc085042a145a111c81b102e1a9c3a2873b057239ec26f87551f4d07c625a871a81db206440b86ab06ce1f7a042c03d010a03b40f88df304463c8410f8f2904ee1fcc79e4277843e3ca43ff8f3908f6199c4b1896122f6485c16180cd09ce149c74a8ec10096431a111c47b04ee3ca43ff8f390fe63cf4333896312d245ec1d482c30a4e088a13bc42908f6206c2e483bb0b7e16dc0e282771e7a1dec3408f3920e613c213bc47b0cd200cc40c88150d124eec46389631d2a45ec19182c3253a149c8448f38844700cc0668e9500960c8c08f80ef10ea3b020f8c277007a02141118df701da0c844b087412366378c0f88dff00c64a7c70b850b05260a643518e1f252a37ac036921712c645ec33484612576226470580ef0ffe379c2c38e1a8533206c40b874483e309dc01e80ed064225843a0868d103620640e284290bb20a6470585790d4a07c433082930d0207d48d7852f1c3515e613b803d1c2e00f4042822304ee37dc19089610e824a7c00085d90532382c4b1917b0ff24a7470d429984ee00f404282231bee03b419089610e8246cc6f1868d05320cf43f98e1f252a37ac2b285788bb309dc01e8085044637dc076832112c21d048d98de300e2116c15b8e17253e017c6f584771c1615948d4458788c2033214cc1f31e020a4c14c8dff03e2385a1b8ce0308fa382a190c37101d90b0e334847b25c909f625a867f04f70a1438d427781da11ec07692d912d20ea4019882884571a947c5414b90360ee41d788170d4a0adc15d874481db02141158f2d007a03b476c82770296383a13bc391045600f4707805504463d4c40d8819038a00cc03e887f10fa45ec3a0929f1f9609dc7c584290d4a1984331867f0d024b9421a8fc71f9e149c29784bb1f6e3e9c9c58a5f03c2006408f8eac84ef25140ad8fd30fe63eda076c08507160e441158f2d007a383c1118f53006603b413b827b105210a401e8e0f00aa206c40c81c510fe21f48bd8741253e3f2c352866114be198c0f08ead0ac64b9213dc47508f23e9c7db856511ae39f4322801103d109de01e8085044608ac1c58e0f01da10a40198f2d00aa3d4c40d8819038a076c33086a51f964a7c46283a91052052e23c80ce81db383c0198f2d1ea63e2c94b8699117639ec0ba88c5075220a2067c8051f6d021601e83af076a033c0a5808504ee03b411f8f2d0b0e0dac2ec8f8b0b0e3f4c1a385c90b6e0b0c172827d04f63f1c26a8e450982351a161c32101de0b0c40485651cf917660a5808501da3cb413b85871fa64ba446283a900aa10ec01985168b0f05943f58fb68ac7149c9334517807a4a5c03e433f82ca3eda190c15f1d5903b636280ec846318d47d140ed838a19ec076822704ee052c01e881b10321984190803304621fa479080551f364e4c97443218b7e0ebc40b83b50b8a118c3f4836b06421b4c55e8a850f7e2acc400857086433cf47b183b9075e1b3c369886d057a3fa414c8a5684ef02140a5803d038a383c113867b0d8a03b440d88190cc209dc140c7e91c3d09de6fb8df310360ebc40b83b50f6a0d1c1b58231150a158c36882808463200411440ed903620642148f70810b052c067803d075e0ed41188df30d1a19a40428dff01da000402d8de323d20dac70f83470d6a00f470f86690d1a206440a896312c245ec3a092f103e60a4c489854d0aca1f14705876d08ee231c70d84371bce1a044b340ed807a02146ff868d1032205c1b889610e8249249b28e1f067a455a042c6690d1a00f40318461131a387c042913d0fc2386a042c66908c2018c4c68e1f0d1a06fc6e281251016205c4b1896112d245ec3a0921703ea4d9422291b905260cf419f854d0c064a9470b863109c61c946f192f300da09dc81485171bbe021401c886b086e10d42ec832111de03b40668586846308c4197c05708de4dea118c14b019e19a423d8231065e25048bd89630d7204c495791e91e792506067814b04620cbc23d895f128230f479c80cd1d2930f623d86691032205c02a81f7067a057c3a78ea10ace47ba4afc669006611ec21a84b525ca149c067814b04620cbc40d8815038a012c077895f00aa05940fb833d023e046c0ef81d70e3630f47c7818909b238ea61ec81b0b920eec2df85b7085239f43bd85651f85257e077804b103617241dd85bf0b6e07147908f3d08521dec0ef811e865f11ec33483af076a1ed4344836b0d72258c4b0917b0e824ba47908f3900ea13c40668f291d2a15948e6423188f619a440c88150d02257c34486b912c625848bd874125ca4ba429387b3065e08c24afc68108f619a440d85c910320eec2df85b7102a07144af84290cc21dec34286b912c645ec972894112cf149c19787b292bf3e6c0b287e51f0d25060af8eb8920b05947e049039e52058474a474f82ca057c754423182be3a520a5cf1d02963d9c1188f730cd200f46fd84630d3200cc360c055267108c601e8dfb02963d9c2318f1d0772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe694d8038886b4bd494e44318fda3eca157c2af01bd0cbe40d83b9075e205c39d80df0d4e0aea190c6a70e890b0e02e84df237109ee366892884ef1ee49794211902a205c212863510bd07c640d8817055a38e20f4c42710bd07860b28f7e829735fc3958d92819b03346ff8f8308fe3e1a066c0cd1c06119470540cd88d211b47d1408988f611846ff4085a446380c2378f8280ef3e2c22e8fa680c306fc7b4403d807a3e1c22e8fa2807b11c422f8f828073206c40b86a502961d6439d4007810a001c22d929b000e01840428215007a37fc23d8f8a800f01840428211042a001c03b8f671f1600e433f868103c2077c7c78f9704f61aec4b1917b0586033429392671d4100e6042821500c201dc7c5866900723e0c1078f4704223d9c003803301120c840f481dd065e09dc7c9935d12c625a48bd83a9128e01f40ac84b5009e014476681f1261e39c213bc81b102e1a9c13b432f9f1e206c2e488190b6e38ec26a897304da13047c98a43247107a6044832100ee01847c78085042a3e2c334820f1e8e206c40c81c503d2423402486a71c7625cc7c94321810a083c0308077042a3e2c1088f67000e0ee41d3828d0d76258c8bd82c302b2149c0af8ecd257e3a82044c085042a018403b8f8b04223d9c0038033041e00f440d88150112258c8bd82c3128e056429384b502be3b3438d8ea10fc60764933408980c201dc04282150d763e2a03bc1c5010a088c0ef81e10d0219fc03b86ad0072001c108821501120c8404282150422001c01c81c504461a04356807703c2077c04483238d7a3dca190c323064218ba191cec900a624da190c27b02b23b9213dc6bb12c645ec16180cd09b205642938e8d121a38a2044c0891f4e3ec41918ea50d76459c06640898b6e171446b854104f602247b9427b806602247be8f6f20e64a72044d2670e9d00e60e2808500721a04111806101123e3c10a8f8b000e206c40a827b096a12f438d82851c7509ee334803320e610d2044c085042a071401c86810446083c277803d1036172440c85b70dce133424e84bb155235ec91c87688073001c0428215007a071401c80890642088c331832f086209ec35b44319db200cc25d805327310cbe03b86ad0ef213bc3568077227d0c8e2db85c501de1de480a432181121b9c01c800700c2021410a8f8b256209ee4b1917b0066404a044c0890072001c042821104f619fc0f081df1eee3f64958896322f60b0c06681590a4e3ac49338edc84f7022401c800700c2021440d8815038a088c7cb913d00664e7c4b18e3b22f6483425a827b1f1d088e40d881908522eba044c061010a085440d8819038a3e2c7e384290d5a088a01cc00700c202141088215103620640e28685007202247c58fc70852088e33f86608113021410a821100c2001c342803d038a00e4277881b10321a2434380890cfe1984214849d1f261d2455c40899eee02247ec86bb12c645ec27881591f7603b476e40398d0a18dc01984bb086a45ec4b186bb1ee63e2c03b816502b23edc3bc8ed8800f01840428211041e085401e881b0b9220642db81c51c1e37ec6ff84290d5a01dc33086630cfe1a040ed81e103be384c70d86bb12c645ec92880390446385c9c58e03099a404c25d800708620c8c13e868906410c8e40a864106461e4c6d4885906fa3582191c78f0dd631ea13ec96f0f0a1bca111ce130b9216dc40a871f26ea380c3b484cd097634b46d4878f086100e66fd8e1b0d76258c8bd86ad1c163394297929d1c0610c40038039096a377c13e8e170d0e088a13ec81b102e09de3aa873a84471c7c36b92f30eda387c0f8820d02ba37aa0f8c3b9075e49841604061810a00f411180611c1609dc10a8e0f0d16083c35d8961242e00146f58073087616dc2e281c503e2231c24f8de7009609f433f86811c26386c2a0852f0646361213ec03d0446021410a8e0f0d16018470588c71bce012c0f88e030876127c3348277041e1aec4b09217000a37ac039896322f6206c40c8817038a09f470983231572364c55b92390cc2385c10186ab0dae34fc68f8e1e8647382c707868b1bee1aec4b09217000a37ac4638de701de380c21d849f0cd2205440b87551c2e3fcc4b98de31bbe022c0148abb157a216442b8a93156a0a662ea921484fb1d7c40d88151d761c4c14284b51bbe00e44a3406184ee021410a803d0446383c3458061123225a489e87f71c3501860e288191036018401e808504460854707827704fa37ac191832f0cc2009c011807325be05346f181fb1fe60a6470b432f83fe080c3538e171fe6244c6f143238d16206c40c854d088a01746f183230cc2080c45d432380464b7a076c56701d909f613b803d04460c8a030c085042a00f41118e0f0cd209dc345867f0d0207840ef8e131c364ac44b1917b019a379c03084450a9a09f46f5832389ce0c863f58e1e84fb45ec0668de724a203b40778e1f023e1db42938791086210dc374800725e501863458061235e158c6f541f1810a085401e82231c1e19a413b868b0e8e4e7c4b189611bbe45ec90b827d1c2e0c8493f81f10cfe384a190c6a71036205c26f87450572378a0f8c68b103620548dc927f0002384c0f8894684fb021410a803d0446383c334874712c2485c4b1917b0d164e7c6ef82771036205426e874d24fe0004709827d128d) (ReplayFast.packedGroup 6 0x65232cc3d30cb11c163d283db06691bce17a84051cc51a0621685ed0a8519ee40a81770bea451a331c2d30c71197646481828cb30bd41c083348c970f1467c463785ea0e04315c3f906d118a68bc86208c4f031c0828ae88c4b0fd47fa459f87d60d722c1c1250f6a15da2acc4051c01155e55085570b162ba22abc429085a1eac82484870a8e16c450d80fb2246227c2c2912715ea166c2b88b0b0f6a46920c0c1050301138e8f68618897b10ac382437f90ae0dfa23cc2d922e50dfe00e837f0da62ae21bfc42906fe18d424c437f803a1a0211acacd0de2292a114c3fb244100762cf8429046a10f425e8763085208d421e84e30aae1fd43f48229105a0dfc10a859b003a160a1bfc479046a10a42319109220e43643b692e9068e1a5c3e188c2803b141c2ab823513b6118c283830308f210a411a90db004e007400a9109220e42ac01986730eda474445b89870f2a149c08d83d9130605340ac8558845310a411a843d0fd21fd4271855708f208a4013801d002a00cc2319109220e19cc3b6862921b2085485591d10616189445b881d11d6261c42f934f0f2a103482d852706fe046c0ac833d0c4e1562314c429220e1db4974834702be22fc461905b24a223ac28383030f260dfc40e840d10bd141e0138015085a141c08f46278352051a312c03123a219d418588b7130e1e4a2c1c2350aae057c23c842908c6416a2acc479046a10a4231907c8aaf11e411a842908c643d223cc4790469138e2148235100610f623c9104846b12f421e876309c610a422f82348a531e8c29a45078a8217bc08c44bd897a1892271c42922dd10f6214843d09c645d43fa900689c710f4214845f08ee1fd47ff443d84521964329864b0cba138c21e858312fd10f62148ffd09c614a421e85070e9e2b4a283c45b0c4a08a42834535885a4152294d00b0a7210a48ba900709c63ff421e862509de08a43f4900d0ab2155c56b88731cae2532271caf10c52194c31384290c4a13bc8058ffd1c0a38241148659085a18ac2b885f90c221cec8048afd15ca14a429a8ad909c64134439462b8c4e10a48ba87e9200d18a6313842922ea401c21685410b6218a4578462795e210a422f84771ffe400421686270a8216c4314c7e90ae1189e29782290b1e2b8a2cdc6110de508a62cd845f045108d623b8ffe8453166c25e84290452189c6fe82348c4f166c25e84290452436c11a459b885208a42cd8625046b10ac21682348c4b10a43128ffd08ba400a312c4750852118c87e459b8852436c70343ef8c020fbc4544531885210b486940c78a62008c31984290b3618a431a80c68b3710a431a803c846b18ac31385cc804714c42cd80230c4a11c411a458785ea3f5a11ac4bd085211dc87f8235045a43cc09b842908ee43fc3fa87e92202440c185876d0b0d189622f8530897b11e4214862c804714c4214867b08ea117423980230b3e1892011c5310cf6008c27a89e4804714c433d842908ba12f42cd817f004e007400a8023158e198c31b811b020a416a33dc59b0cf627c235ec47b1c5519ee310894b114244bc3c282ab12b2025c3ac462d88e2117c7fd462590023ffa2cfc45b0b3d166e2cd89f08bcf4564261459b89de166c2f38625129622841558097225e25643738e3301f622f43c18ee313d1189629885e30c42187c2be85830bf217fc3bc8adf0de62bb22f3c53108b614222cfc01d002a020a0e1c58f0c4107060e081c310d1166e277853113e2162439286208a631af44f886330c5a00540bf802313b2179c05b859f0b3614c431289df098238544ac459b8b3627a2312c42b085a1144312901e8b3727643c8859b0cf51e4635e89f08ef70f4c17a838109511de6216918b0d3a1d3a379c429085a28da35ec59f13b2178c379877b0d7a27644a588a1225e479471982ab117a256407d80970f061b9c771877909a11dee3bd894b0f0b228489782ab098225623bdc59f13b2178c379c61f0bf21bca35ec59f0bc61af430f85f90ef51af64ec894b23ca1af4560477b885210b4310861f0afa17ec2ff8ac5146e2b423bcc50315c91d3e2f587388e4b47944a546f3885210b42fd85fd0bfe2b543798adc8d7b167435e46f38b3228da2f3c5010bcd167e4ec8725097a13bc2cf874f0cc6178c379894b09de22841558097225e25643acc6e709a2277a379c57d0c3a1bcc2fe859315a51d3e39284ef0b36179c560466395c62b242f586628b3f2764392857d0bc647944a5859f0b3227c4379c6f30c39167e2cf87248e8f0fac209472589de10a438bc6d30931179e2f386628c5318a431691468de717f42fd8ad48dbf162c57646c187a212fe450912f097e0aaa35ec8a1225e224c71946b789de10a424c86cd15c91aae2c58ab0897b12f425d8c368cf710b42f2867b0a861a763c180fb14b91a0642b8ab88cf710b491a4663885646fc26786e70c83025c61b45318a5e14c452e4637885610b42f585411cb6133c3c186e7012e2092318c585156518be849847322d1180e36d86df05811766322864f0e2d02ee0c493050176007c12d811b0a4e16ba2c3c675007e48fc945457980a2120403e456380ae22ca193c4bd064d10de01f84368a7f0014764451787a245344ac44d9870a476a236cf471ec6153c7a7446590ae06ea230c68d0d81110e672917b12c64a9a21dc7670421)) (q (ReplayFast.packedGroup 6 0x19a400385c90b7e16dc2e28033011617e43a48f1126ba22544b18969249a45ec1d486ad04464b9403e867d11d6014c22b8ebc8bf311cc5d9408b9006173c2398bb3002a4d8401981c708e619a43a485f926ba258c4b4917b237a0ea421b81d30af201f40838053253639c47668ea10116011c83645f9a5363e4a2e7c2c70b37001c11d4443900a02e2115c5b70b9213341638803000e166c33787f90d06173c1158443026e1ce401f8977127d110e115800708e607e47898443100a3c12115c015000e0ee416383a70512206c40c8f091f4e09ac25d8c9b1956290422e8769045619822e7c0150b6e1724266800707720b1c1d382891036206434286610b9e3c247d3826b097629022e7c1c70d121a342e78f2509762a9a2e7c47301721fcc7d9447188e2033a0fcc66f007e09ac0fc459b9f563f1c23987f9002a3f1c003881b10321a0c7ec859b0d0a1a3433081c71e61166e0038f0d007e10d44028fba8b0742cc9ad414b829633a22abc8050ae514d601f917b237a10dc3c781d28a6301ac994452986fa2322283c51d0b221502216c015051a0a24045918e88530054200824d05ea336c552817d074a32c40148e271ea10ffe1ff8ebe87470ec41d1833086ff133c38c427b802a19fc1af40ff802a03fc004423580663c9c03e4023859644a4484401d8fee152a00ac37f13b2008c2be801d0a6a09ec506858b142608d400a8a1f23f6286c21486cd142d09ee011857d085a173c28384ef04f6230a283c5350a62185c011857d085a173c35585070a52155c8b282350dbe0fac2ff861f1292254c89388792106104c3da837511861b344044557878a0efc53e452987c214a2298c0230afa10b42e785311096230a298c535004608d436f86ab0afa25cc2ab91650da610a6214849909de4852294c9730bea19ec425882b032a06e430984cb0b3510b621687830a6a008c2be8973046a1e943d585570d561b7c8b285ff19c6268c47b86b6885b008c2be85850b1610b433d85290a622b7a216c783085914c630b89730d0110b611a8535004615f4214842d0b0a14c453e8b0b15ea0efc1be85ff07d6104c47c91270b06420c51887b524b114c611a8535004615f42ea83c519c6268c4d288f710f2192c31885f90bfe25042988a8e8c6314d4011857d003a10a430f84ef0eb21c5c318475989de08d400e8759157a24a44fb475987d6104c1be89cc8d03184c0dc402392e6008c4e9453592e6274a011c023046a27fa011c9d90c2e008c1f589b5137214d44fd85d5078a009c2458ff506ba0b1c4a589530f6a1a3c897887919c6208c32584130f061db437386d70cda0dd41be89f725e627344c5875910c21b3c3e289370ed220242a685030b4114d642589f6804f0fac2ff85d511b9005601380150d0214d43d7811893b3185c4b991908d6f162c2be86b70c3d136e26d894a8f0b0efc3c24583a256449c3118583210527063958ff4937b1f5c462498da11e49c414d8ff492ff0f0c3a3497390b227da4b3c3f912cd0e061c091d692df0fec16c915e8d5715f400e86aa92cf0e04865442187ee10824afc5d523f925162138425048125062ff85fb15f124de4ef89fb0de22702475c0071e0a14bc78947c7800e09023c9c87110451ce6003813704d63d2a25ec3b911d5008e011837f93e218cc1bf402380461ce438f87c70f26277c25e89d28e73216439c427b8afa007413d86aa8f27008c3c989de9253166413d490d823e06523e3c739108227fa313c5ff105d12f62e9918488570fc43b941818b160602011c7390856008c48687492185008e39c80230eaa12f2011c0230e72210438f842b0f8e17fc48689290bae1dcc30f8395129622840c28183012e133c2f5862692531ce442087c700461c7c50d85d50ee60fac42c8a0a921b1d5439c40c78cd200fc8b540238e7210ac27784bd0046430c4fd80c71371008e01187390e121b9c27784bd108227fc4fd890d135644bc2ea8823079e2702486c71f219226f2011c4ef0e7212f43738709004626e40d4892913f61754486882292531ce401189b9035221044cc912713fe1c7c2ff883307d6274a486c3c5079e28f2011c73909de12f430b802313f523be1ba90ca8e7338fc39c82350c6627c2475c00705110226044929690ff4684261426d879a09b40c247c79616031c50f4791800e0ee41d382d905111ce61bf89f1046a38fa329c2d90451173e2f78738846b211411a459b8ca61b4c4794235916618544208817085210b454e82350b361f3c2cc857b0afa20ec55c8143160a2a24325887f12021f1c47b920f159908d64208a9d11661e442e78615102e2bc42fd858511d620ec582861d078a21fc4a587c70bde44bc5728821104613f43c1823514f20e143fd48eb90822bc454e8a89108216142fd88b30f22173c30e895310f2192c41d8b0491bb0f148fb48d7877e0df478c461b8bae186a464d1cf225a4e42462c38b2235230e2c58ae49167185c74748a98c2e411a44cc5d7078649a2449c5d5078a49a243fc0c7142d21f63f588e8836b10340da48758b0a04ac85e486da3ea104a414c4f30c3d1e460bc87908eb304543ac461b8c361ffe8bc83b68f8f05dc2f991468f8717ac2a4479389e627923c8c8171ca112f62f884bc8f0b0df4209455f8abe26941cc889a8ef31c1c3e34759885a17bc8c4474f87c2) (q (ReplayFast.packedGroup 6 0x3cd478d81bd0cd600c43438423206e258c4b291bd12561fb449f8f3d04b6058497986d71e621d8438c8d9310be12d4390861709f105863b687f91e71030e000806d0076200c0198051005e001c0618f111e6a19ac02a81f681870004036803b000e058402a81ed01861fb478b416180da1a1c000803b00a200cc00385c90b6e20547768f1b0cd600c481b8963237a074c49f830304b607c471881d102c23cc20f8c051000220144c9890283db1a1c003805526ca1d044b0866701861fe478940c38cd607da000c08b00da00ec401803300a200bc003880b1bee380c6f98e171bde3714211868d0cd640dc061896312c237fc8bd91bd0e8225d40638de3006e025c0f8800100be074c49f8deb04b61dac70f81ed03e60a4c17587611cba384a0f6c3c7037e07b41a982ef042e09dc39642178db21b5c13a41f1800e37bc346903712c646f401b807112c21d04335927905261fb49318e1f252a067c6f54037800e37bc2e485b7102a377c01b81d1127e384c12d81618ec20dfa045c06d0076200c0198051005e022c11780071e363bc47ad8e690cd6031e152805b24f1022e1178065000e3c6c7a58ef10d1a40dc0418963008245ec8498e3480db00cc4018f5303e2200c01d803300a23cb40178fcb100a3edc0038f090062430473d80c700da022a063c803006601440178fcb000e3c24796803b0062430473d88051f6e205c06387ed1fa60e2c10b8d4306aa058476c93211d59085e401803b006601440178fcb000e3c247968f530062430473d84230fda3f4c1ba838b1a7e355c1aa8f4d1db2067c62940c7900600cc028802f1f963d4c0038f091e5a00ec01890c11cf620147db838b05be25ec045c15b1db100ee401803300763d4c4028216807700cc01d8805011500ee0638f4a805f00bc7a98f4b0076031e23e80c6807700bc7a980071de219ac78d868d0ff21fb435c8f5f1ec6258c4b091bd0e8200ec94a8e991d8a4c342cd402f902e1d5c40287f90fda08bc1578817005e033406f8293044608ac6ff8e031bc637cc26f8670805f001c40d88170d4a1cf41498217044608ac70f8def1bc637cc344866b00b600ba115c22b0cd600c412e8961046a1d040ea8f2484bb04c435c86891e7908d64b089690e820ea40ea85791cc908ae0038eed1e263c5c0ea922b0ccd088e0038f091e5a3f4c73d869700b6160c707421781163e9c7db847f03e308bc707408b845e0dc424084831f4501460198803011601443ab81f080a33d4c40280511e963d3c734847d000e3bc410e8df700624da42bc408b900600cc10b808a82df001c0b784dd1e224d8470b416f800e0ee42e483a70b6e205440b8d831b0235fc6a9876114b232841f584d3193a10446ba8151a12e23ea045cf531e963d6c0458f47000e3bc4335821d0e9a015c6fb408b9eb63d4c3438f4b0116071c111821d1bee001c778866b007e45ac25d8f570cfa3d7c0b780c7900a3d3a03bc49300ed022e045929b045e02147d38e0f08d23e2a045d29b1ea63d2c2338f4680a3206c40b86a705721d12019c803000e00cc7848fa70cee014412d808b1c1e11d4468856300aa3e2c94d8f2c81170ee416383a7000e0a1c12d8f090cee00fc10e8f2d242622c404585311f15022e90b845d209e428c73d4051900600cc7d3847100a1014e1dc83af056e0af4356899680a3200c01980071e1219dc01f8fa70456206c2db88150b8a20147db80511f96014c045871b096a1554483890b122224ac43781d30ff23f3c2a0852f002a0c0c0038f09037a206c40c8815102e2abc3d98d871b1219847e787870d0a255439084fa8117200c7db80071e1219dc01f8dcf101616dc40a88170b8a19f438093471f9e4a7429789110b5e35dc6c38d8910de097413390c503a6266418388ed07e20e2c69d40539f6e206c2db88150b8a1c5476793471f9e14bc6c240519f4e20147db80071e120c9c72282c71036205440b87491ef21c6476784b51f9e022c2978e0f047608d415c80511cf500ce11582c7000e206c40a8033026e00fc0298faf0d0e054422180c7096a1c6c33e8fb1086a11420a8c007026e00fc16383b9074e096c143893f237a258c9ae849308f614c47014053800e04dc40d88150e92014c701847b02a2096c38c8ecf096a3ec42aa917b12c6199c218415188f61d240038137007e206c40a8151127e12d445c8713238619f47d884f108a320147d140538116001c1dc85c9074e16dc40a8450806708ac1638007077217241d385b7102a00cc0298749011611462678dc681174ca4032832e80a711cc0298457008208740418f3500ca1d0c740405380a61a1c2398669000e1fe440288eb235e08744c78eec80a71a1c2398669058e206c1dc83af102a0c9c0639037096a258c4b091bd05aa096c38d867d00a641a4160808b1d0a0a6c5af408b807e46f40e9917b086e06f440a88170a6a1e246ca8d810e422552029c03f0b9216fc2db85c51c9e10d44028450806708ac2398669058e001c1dc85c9074e16dc40a8053099e0a1c38c8749011600cc23084570d0e22549cf8e3b253638c222bc0071e220c9c725408b8116385a029c803045611cc40d88170b9e014c0458e170e923bfa045c0071bde00fc40d88150d0e4d740638963096a46f416a825b0e3619f470d843500fb20147054053900608ac2e781c708e6) (ReplayFast.packedGroup 6 0x3c7402a843322f64a7203ec7f50065017601c8815102e01f4019803900021a7c3fa821b103620643f486cb0d2226742a6805d01123dba02ec815102e11fc0b2805c81133f047e1894f1e51015e02b8ef480fb00bc066406d83c23f0a02ec02f1ed500e601980391032000440d801510f6014a02bc1651e0900f61bd8d4c8077001c01d8ef51e260c34748403ba43e0c2c1878e9c807300cc1108001007220041d783b500761fa41b5403b80ce16fc2e287e924be15c40a68011010500e640087e9044217142df857501e60ee41d38007000200e4143881b0b9216dc40a803b00ca020c021803d0ec64e0c26a86cb0e2900f62e285b70a8616fc2e491ab000e0ed41d38331075e0db440a84cf007a01742a8805724863bb202bc057068a0d2479e405d9a1a303c6458d391a76061c6a040579daa2e1c746403b8b7e17142ba80010076010c041801b1036206400a80538d8a4d1201cc5bf075e171402082210106006c035806700ca069c01c85730fd200ec0c481b100a3216c0d9403b875e0ed41b48007007601447648ebd06123a32028c00700a2057475483091e0901461dc83af05763dfc7368f6f1e863c742a98297111100ee00383b5074e0cc41d7836900763dfc7b78f1d1d92154c1aa8d10807700ec0aa815d1d5100ee74681631da900e600a881b076a171485d40338002001c1d383b51ee600cc3e3823900d200e401d833126523ab40038f091ea60ee42e483a70b7e16dc40a88170b8a391414391ab04d2073c6428c8717f622dc0b18155020a178c4c38fb71db218cc0768c811fa617fc30e894b225e22f433a845280771f1c0039099047100e63e38007047201a47848f7306124cdc7564033800e0004019823d1c1e0c8c707803909ca159419f8f7280733dcc7078f8b00ae001c78480890cee057c75680391bca391201cc0071e12205440b8039005e3e9a01cc5b924664d0a019c001006608640038f091ee63cb4908801100863ab43f388b10e82485c01c8df900763f4c924806302c63e2c8158fb6807715343b585671f163edc22f924080733cb41d783b5067a0dac780876b1f1500ce0038f0900023dcc1d383b51db200cc1818333043219dc01f8f2d00be074c458874124920d9a019ced9000e3c240008f7300660c2c1848fcf1d5a010c10c8f2d0106010c00c806b023e3e2c29e8fb708be25f2019c00104323b641638f73075e205440b83b506d23cb41a28d191a2e05747db84270c66342c0138d12805f1d9c31a81e88003200c000802f0066383c01c822f1f1600cc7078f53007601940038f092652020c10e8e45001e3cb4134869900c6409416a403b9ea639ec0198e0f000e3c241dc83a7075e087479682bb052e00ec03393291c8a0a1c070403b8b7e0ebc2e28ed9034e2c9c095855716cd00e6000802f100600cc707822f005e200c00080331c1e00ec73d80391f964a6c79685311ea61a4c0ba88bf237a001c78481271c8900ee117805300a100ce019843b1ea500ce01987ed1fa64a6c7c580cf000e3c24018875a8067001c03d82c7047500be019802f0002200c1d385b70076173c0358531084a18d40dd808300860652028c06b215100ee01d8805088d00ee017803310064abc2df85c50fda2014334857104ba25843a0921700763cf47e18f9b2366142c78080051d120a4c19e89131dd100ee2e785c50b7e15c4003825d12c625848de874100763be47909379236638ec8298e708077485c3a082c709ce00ec79492a920623b5201dc0070a9e4aec920804f1dda4ca49bc8e308067000427780070fda087494d80331bde387c6ff81bd0cd61a2401d87f9100a49bc70d8e0b12c625843b6854f242e4bc497987c50f82111422083f100ba1c84253852a807737fc235807c80674a6c019802f03d60b1c01d800109de0dd400383b9074e205440b8425042218d43af838b07220a240288d951a86356469383c5025a239a028c05107d6053c20988f91202449c47b8495075a34f2028cd1b243634d201dc80300021fb427785bf102a205c2e288050ae2363c6c684250c6a355414c8d8a8067120c23788051f0d00be0008803006600bc78d803b043a37da01dc7ed0cd220147b18f4f09064eec4b092171dfa4a6c7a3402f800e07ac11d868d0cd2201401d86b912c200bc90b881b00721d547a3843924821a8c236402f8cd200bc346880500761ae44b191bd1eb601447ab875f042101460e880c71c6a414c734403b88ee3d3a019c43b000100be003843b1de100060368669000200cc0288803005e00ec03680c302c20dd4003880b011604c44b18961237a1d040ea83ed0fda3c5c6ec803103a624fc177901111ca0d640ad88051f85022e036803300a2200c017803b0002058404589630261022e0f6806d00660144401802f007600040b0868d037e46f404592f283db00cc0288803005e00ec0368001018605841a683530d1a0dd44058815102e1db43dc86b91b2a25843fc83930e82375c7f28d5903aa0a7c1e2921d0821022e0198051100600bc01d806d0002030c0b0834d06a6022c1ba80071016205440b81ed1b2a08ec2118d59078a104447c88fb225e07c465182e51b2507c612386eb0b5223b20f6c68d000e202c35c896112d21d041d481d50e4609247d78f111ba600c40e9893f0af20f1c31e4161800e205440b8eed1e4a)))) (q (q (ReplayFast.packedGroup 6 0x44bc7ae41cf81f648da0dfd12b0c4506f61f583bf0bc63e220c3c8ad033505d6450912f1c664504410416f8c0e391a0b2c27905060ef2050c08701424c2a031c64f070a0bd4328864500c5058636d86a5001d056e2e8861c827314542fd855a8263183c22a4015802a44ca093c015124d048600a8c6e81e700544b540ed802a429a070c01514a9035e00a8f0281a3005409c40cf802a406a066c0151d5d031e00a87368187005479b40bb802a204205cc01513a9029600a89508147005449c408b802a280a044c0151981021600a82d080fb005414a4077802a0d7a036c0150df1018e00a881280bf00543ba405d802a1f5202dc01525cd00fe00a86f6807700548c64037802a42ea019c015249500c600a9238805300543cf400f802a1982002c01500510006007800500661ac40008007074e16fc1d785b7006e08f411c8633084e06e40d38067261a00c201bc0010066003c3588007006e08f201cc5d50bfe1e4a01bc0010066003c35880070472019400283a70b6e4cdc018c05d26520652007c03100661ac40008007048201a4018805f007e00cc00285c90b7e0ebc2db85c5006e4ca431993372356020c0d9800f1f0100de03e8069253600dc0cf80d6806f001c01b80391f263c44335932924de392c4b191bd26f100e600386bb12c600e48de8ef926f24ca471d4039800e258c4b091bd242e3fcc73093792652388a01bc0071de23d6c7a38e690cd624549374031800e0ed400083a700620cc4163805f000a15f440a88170fee00ec6928d270c66109c69080271a3500c610c80010066001402f88150fee19a4163929b102e18cc017842700b626443b087570fd600e43598963237a018c0188f6702de3daa018c669006e00c48e892131c9e09c47ec4063800e018c09b405f80664a6c40a881700be0864017808480bf0014319803325361ac402f88590a1e01da02fc06d00bd01f640d8817064101b603485c90b7e16dc2e29329266e46ac0dd405f800200cc35887c680bb18cc487403f807e001440a881705be016e31981e880a7176c858403f800a1fdc3f5800100664a6c3588007077217242df83af0b6e17140fe8241007e0b043199337265246ac0d98549033e3f8a01fc0151032206c0e381ff0cc207ec80c803f0e920cba01fc0330d62001c00287f70d0500e634486871fd1001602980050066000402d929b000e3c1401f866b103220547c3874b24de0c0c01c896322f646f421b855505aa149c3d9867d1f7609ac80986f11e9e022c7d1405b80a60014019800100ba017c02d8f670d1619ac10f926f118e37ec4b189611d3a01b490b853e80b719ac052805b00fa087c7cb8089007e19ac40c881522f646f421b855505aa074c29383030f6619f47c7826b20261bc47a38f8301171d9c6c8407d8cd620642df88150b8a37fc70d874b24de0c0c4b1917b237a10dc2aa82d50a4e1ecc33e87e11c2615c470f86f10a9e363202dc0a50cd6016c7cb807d0113258c9dd87e11f3501f65c38ea100da0574766405b80d22e1c052866b103220543a5926f0606258c8bd84370a4e4cdc75a87e10f66086433e805a80db03bc021812080bf001c2e485bf0b6e171402f924c80c718bc716405f8d16001c10f88c71bde4264748405da536001202dceb11d323ae434481f880a70014029803280af1a1c8e287ee80a74a6c223400580661ac40008007047a0014029805700ca4cdc82985b70b9217142df91ab05d2119202bc0010066001402980570eae1d9c3b0805b1cca3cd479284e11759016e003805b1e223c347308665018d016e346903712c625848de874100b639b490280d11caa4c3472c405b8d1a40dc4b092170e8219ac02d80c726ca3dec7d78347068a0b0c7f48ee10ed63e4a02bc7670171014e000800700661ac411c400580661ac40008007047200cc000800500a6015c986805d00be3c740b18e9480bf015c986805300ba1a3402f83b5075e015c98687e106d6014c02e816300c611dc69f4063868e1f8475c405da61a3dbc7948ea9240a22c43a0805d068e1f847e1405d9e521a341d783b51e024d940f98f8700b60a4c3b58ccf1ced015e029881b102a205c02b8f6f1e523b5406888bf22f646f401f82d504b63b3c7dd9013005e3e8a02bc0571e3a0574760405780a6015c764805d02ae3a7202fc8c71d390176021847701061f84035855080af205440b815d02c63a34021883708ee00fc4b1917b128e00bc25a80bb1da2424c7144053800e3bb43468ef51e0a014c75e930d118e3a42029c34500be1b52002c00100661ac4002930d007620243b580330002001c1da83a70666111c6914005800200cc00286b100d6225c404400580020ebc1da8369006619a435888190b7e205440b85c50ae6109c017885f10121f7c3518447255e1ae44b08741242e014c02b800500c608c43a68fbe80af3d9c0688ecc80a73ca47908005800a3b0476880a31dc100e67b7830b1f8100ce01980390466014a02acd3319061bc46964053806600e400080550436014c3fa8e1a80a737cc0038def1bf6206c40c83a7075e0ed43c1830b06660a0400a87b5068e0dac534805280ab00cc4008001000e015c01980390002086c02e807d0fd201b43f48089076a0ebc1b58007074e0ccc02a8f6f1e520c2c1a38d0c80ab059402a4089920a3df202ac0311efa) (q (ReplayFast.packedGroup 6 0xd1a13bc2d104ed0dc60e381cb0fae0daa168c35902120e9413a83d7073e1034084885710860b441b843218f060c821d2c3910211073e2f183c3082a073c72f4371838a0dc4583437f839607149a04373870620d2168c1c703920b1c1688f9f05790dc62f190d51cde073e3c188fb039e0cda1b4c1cb038a0ccc34e833086cf0b1c0044149838e0e140a4836e86bf23e48959127065d0d6650a840d08c90d4e1e288b5104109ee13d83991f290d1e0e381cb080a3f5a19fc60123fd0cf62ea8ce285ab05e416a416f878605ba197cc331db64322004c009064f1fe40d8432587d20f9451243238e6a0af2190c0fb22610c2e2ff8832801306c41c8810907160dd400489d1137e272c4e781bb13de0f94177828313f21d747ca86e70de2279c4fa89dd0bde08ea141c84b13e9062e1c88a6b07162a04177837503163e5454a418b872229ac1c58a8102122a640dc81bb06ea17bc141830b03160b54551921b152e0c4e28e854086172a0400d8025038a39ac54b814d025a16141854283838e004c00d81c5100e1674141430ba0864204187906e861329d45438aff1602353c17789ad04f62bbc7358ae08477071c009801b038a1b3c11d8083052e0c1e2ce923085d3162c0ad42e78baa397a16ac8170816454a169c5f50e9d0b465308a4905922a6a15cc3930361002620e8008852f140c2664009884a002496286d30001002620f81c903960ef4009801b004205dc05a8008852b07240e583d522fa450c1de42678712099a05ec3d5002607240e2802105ce02f48be4149838e006c01281cb029239fc0a642858e2645f2133c1c7003600940e583f904ce04c212ec37711aa3c7a0f0c3e507ce293a0d8c1c70026006c0e28fa52589042642d810882cf178c9124131838e072c31541098212215c53b410983c204244268013004a09741df837d026206ac14f81191086059c2f28e6b0f0606c450e8b091e162a320d8c5e51cd61e0c1be83bf0b2e06c450c8a8b02060bbc18988df11f625fa0d8c3eb0a3a0df41df81bd082623ec8978ce30bbe462c507416795ce28440de8aea826304244f381e10bd2165c28e854303c2183c2f48597109a09740d88131052a210c32a801b234e0df41df8285082623f48f5851d01f6141c3f087f50aea1284092807b02cd0a5628e81770c1e196c32a864d038e072400d81c500420a542a18189031603648d3845b0a02122438984b3051e173440b83af1f3e0b1488f82eb1bee38d47348f1b0dc63d6a14ac655003614148d341318b2e183c00d80251fbe491409841e183c206ac42b89cb153627b41df852914590a161f483eb1465078642681e104ed0a0e041823a84ef215c58141e183c2215c50a41e19396078412ec857153507864218857037a2c1a084c84d0c9a071c00980250cbe072c29387b3023e0a5414b81b1050604242018843053e09742ed8277140a29cc53f8e490c0a227c0f0912706ea4464841427786fa1e3c142425d838e072c53d825d14322bcc1e485811d2604941c583688213213414a829703620a0c08482b9078a1e3c5028a691c9209dc79142b9909a0a5414b81b1050629ec50c8a8b0bba0f941404109857229ec50c810915150ae615c8a5d14090ae615c8a5d140d0ae61be82ef1f290a0e2938a6b14122a7c14185dd0f1e228c499853b152e0a7c540827705de3caa14fc1c70396100c0a187d706e50a5e14a8013004a149c08f864d0cbe21343d9801b0356272c14f8a9f144e1e3c14b82b9208a05242cb87d720c2163454882c38716269a15cc1c7024a04ac54b838b250d0a5e513801b004a051c14b8a80853f27e414f884314660abe1f5827a853f0fa413dc27b09f90a5e0949044852b041c4e5428587164162141ca091e5e2a52140c3c91f1109ee4d288790f0909e63088f7484ef0de41bd8a6a84eb004c01281cb038a0ccc19887ab023509c616d877884d705dc40a83e122a509a68d38576833b067420b4267a0960daa12eca7b06fa2a7a084c3770211091e39a8838846b2ecc27a8bcc810b4a345a94047810a0f4c1d9804720c508ae2e085c70ae218cc026408584560fec89d808505a505662ea8c2e82a7054c7f8907902be41020a9c1531fd6056482b415382aa054c7fc4085848e185c11a83fb045609341e98931008e2a9414283370cfa01dc12e80851c7a1fd43f1425d850a0cdc33e882722a62a9436d8749064a1c4c05c80b3036501de16080770575091e123885b17c9091e11a809707f609341e989310456454c552885310ba1f3402f91f3010a02b40588ea314b62f9c58e87830dce209211ac24d229501468b68808808f093411583d307f6011c51a83a50779011e11583fb049a0f4c0c48047114a0c6c1de817900a108c621e862d2141011e11883fb049a011c1158aa5010a1d24422915a84672f942798bcc84630fec11586e7000644ec18f824d07a624c48a98047154a021436d8189014a00c4351869b045202e44048633036508ae1da83d3000e0ccc3fa87a9000e206c40c8239258a07fc007422385823b0c05c421f800e0ee425e82870e92021210ec2f52159086e164899a8433161430e42178f6a048a108c523027615d20fcc01f003200520fbc58508b107ce1e2900f082907c62ff85d110e213f20f6c3eb0f0907a612682bb22a209ec14341e1878619744bf41d59142) (ReplayFast.packedGroup 6 0xe00184308213000c20840e180060582031c00300c5035e001842881a3000c21640cf80060382066c00301ad031e00180d08187000c06740bd8006033205dc003018d02e600180c28113000c05d407d800602e2036c0030111017e001807c80bb000c036405b8006017a01fc00300b900ee001805a806f000c01f4029800600ea012c003006d006e0018028801f000c007400580060012009c6e7168d002614b85c32315000e001810900360ae40dd40038036002400180bd13e9000e00d8009038a07241ee8287033a0ae40d8838b22fa1b9c0bb8013004a0c9c0c5800307c604c410f84348317006c00483dd021207240e282b903720b540d8838b07220dd4143818903220c2454c400393f2000c00d8323031504264268109031e006c00481c71559067600d865b0c9a0f740598284831f006c004865b0c9a072401281cb038a04241d28639114a0a7c8a587ab144105263e788e8826307841d440e5a3fe44b489040218ba60fba005c0e5006a002a00dc369084e0a0c1d6813110be0a0c1d6801b00420b1c0a48a9a82630b1c1418021075a006c0988149084e2a6a0a4c9f904ee063c19281490bbe176c0848acb1102279a0a4c27703e60dfc72f41318042109c97582d507ba06ea00dc4270262006c0dd4131884e00841d6817707ba04c400d828310bd04c640b840522a5006e1d6802102120e1414f801b07ae072c0e2833305060b1c13a81ab03122a6c21d813106e2073c5328a2f033a2b6a098c7e10291006e08483850036106c09881ad06e249aa21ac17707ba454a1d6c2e500410dfe3c186e7087606241bf81088043109c0108283058e27e44e889bb138a475447c912b08710086010842713a10086010828313de063e0d5827680430a0c4fc82c705060084526842705d61d842ea8617137e27144f183e70bfa07cc8fc86f1250210d44ee4021949a004c01080b5031e0b541d6841511f2449c4e289e3059627f21b4c2df13e9073e0e581c506620ccc1b48783136e05dc08a89e70bb6073c86a83e324ae27f20e7c3c5082a23ec89781cb038a176c27e8e5f13961e0c1c881cf066510ee0e481c507ba0a3a21cc90913c510de28e85910ae910d67a089d688670f1401e44318bde00ec73544238be220aa208c0d501a600140688fe086cb1b3c16f8361847e011411c405986ca0d841de400b80b2021c005440985f643ea1efc7cb05fa0db21dac2db22a10d1e1a383b682af0f0c47c88fb225622843118157030503361c280cc852f17ac14b41398afe04e20b2c00702c90ece1df8528874f11cc35e437986f2486a1c0c6870fdd08463098210848f102412341f9802207e21b3c3f907010d661c286f285a317c43d6408b8756022a14ac3a7097909ae37f88cc84cf0f447ae408f82ee023a066c401019909761d98524847719e47f34089870a0222045c3b9011508a60cb902e836b213c0dc4129849a3fb206cc86d0c3902f61ef83b480070d9c0e481cb058e03640da83d522fa1b9c00180bd083a09c205ec3d5058e45f405e8229025206a41334129835e06a44e289cf13f226ec373812907da27bc2ea8601033622ac4e5912f0796208a114c0bd058e07240e283d5050e02cc0109305084a0a7a05ec229017a2c0a114c2c7039207141ea8287012e45f43738c37017a28520dac367002607240e28021058e08a48be828b114a0f7c1ee8097139606d454f8a0905563e444538a95134a22f43c180b70bd608ec54d41b593960b1c13b8359038a27e44f7825d036a273a114c0d906ce274413583e313ea1b9c3838709038e004c00d81c5058e27e44ee83c50bbe208c11489a510f2104c1ba8083046d09ae13589f484e320547ed426b8dce1c1c38489dd058e000c0e481cb04d60ef41ee841084d7205c00083ad04530b1c4fc83c50bbe1b4441192c5134a0dd444d40d985a20d9c00981c9004a071401082c701b205fc1388229153e23544a5826b114e26944ac88bd0dce1e0c14588a5016e29ac08c8f91152a17ac0848e6b153207dc54b426b8bc607240e282ab0ac2025c8a48a6a8453071c4b78295017a205c7cf40d986ce036440a829504d503661b3865b0caa071c0e4801b038a0b1c06c896f052a0f541148817050e1cec92781a90179036616883670cb619340e381c90036071401082c714120f748be828701661c4c3a482bf057a101c06c42d186ce0b1c1688375036109c60e2827085a30714168827187be09c44fa42d185a205fc206841184ee06ea168c40d0cb619340e381c9038a0b1c135835907ba45f414380b30e260b443a482bc85a30b1c32d864d081a09ac1ac83dd22fa07240e2828701661c4c16886e7038e1004203842308220f141df8aad14f5108e5178a29144a192c2ef8aab11f509ae13589b6883f10241de425d87860972208c1c727220d7c47d8acf161244bc2ef902286bf0d7c9c8429b98660a6c86441cf838a0f640e78358878f17848f343b58e0e45f2168c1c703920b4214ac3fb05b20a521d7c3c3247509ae426936d04d50eb61f583e714cd0ea654083ed14a10c8e2ea81f2833b182c1f1839f0396071448480c92256067447c8375082a47541df8a771606209c19942d188120c8a14fc1cb038a0f5c198427587ae0e1413a41b5853e09dc0da429f93960d6414f82d1037a0edc57b83479142252c0fb42d18fa2))) (q (ReplayFast.packedGroup 6 0xbd4254414d816611e208ec6cd1af103d63da80eb92ce472c1b340e580ba074a052c72b09e61d4a004c0eb0011017e02f88e880132f8c004860917910026004843680e703d4039400997be212c004400b87d60f0416582c910ed00265ef800910822f8a004cbe10baa00244f58bc9014a2d3c0058ba1078a2f7c0728b6705b604a45de882909e625244a59185233a449c89787210e4e420c19e90230eda19b432188db059d03965ef83eb0e5605cc3b98bbd09ea02cc3848f41176102962ea83cf00162e841f580e5177a047486a919d0646009c3c184ef0dce15f405240e58baa039208ec11d16ce0f3c5ef800b17420b1c0a686e707d61b3c0e784ef09ea2ec4009857d0ed21ccc479414d87d61754811875d133226941ba912710f2420c41987b50e3e0532009c5d50072004c7fa41cf87d6175430f91850532254c38f857d10f2167c06c87b506ea05360e2864b171d04761e785d507ea0b2c39589ab0ee63fd489784ef09e615f44af8823177a1e0c37380a5911613fa005c009001606a459a400980122f7a039c073029900264258bdf10822f7c5e48be300122d3c5f09183163602945de88291292252c89388a1225e0b2c155895916ce025c37382db08f2073c5d040a597c600245a78b1b17c20f448c1800b166a05e4384811d10b22d9c5d0840705b60a540e7861f0c3a13bc27a857d176206b43668bd3203a3e44399873116f61f3405241cf9296073c4a94009801203ae4208bde80132f7c5e48be317c22c6c2f38bbd07a220340b8800b166a04745b3840701d613bc27a8bb110b22e841f580090d9a0b1c1709127210620cc3da871f0ed21b9c61b851704be0dd4476911706822e3a075d183163603ac42c8ba0839f228489788791e2a38cc45e897f07ae0c345bd417389e61cac8c2400987d6460c58d90d5075e0c8c013853301f61b9c2be800917a503ae1e6919d0c3e252c450912f01d504768c18b1b07ea0b2c39589ab13621dcc7fa88a1225e23dc277857d117a047414f400b84522f74421800a81cb43148bb882880172f8c0058b6700462f2201ec3f7101e05cc8959127069e23b2005c00b10962f7a005cbe300162f840728bdf169e21645d083cf058e00f430683f70716073c63f871f076220cc13189b1018222bc61941b785ea0e0c63f40e597be2f845f1800b04862dec1e581b701ca2e847dc803c81cb0394214424388622e841e281b702ee01b401ec03d171d06de1978be10486065c42681b6865f2c6c1218ba107860b1c30683f7065e2d3c12683c716f63c1c419871f06ee3c54787839f12fe30fc47c437787ee22ac47d8c33082603041bb82c108022e3a197cb1b0bc6090c5d083c3058e0fdc407817305c244ac893832f03f62e3c596834f12b2061447642439636090c5f08855086a2f72121c3fb058e0f447a28b4f05c2090c5c783891e910b862f1889f133203ae136895880172f8c00582e101d62f84114884d17b908a6170822881d727ac1498b7b174203ac21bcbdd10ae2f7a075c60d07ee0efc20a88f9224e20cc418868f225630cc173832311261e1c3c680ea85c321645ef41b5821a462a072c2e10baa0fec306824d025230fc5de894910522f22005cbe3001606d45ee80e5109a2f82072c60d035e2e8473783c5007a23e45c7840105ea039413741b597c6065c30b8437036a2f8221bcbdf0baa0a4c30683f713d621645d0889303e6397c737866d11f244ac8938c33106220cc3b6868f01d713844ab400b97c62c6c21a8bdd17be002c4288be08017002c5a7830313d603ac5d0885d17bd03ae2f183cd0c1a0fdc40781731d2e07cc72f88f90dde1bac0c2912b224e23b47758831106603ac1a7876f0d1e0bca072c385071e2e3c0728ba0886b065c31f429f835a2f4a005c2930c1a0fdc4f583d708622e841e1841511f223ec895912711423bac6198833053e002c5ee8bdf10a20b6c78a8be08017226489184e100150a7e155917f17c217842ee8bbd053e2f4a218c2d9008d0f1e1eb824d1f720b5c0eb914b171e393404b86e7186e2f843888bbd078e011c5d043c78bc20fdc1e3849122fd10b61cf826e885306bc5ee441b915626ac25b8eeb0f6a04944b343e38d520f8a208c7ab1d4d0fbe3d5865887c7461c8f4807104fd0eb63e987c9001d0ea612980c6864f23a428e861504fe0c9c2ba42478fb6091a13dc37d04f50e96309803b034d02a605480af00090e6e2f7814100524a421bfc3c50baa157c19e4371a3ea192a1b4c6e706450d7e28e85ef0f5e04542a443278af6164c15b43258a4604ec08592d6864314743d1830f8b2a1502184d0c909c230ca16ad12f114238cc19088bc8573183c21b429f8f5e152a14bc2f51af906b60d68783111648c4373864124010a163c188230dce222a141c3c5272109de3098fde84eb0f4c91e4261831240e408f421f80fa069a0f0cbc309e62f3a0e9c24d07420bec14483b5009200120e7c40103f60af41af83b106ea31fa0e5c8230bbe176c6d141c9a256449c14d41c78f46151a0e2c401222d06c61e887fc835b17ac52e88bd01f6268c70892c0833b1b3428184a080a7162c27e8053134616ac47b82e883230b5c131418f87f20b7424b911b03f60ec43da8eb3057906161cd826504c2291c0c2418b8e561dca0b0c49b0b1618a2023c425008d04c61878cf703a5) (q (ReplayFast.packedGroup 6 0x6c86f8617092611fe1f585ff0f6a11fc41844818b162f6223fc9b310f226ac897847d9cde408c19e846b858e1b9c3c182cc84bf185c0dc801b21be11f4729850708fa394c2cc801b21be185c2ff825f0c3a1ed44a58953225e21e4061847f0902126c1f584bb1cde408c16386e708d512ee3c28b8089372e7c5d384fd16e511fe108861307ba185c0d38577021615d41d5844b08a213c40ca804b0935030e2cc847f0342166423f849104220f74061447f8422184c1ee81a70aee458408583ab089611440ca8095019d11f630985990036437c1ee84bb00a617fc30e895310f214c43eb840325f6050c10885b310ca01c422881950546098423e82c708fe2e92298c4bb00a6166400d90df04be1ed4294c2110c260f740bb81a5033e15dc085857500e217142908451060206541de824d054512ee00d90df09761ed43eb825f0a0f2ea45f78b97078a0f941bd80d909ff17f45e844bb8c2e124e192859907ba06940cf8577021601c422881950a0e217a12fc35d0b3e0fc45c2410b8b6640ca083c4910371014e5ed8b83020e2fbc5ed8053170500be1d887f08037185c017852f003500be30b802f037103be38786ff001d007600e8004805f02cc08589430c2e097c077802e84ef3074272425f8c26097a094c5d50ba22f62085c6170216006c30b81b904ee01c430b894308e2042c249885f0252469c15187d31f19124e059885f0e123d0213bc6170372185c4a18471021602cc1ee86130976012c13b849309e21fac2bd42778c2609dc2788572897713fc30b894308e2042c05985f307ba124c1518613049a0a3c25d870f0dfe0eb42bd4525895e00a227fc6170372185c238810b034a184c4a180b307ba05dc2cc82770aee21942b9902121c213c460e84e509cd11c60cf81b883cb09344ad410b8c2e06e40d2810b0a5e0792085c9430216298c1ee81770a51079630b81b90c26067c0d281e51286042c30b81b914c6184c0cf821f034a02cc2f983dd09fe1494067925b095e11c2292c6170372067c4d489430216298c309852489ff26a40dc8613128602cc2cc84fe8a5301c42948033126114be3d2854a8a53298c4a180b30be60f740bb8071019e00cc25783a7051e1c2438786ff001e112428784ce83cb250c05983dd02ee079418d8165183a0eb4639857a8a4b087c0378065002e0e44556823d01be1b2c362826b1235142e3ee86ae886b0e4421a450782220f740bb8071089200cc49883a700ba0a3a282c7f7100a0cd2280c7e10fda0cd227fc5770ae61f4c2e281770fda13fc1d88bf9024d13fe1ee817709360e9e0038e1c86730e9c80240c3818606542da803b03c60ce227cc3f524150ce642f8a5907620ce41d1403b828200ec0198094818726a41928141092213e40a183dd02ee04440678033012a17242588319077a0c6c102828f09fe030c42f44ffa65a202427291b48923029c24844f98bea46dc37e870d075a26a422187a5102a05dc1698111019e00cc04a8319265a1a7c404402f805e11ca278c5b30a462432273c043093d139636186c9001d13862c7858b1b1111f6309840705b6069c23e8260843f101c10f44df86f60df468c44dd820e014a26ac51d0186489a268c4b907ba04ec0a0803b0066029c172828c899b24fc3358976897b0c0460e44bb8b8631cc238c4cf0e12143a151c4531fa211c212fc1a701660a8c42f402f809602cc42f870904be00bc26844b38dc209aa23bc51d019a38da239c141033e00ec00ec03324ed006e05981b900360072227c613089d00762a587110c2600743f0844f98e615d200dc9430372006c229854b0e2202cc2f983dd02ee050c09d81a1040a11cc4d78c1d08ee0a2c2688767223a4e1c00e87990f42127c224800e8037152c40a89430be6184c0bb851d097214f42e684af095a00ec014801b089e09da253c57d20a1126e52c885e8927165413b4481828204ec0198480892302b401d44838a423eb42ba448182760f7401d811f014e06542da809488ff0fac7378415077e34ca130c24d07ba05dc1309151050e06540b285b308f61f5c3be447b8af611ec2ba4469849a0b5c234447d8a46184c108857b08f7166494d82b722bd11de056847580860b4a239c11f000a029c1694471a586047a236c5210f010d4600f852306a111ae05681d9051511a61ee8dd088a3029c22844679ac2357427e8d1c88cb0f148ce44618b16036222fc24d05b60a1a22ec06b0aed116e27b887288af1cd44bc445596ba0fcc5ce80c901490c16143828b0cf20c12052cb5d17522e6c0528b9c88a70064006811e80e701cc15d4451815a00120dac51f0369111e13f84459dbe031a221c70d0dfa003a21ec38303ae0bd421e888c88830e2c3d287fa887b0e8c6ea8e0d049e042c00243678cda0d9c98f424b90d6092a21dc24d080e05e41eb893115f602ec02f44398baa187c8bb90c4886f2284892443583ae388411e44298cda0f1e3ca898712390ebe40c91dc873f093416b888e86ef1f14497891c86cf25c44784317862e491a1a7c24f018d0d063738890833b16740ce432f8b3a222a094c2db02510c36393882f0d2a13aa07cc2db049a0f7420381790f9a24c4720805b0582088c0858aa505ee171407c429f94c60f6417a8385206a3b4c0fc80cf050b01f476f425f816632fa121c37b122d08a61428820839f) (ReplayFast.packedGroup 6 0x185c3e7802f0b32200440282350a1e097c2bd852300e2097c30b850f046a09fc1ee83ab04664cdc025c339176500be3e7835f073d00ae00d88410c2e06e400d87cf102e0f740bb840b027612440a088e901961664400880500564c34025811100660ef41d38287056e00ba025d30d028604ec08f84690096257411e402b8036032c40287f7100216640a1849102761f3c30b81070b6a22ec01d8e19005608d430b850f11d2102c1ee817704b611a41b88685194e011409881368197006c3e7814110760f740bb86170196063413b8318831b04a400d88e90282124409d86170dca08d4287930d2566400c310901f21fa11c40c6932d129600ec267912f0222126c1cd902308c613045d540cb803620ec09487cf11d205040a184910276102c0928611102e0f740bb86171286041c28685b30b6a22ec2b8803b25661a9421783171352491c0f183b11c820a3c16386db0196139421d8375094201ec0b691eb11fa253420b861d0bfa2e7218bc6a50f9e205c1ee817706b60c7c18b442f8b162f5a1adc6490c8e0c04904431787ba05dc18b835b101109e613c85950f9e184428e857100ea05dc40b85ef0b9a10bc2248107005212c40668540820f0f740838194885f184428e857100ea17bc2a192b3021a33844748146875718440ca85b30bd2097c2bd439f84be15da1adc7b30326481c1ad43178d4a0f740bb831708d20dc61ad84bd25050c5e35289a901c20c5a18fc48f22e10c663e782110816205c36984a1008600cc08f8319077a0c7c40442778286124442087cf042223a42058611102e0f740bb850d0be6250c2398a6304ee15ac35284b30b9a4a0c262839e84ef4084273830104ed0d7e42087cf042223a430883dd021615d42bb86a5089611440ca835f0a1a45c422883dd008613c4019821f03ae478a1afc5750a4203bc2274131899a4454889905f0a7219cc3b6813086b7194432b9282856f14b411e425f91d20adc13f423391fe114c0378a7080e312440c4845111fe054a00dc01b00e206864258bec8037006c03881a104be0d7c42582330ba62f0212fc01b00e2068412f8371109644e4119c5ff0c2e2f041ad890111ee08cc30f43718afa17d48db87a513521c3437e86e508860eb436183698722202212fc25f0342006c89c848b12a621e4038884b06b70fac3c28b7e84bf068400d913900e2212c30b81b9064a0fac7fa871f1782072c16b824d080e390411141cb979a05cc5b541a180e2023e4258ba480e3006c04781cb00e22ea45f78bc5176e2e0c1e284f700a614742ca858f06fa18844a9887927223c6459e92fb172d01c630b81b90396023c000801b07ba05dc30980710a3a17bc25c859525f6097c2a187b5021a41442b88141034200cc8d383bd0ca20c02038c35b07d617fc0e5808f003601c45ec8bc3176a116c4a98879097501c61ad81cb011e006c86f83dd078a0eac1b487d71ca64bec0a1886504221b942d98071004e00e422882c70dce13c4145804b03290da600d90df03960d6c04786e509160dc41b443ab878a0fac2ff83dd0afa122c2cf8027007203644a987b5058e1b9c1ba88790c960da472981431afa0dbc03783b105f611441464369971a07c45b8435b8c2e06e40e585ff0036437c5cd808f173213dc30f894b225e126c28e85950bde2e9c5b983cb10421e0c2a288230dce2e941ee92fb03120ed413041cb811e006c86f8e7906b62ea45f78bc517b62edc1e2858909ee18844a5912f0396338c373878310c22fb21add02f011e006c73c835b21be1b941b4839b97b22f0c2178bb486d3122c4a5912f19c6009c235902286b717fc047801b1cf2185c5cf8b991736116c4a4912706b50a5e1c2829686b72e74165885f01f22d72172cb3309fa2ca2047c01b21be185c04782e517522f140dc8bef0a3a166497d8bd1172e17f41ad42e58c2e0b940dc435b8c9647d441442e5811e39e425c851d0b32006c86f86170c264bec12f87b520a208442b884910736067c0d0844910be00ec25886cd09a203343738749232620241ba826107d61d745e18bcf02e62db2130cb9b173a13e45ae84f30315097e86f825f07d646944d988790976192c3c28b7084bf17fc5cd8b85173a0fc41ad8828811f185c12f80c3011e06e20d2cbbb09e62f1a061c58b17b5023e309825f090245142cc83dd07d6030c04787d71ca6100c97d8143042216cc432807108a213c40ca8f6d00960934130828f058e0da2047c0c304be451424085990036437c30b81a5011e217c366829909de0eac1f585ff11f223ec893912f1066408c38f86e705ca1da21d5c29909de185c42f821107d617fc30983c50036437c1ee81771cde104c163837510121e0c0c98ce31332449c419871f0ed21c0c3d98651090612440d0816508be39d2047c0c304be45141f585ff0902006c86f86170f6a20c44d589b1136644bc47b88792046187c73786e709de0b1c42f87e90ed20a543e98599011e0d8c0d0847e811f1da414a861307ba069c1d5828d011e15a424c41a58186166429480c304be45141f585ff0902006c86f86170f6a1f4c41889ab136226cc89788f710f2408c30f8e6f0dce13bc163885f0fd21da414a861307ba069423f83b10efa0a34291808e88ff0f740bb83bd183a09343a240c384be12048a2801b21be185c249847f0185124e12f8481228a))))) (q (q (q (ReplayFast.packedGroup 6 0xf541c383f9000e076c0ec80ff00b2120c17e83bd001e0bec04a81b28217008406d820100360b8c1ea86170a2248b45d9929b0672085442784090609036e00d82e300420e1c0198237047e076c0ec80da805f184467087db005e12441b740db80360f541fc86170fd20dac148836f05f612440a281b3051a02544278712804300cc06e80330036036c0108de91bda0ffc083884f23b2437c30f894916722e4c7128bec8043185c0a9850d0042166438b40718fa61aba010c1470066036c0a9801b05c6117c03f8081091e123411c800703ae006c1ea86170a1a041c20e804d08f6112406f81b3109e0084038842f0bde4a4422e85408043032c86f861f1292006c1ea81250ada042c01085ef016e44d426b805282a7036c00d8617083a01340a38033019648b422f801b05c60f54427800d21be13340ed81d70c3e020c1ad89490afa1654893805306e20b2c5e64147908a006a038c0b720fe01c45ad40db81b6051c30b850d0b760bbc24e414781b6046622f801b05c63d92085c56d232e0d440a340db820e185c28680db0b760bbc02540db8036107422f82e3047e08dc0ed87e903ae041c30b850d00660f5442288010fea1b1406f847f01b615dc08591b50a82114c0a940db824a497c01085710b62150437280b7a13e40f201dcb59164e49945ad402196c22c9c0108b5a8067006c17183d50c2e0e4c0d48033033e00ec3eb85371afa4a1c1d882fb0a1a041c7b6925502320a1c032c21302a500ee30b801b00660b8c1ea83fd0352213c0bc803b00223db492a828d050e116c8a582a702c900ee019839305c6093c06d806500de11b47b2823710021fa436286cb03ae0d7a019c2e307aa0ff41c981a9109e184c0bc81a71ca604ec0a08343007600cc11d87130cae193c60e830103ae46647d440338c26069c0a0813b0066394c0bc8295051a0a241de81d70efe107c2ca80b680770ff430981a7028204ec72982e307aa0e4c0d481790ade15940c9823b0e26195c32786dd183a469c01d83010da6476c228419387fa184c0d3856b0aca050409d80331ca60b8c1ea81a902f20a541468289077a02dc0eb81930232151a1a1c84f07260b8c1ea81d9099a0bbc8cc89450c8a01041a144cd83b208dc2358041060913162fe89a085ff0e343f1425184a228e217ec3f9075d039610380e501fe0ef2153c2a7060107a61fd82d907aa47cc32981e9040e1022024c2d9049a0f54024420987f60b641ea91f30156069c0a082fe81cb0bf410480e4805f4b8c01744c18c22338225ec1d91be9034607780d0893706a406e44938a3a126c249808289431124285449b8086150a017c02f0e7d124e033806b1fbd12460a2840889030adc2404483876209441b687d9001d12061b7836d05f6080400e4451889215ac73a8007016d02ae05880aa883f3f3420f857086a330741a844099ca606cc2288189027a1022055c0ab016611da068c03301a111ee2918033083d02de2fb80b724a64d7a239c8bb08f5012623c80490511004600f80111fa20e921afc3d502f2184c1fe835f08e615d223fc5c706bd11ce92f857088db01bc032823e88d7076411c42c3800e2512134c6170036213c161808100fe0f54171839308d61b4c238823903ae076c07f80dd1fa2184c1fe803304d2107c2ba42c385c60e4c23586d30fc608fc120806f03b611c43eb83f905860f7c23987b288d7067c0d9445f884a006a17fc24d03ca07a493b81d905fe00121d1c28b050e03bc1d8846c868b06cc20e8e66841b0b8c1c983d500ce4c3404181d91f0a08e4143870f041a0e8c0d98613253611ac28e834484f32164422845f0fd21b2c36282790a4206cc0cf927488bf117c0d94477836610741d2434386860a2a239c1b3033e4142238c5bb24ba15da235c613041a4a6c2b8446380ca42a222fc2e307aa0e4c1fe819f0c2605e43f1823f00de036c94d824f0ae6219420f445d819a043404a43718c42252489583710c0247fc65d8ccd09ba33521b8c3711881025612880050962025222dc28d0cfe0a1a18ac45b0b4e17546348c5d189214ac27683951246237c18a445b8c3e252c46f912f103e31a46248773072a0c5222ac6d30481113e1038145250d112e63390b5075508161fd82d9049a05dc1ea896f0f2e0a1c1468195042a059410290e1101110ee126924f050e0a3433f87130db6445a0c8c24d0321107e2e2877f07790eae2158b92812b00142288094873f17542e98cf2873715ec3f5857286e3311426e8c3a86bf14843bf8c1d001d0d6e00c806700d615dc134c3ad0efa3072006c239046e20043f486d30d8a0034041806708b90036006927b04d1016609e803300b10d16813880885df16ec40087e90d4242142bb410385de040c7ee431f97521154130829716550c6639282e8862f0bd43eb8401070a432c19a8ef3017d0ade0a2813d00390a3e1f283e716b509e600780df04d509de5e284f317a1097e28e857100ea4a6212dc78310c1091e753869d1dad08ce28e859525f5078e3088246831b16543e984768093012492a413197b62c8c5c18f9117dd047e5bf8bd7163e3e445f5401b803642e2088c58b18bd007600e80ab0009041e5e684f31781032e30085fd166101c686e834521ed00be128828c8057205c126841e8037185c00d82790056210400d402b8c2e06e4015801b0c22) (q (ReplayFast.packedGroup 6 0x1b3c0b985fd005e2db459f857d1249010e178804310762f342fe8bc10ba6072c8fc83c116ad0106037805880772d543258b42802f185c00b85090b3201043b184ef1082212c006802f007606ea017d0df226e098414c8056802f185c0dd861703720104420884b001a00bc0f0827700b2005c032806fa16e13cc034cb6305922d2a032c3231cde01a447c84f3224e0b2c5b0402f805e010442590df1082003401d91370d9e17fc00b82610ee6187c835871f12961da489786e71046015e5aa82c916d900ee00680650076015a017c0411082212c00682c7005e078413b85ff002e01641918e6f11f2449c419806909e61cac5b0406997721bc45a54059973613cc5ce402f858e0104420884b001a00bc2cc805900771474243803b17a22d5c5e28bef0bfa10e202cc041058e21044258057a1be003402c831f051e41ac024d1f9233a13fa017c00d00821d943ab8761058e184c420884b005e08940248eef026e1b94032901f221a443c888805703a100be02082c71082212c01780658b2a15f486f800d0c42254c43c8059063e0a3c835841480b300ec029402f80821d943ab8761001a0b1c420884b00b21b94017851d090e00ee86f803b04c101668869003207a443c888838112c21d042e590dd041e16ec09b936121f901364d487a9001d012e2588256809316542f78492808301042cc86170a1a00340248107009616ec17784988093003441d80438c2e143417581070085010630b90b9037248b4006804d10760124020808300d2012a024c04d1076012406f922d0c2e143400682eb05e2012c7fb90e521da0bbc0a5846f21d1013691686170a1a00341758042809348b400685bb0092012e06f86170a1a0bac178903b21a243b41528b6a809309fc0a48141256501060208474808f08e484a823e80871c64178808521d500ee0a7919c803f0934072400d8036216400d800d05b2011c00f403382861f6c193401f803e147400d800d07f60b6412683d50c2e2114427859500660e243eb92fb089e01340d980cb075e17bc0f480c1249e10ec0498479032a0a1c37380ef03f63ed446280fb039a0594362871f024a0bb44048783099e13bc18a8ddb033217545f74033803e165400d8845001a185c019803b0bd60fec16c824d07aa109402681b3128602cc4478205050e457481f8164807700cc00f85950036211400680cb0022041c30f89492256213c30b8425036617bc102871f08960eac8f040338c2605e400f851d003600341fd82d90c2e00cc2f584b30412063423940338036003400f8595084a184c0d48179109e211428e83fb05b209341ea86170a1a041c01991f312de11cc02488bb09aa16dc1de877d21c23e6403281e48067456c8ae8efb07f609341ea84790f223e6483a401f8036003416c8047003600341fd82d9049a2114427812900a617fc019801f085e1872019c01b109e06a408f401f9292252c61f912f003d00be2c78bb6803b44bc00e401787e2005a010c72b16ed007e1728b3a801b006c42c800c803b3fbc21b401787ea2d6a008c84f21bd003600d8021001a005c008800d0036166424d826880230034010801b0022005e17183d507f20e1c06e87d7033e35f41b783df07620bec03782031f920342008c01108c60032008c01b083a003417183d5002201bc2dd829d05de08ac4a282ff03b211ec00b861301b9005e4bd839a8023006c212800d00420b8c30b823f1002126c13c400d8042006c00b800d07f20e1c00880810fae1202008c021002e003400d838707f21b4c3eb894503b21202006c0170042006c30b802f00fe0204006801d003e107423b8011128646542cc8470801b005c01780210036185c040807f003a148c0bd801f05c60f54212841d015611dc0088943232a03c460e8599001a076c0b283ad0aee15d42448c1e805f005c01785bb05de166424f402f8232005e010801b0c2e005c0178e53040200cc04181b30086250a019c2e307aa0e1c1fc82030fae120405881d904821fd41d1402f802e008400d82e307aa185c22f802f04260884034808301563f247c2804307621c444a18331068a08342ca811e805f005c17780170b76185c28782350095005e010801b05c60f5400b8387021608dc11f81d90fd20adc1b7401788be008400d8617005e005c36286170036008422f802f002e211406f82e308d6020c0358070802f0b8c1ea8017045a1fd43f480ab0745005e42280df04d60b8c11c846b03ae020c00b84771286114c0c68595019a2022017c01b05c6117c11f86c500360b8c22f884501be08fc11b81db0fd2075c30b850f046a0084400835f23b206cc4a180fb176600bc2c7803a805f163c05b40218066037400d82e307aa00841c383f90066185c06d8145010201fc02681b3081202540178213050e0ec41dc80590fae0db2017c2e307aa0e1c1fc807f081203fc0a381db045a00bc06f84a1001d025660e82fb012900be1ea883f0fb600bc148864f0e260a320a3c23905160c143638442828b036c00d82e307aa00840a382030402084c0a284c10066032c916801b00420e1c1fc82e307aa213c86f80830c3e12f45f68949076209bc59c414781b6006c010838705c60f54085c7d705220dbc25e921081ff1f647de40db80360b8c01083870066185c06d810b01fe11520a2c2510e7d03fe100820305c6) (ReplayFast.packedGroup 6 0x2fb401d801b0ba617fc30f895310f201040c783c10e8e08161bd8b92831f00ec0c742019726192c65c418f801a2d4a020c03b0036054c2e980110286063c1e08040831f174c2ff861f12a621e40f6800d052e320a01dc01102a6006c425800d031e00ec5ab8bef172e064e378909a807741ac2e985ff0c3e252c4a9912f10f200ec3a390c506f62e520c7c00d20d6174c0a18193008317fc8d6861f0f6a254c43c874706ea446a00dc01b020e054c00d804103522e92020c0410217185c42781ba813b042c15886368083006c020861710be06a40a9404180360034042818f036217fc04e804117dd06c621c8bea831f2c345aa8b570bfe06c200dc01b10b2016200dc1530036212c0d48ba9035217fc03240e9880e0b0494283b11d360e9200dc84b001a03a442c801a82bb2c342b08b4081d3054c0088049828626f2019c617210d00be1c3818e8037174c2a6801b005e149c019815d0bfe129409b84391292252c51d8c8917fa449c49088a1225e4a8c21583f10e3a20c41868e3310461dc439080e9009107a616f87331d6d054e459815303ca2ce20a9c1e5020e07945f681e50022185c0dc85d30c02187c7b0815283cb185c74341dba3922e9a0ecc401247907562f38b3a837f082c15f418b870a419a0aecc93182a212c2f38d6681970e1406541458786062c0a29391113e05740df418ba2460f0c0a281632721054e4a4912b23fe2e4a00bc5ff09c620ba008c15316c2062c00880168317054c00b818b020e07544228daa83ab0fd43b9872b1b2d054e0a9818b020d07460d48b38839713cc0068b4a8083174c02041538316054c00b81cb108a2fb20e5c00d0ba617fc30f894b225e06665f590c516a5064e5f78b5709fe10e20c5c859002d05ee310894b114205ea0c0cb43124a2e520bdc4c3124a2c820b9cbef218a2d5a0b2c72b18b505864a48921023d055e2548bf682ab13dc2798bac82a7213c00b409d964602745ab414f87820f14656414b82aa136a0a4c3dd0879051e2e98172828b175c0ab41378ba620a2050c02d0141047e27984c482070f24081411986520e9a085c3f904e903fe006800881e310041b940638802018a077c3d103a90396336827c81af101c11140cb87ae035a049c3e707d62dba037c5d5078a036200bc06f0126005c5dc800d019621045e040df878a0f0c61240cb96c2032c13b40db8b162702037c0db002e13cc049800d16c62f3c0378b4a80270f1401382c70025036e00b84f310962f32052c37d077e036204ac3d1097e252a049c059002d02462e985d11b3d00761eb88a112fe3924891837506f603ec00e8c4f206a1eac630407185962e72032c00d00c901be1f380de80cb02545cd4017802e40ba020c439218a1bc42d6834a8067326460d85e71ac500be8578d611ae6306464b85ff10fd006e857801b005e17fc30f894b114200cc5fe8439182500ce0b080911ab9006e6b08d73183235ac64b85ff003500be60d81611ad9006e2e9806e802f019400b80410066006c67a8cf3073e0fac2ff861f12a621e43c2864b197a0a5c664401b87ce006c6cd8d99005e17fc2ea82c70592187c652894b12a644bc43c902319c61e143738783059a34a200dc5fd003601c430f85d5195a002c6d640719292254c8938879059601a465740338082019400b807119e60e7c67585fd0c3e254c43c864b199200cc67684dd052e32f2038c04100ca005c00d80711082365a038c5fd012617541e28070812717f41f38613195a0f04164806923f223e43e781490b4e4244490871f0a3a165483884ea80e30f9c8fc82c9108232aa020c065002e006c0208071012631c467e8cfb0bfe10e2049c5d30bfa20a44a9887901260f1421c864b18ee31b41f591ad0f0a104c20181430f6a23bc63540939a1203941f58785052e330a038c5d3014a01c4077861f0bfe2f42038cdb900e232d2020c01b002e01940498b630ba617f4414894912a6248443c804101ca10e406d40e598ea3354068c3c119f1024e00d801700ca034407280ef0c42162c0498bc681df252c89790c5169503964208db481a341ac06840df85921bc419140498a36012206ec3d70039036e3258c6c81a30f9c2e985fd105247e44a489530592248443c804108260dec4208c8e816f0dec68a40ab8c962e4a032c065002e006c05580b7109633c205bc0b70196212c6cb40cb80162d2205bc84b1b5502ae05580b190962daa055c5d30036019400b80a5015617fc30f895310f201a44258cb28157212c6db40a58ba617f40b9882912a621e45ab806987ce01a2038c3c105924672034c2c91d2d019603890b8802f2e7403490af002e02940328cd8814b006c2fe8069012b2e9c21c8b44802f17f403490af1082187c4a48921002e01046af40938066005a032c0651ac5024638e84c31c8e3252020c61319c2394c38f804080d3212c85c801b00e2185c06f850d1aca3374175806905e243b2038c3e10c2605e4006801719c200cc7298f6d012249844c182a305a501be04e818080d31cac6b8406587ea062a02bc3c104350126376892c8087138c165404181821312017c5d508c9005e006801700b201041478107109621040f0806504ed005e00b800d018200bc5cd8b9d168a2d745c285fd08720fb45d380a5107a2e92017c28f0086210442590df20d6012485b8069226e))) (q (ReplayFast.packedGroup 6 0x174c2fd85850c3a254c0a980aa829320ec40b8beb029202aa0aec5fb0431054e40b887916d605261f3878502922dfa0a3c40b00e609fa036c06d205d04f603690b881a3007c036807b90822e92036c845003d010e12981d8803f01b402185d3001a007c03d80090bf6161430e895310f22d5c0688b968163161406c407b8ba604f40588009172e17ec2c2837b025a187406c8949129a0e5c47191eb06ae05b40b581eb00f603ec21a413d8162137c2e980090bf6161406c83bf1705007e09e806d0086174c006801f028e0f640a980090bf6161430e8949129644ac89791cf167a05cc40a888d04a605720a9c01f0ba600242fd85850c3a254c43c8b5700d22dba0a3c00d008601b409e801f0ba600242fd85850c3a25244a9912b10f2473c0a38b6f167a05545f6414787ce01a43c28c86803f174c1ee80090bf6161430e894b1106007c0628bdb026f0bd41c181d706623a2c31c401f8012174c2fd85850c3a252489591cf129644bc0a38b3d17060efc09b8bef17da1c1c00f4137904604dc5f641478012174c2fd85850c3a254c43c8b8301261e12058c3e5172d025617a840302f209c412783d7183a0252036c06d0086174c0b180cb0b0a167c24587bf0162063c0a940b18ba61614245895310f2252c897859f0f6a051c03490c501e202c45b641478ba616142cf87b5028e03c459f4147828e2d2a0b1c0430ba600340b1817b001216142cf87bf031f212c5c9417b82c6110403641638086174c006816302f600242c2859f0f7e2e4a0bdc04302c601b42e9800d001205ec5f54185869e14da0b1c06d0086174c00680090b0a167c24587bf1296254c897887902c611f45ca4181a25e0f1419e882301b21e0c37383750cc5058e00485d30b0a02440c0816302f62cec07c8b6c82f70bd42c2817a82c7174c245894b225e0fac2ff8147179e0bd40b141818ba6122c4a583eb0bfe06020bdc48b12960fac2ff817a83030bd445083d702f62c841c2912303ae31e20bdd12f02c70f1419e80d90f060dd431c41378dce007a036c043001a01b409b884b16fd04de1f585ff0ba60df41df81ed01b224042c288f7026e212c6d9416189d21e52036c0430ba6003400485850916254c43c81ed129644bc2cf87bb0f6e0fac25d89c9078a009c01c90c50dd21bb44aa88d3059e051c5bb404380da2ea4021806d1749057617a83831d36031c24b415587160b7c0fd83650212098c1d48f588087010c006806d001235bc2e985850c3a252c897884b03b5010e006806d1ade04f40218ba480bb11a4084819080870034021800880b3007c1d7870300ba016c6f840439096174c048858516562e9c02c8b7301f22d740218b9c80b3174c0488b2b0b0a0de41e58b8500b22e740218b5d003e18643738750803f0b6c126840307ba05dc1da8289052a029c00f83bd057603540e9413da17201b6036885917d901b609e806c82a725244a59127225e12545a190c51729052e3df839c827b003400485d3012221640e8406d909e01b406585850bfe174c30e894b225e04f40a58b0d218a2c820a5c8a10d82130c5aa413d8196174c2ff85850c3a2524893849500da174c30e894b114206040bd815d161a1dec5aa406d909e2164065813d17d601b458f413d819617fc2c285d30c322524893849510b22e4c065885907aa17fc2c285d30c32252c58f861b07122fac0e78b7e819700340044095870a1e945fc8ef3007e031c86540438ba613cc021409187ee21d2036c09503ed01961f9887480770fac00d83c5165a00f40c28958803723e41708e96802301b41dd80ca801b006c008803b001a0194308883b08ae25e43e7814f0e3e041c0a98b9306f60f9478c890111ee1884048857d0b4e424409e851d20e104f60a7841311f2240449088f70122168c2ea84eb1b31024630f85fd1b2d019601d814b0036054c0aa806502c2058c09e83c1012236aa09ec00d195502462ff80910279058e425806482c317d4190413d827a062a032c01b001a00ec0a7815300ca42440aa8bc502c617fc0b04065803600ec0a9806502ab0fac1f28d4a80cb054c01d801b029639e4032800d029e104c47d912f02aa1e0c19e8bc2831703640b1c37b1711054e008804902a5058606c858b177504f62c58d9e80cb0df403240638fae10040bb83d9070a018c17a89a90316113c755800f027a02f474181e7000a0ccc129811880830fa4121403b8082006c6af884b0082006c6af804100b2010400d801102a6012469b84571ac617fc8578d61001a32440a5861f0856252c38f912f23fa1e0c0aa8467064a00ec06980d500fa033c1c88a2282ab14742f7830e82a7185c02081b88297010485c41458786175c30083e9028a187406c814b217903a61f5894b12a6228443c912312fe10541bd81631a923234136803880cb0dec687404190b2006c5e0403b87220b7c074401b803600ec08384f3002220f442381e303962f3c5c5819300b100ee00d801102a620ec422803b008201945e685fd036101964bc871f1076003403280c1196617f40b0813680cb00347298cb30bfa04dc4a98879040101065ce85fd00c900ee420801b8076041c01d82770036054c01d81cb078201041e084f317160dec78c88fb225e431442581e08083174c1f585ff09e6050c0aa82970fae16645bb905106fa11840d2403b8076) (q (ReplayFast.packedGroup 6 0xf142ea83e716fe0a5c00485fb02ba16144a591f7225e026c063833c8027007c02a83c50baa185c420802116de024c5ac89c3070a0a5c004815d0b0a252c01c835d1fea44bc3da87bb0f6e1b5c19e87830cda1b3c4aa801310122604281816080430154420801f096a17541f3808d170602c45a080ff0b0a00847fa40b187ce047a046c3e710820f142ea8297001217ec0ae85851292252c8fb9127225e0b2419e878300da2d5c1658b4a80ab01545c98055023a1034058800901fe0bac178808d105a25743e78b6b0c960f941bd875d0baa0d4c33680b111f60f1440683911e7e433c87181c103de0d343b68869049249ca046c40d103a023202ac841217e030c08e8b5b078a175409e85fb02ba16144a591f7225e0b2402a833d16861b9c12d413d803e12d407f8b971686047e03482c911f224041738323224e23dc08f4139999a104466340c39082047406183e5078a17541bd864b0eba0d4c47c89010cda1e0c89388f716de17fc9368ec7234a0ba42be858f0d1e1b5c3da876d06d21e54366898114a62552061c11d07ca175400f837b0c9612d43ae835311f2240489388f7023e1754325890111ee057400488fb06f6007c1f280c3164605bc5ed85eb01dd030e2ea864b120223dc0ae800907ca0dec73c80c309fe01ba08fc66d0baa17fc16591a50916187c174876d0b1e1e544c2892b09f504765b8811d06f60f941e285d50eba3c641a988f91202449c47b85d502ba03fc5ac83e5023e321c1658c7c823f19b43758b830bfe002c41991a505d21ca43b68795130229bc4aa411d90822dfa058c37b0bf60f941e285d5016103a64508f3281bf26ac455829a81b300fc078407787620be403b40ab9f8a0a0a053c3d102e9021655f88208057049415c401f803a20ec00e801f005621046d4402b803e0074015800d0012032c04285d502ba254c43c864b023d02164208b9280bb185c42281ba8057007441d800d0196007406f811d005600242c285fb07b2205c44680c5003e424402e80e90fa2156406c88e905660bc40a7813923ed0176065801d003e047a015c01d1076032c08e80df003a007c0068009108202ac4a58953225e21e408f802b1b5201562ea90228057210409e802b06fa017402a402b8dce105c16380850c2a05dc1ee802b22a20bec053413d9a5a1e1409cc3e719e1047e4208d5e823b032c81740ab81560572074c8410039037e06590b881b31f4447485590d4e0bd40bc8405102e491a065c8450039009e2c285ff07e21efc01385a506b9031e3c1806c803b007400f8bc0815717546d4401d9096437c00e4027892a04b40a5401d9096007400f8bc4803b02ac00e801f001a032c1ec80df001216140ae859f1296254c3df8883225e21e40138d49018a36840aa8137195a01a467940278b3e1ed41f585ff003e0f14013833d01b21e0c1ba818b07b210340bb840305ea14dc03690351de60ccc063811904a642da06fc0cb07d6103400f800d01be1614048815d0b3e3fd462b894b0f6a1efc38f83c5004e44bc6258039058e0cf41c286e70f0607141668b2481bf0fac2ff8da518aa0f141218d45070a03146ce858b02b649c44c68949058e3d2467740cb87d6007c00680df019616140ae859f1fea252c4a987b70f761efc897887903da34bc5368d0f067a408c33686d712aa05544b68cbd00d21bd206fc00901220574623895310f207b2055c01f015621646b140ab81560072068c58502ba25348f58949126a449c8c082cb0f6a1eec865892d024a246409c863b02d102ae00f800d001205744a49127092a02440558d370352312a055c09101a205540ae81a91292449c05540d190b23142055ccd90596356a00ec01d109643ba00ec00d003e034442580df003a308c61380ab184a17ec2c2815d07d6167c01c80271296254c06c87bf0dce0b1c897887906fa30444108c0d0f0605541668c0300d22ffa00ec0df028a04740ae894b12a6228443c8e490ac233e400e8c591a62352c0a48caf00d2055467a401d81be05744a9887919f2252c45085611c9244bc2c285fb07d6167c8fb8ff50f6e1eec163813d003a047c6a4818101d1047e89783eb1fea04f40a4811f195a01a40aa8cf2823f0fac7fa8039023e208436b8a3f0851052603683d70f5602b46d0401d828a315c00e811f186904f65368d2f0072208436b8428823b2b0c6d38da50bfe0fac0de8319023a35141bd864b06a63b1c28b88f90cda1b5c89391a50f721ef41e3411d837a34ac2ff83191b3a1eac1f5814518aa01b4654801b224e46943da811f0afa163c08e84d8823f0fac2ff91f7091600e44a588a104d9034600f88591735030640783f5230223d43db87bb05e502de08c8253000902b61c281ce8157309c0488bf080b30b6c20183dd02f2093402c406d87ae05e4201838505ea40d47798333183a2fe408c803f0309007e006801f00da210400485d302ba252c897883b033101b62e9800d00da240447b815d001101b6006801f01a204f4036884110760f740bb85d30c2e00242fd85850c3a2524490850d020e0524126802b015601740568153058e051c06080d501a636d408f871f1c5e23a443e87e121ee11a400a80b682a70f740bb802b049a102c40b91211a2e2a9423482d700fa051a056c8d7172502ae02e80aa814f02b405380c7043d052641d81491a0a) (ReplayFast.packedGroup 6 0x1fac3f4801701aa067c4c4850f0ae603cc2d985c32652133a00bc11b008a1fa43f587e106060194004807b0c2e06ec42790cd071e101c7338141008e005c6f08944802f0c0c03284071cce1dac3e987b51352185c0ef8213075a022c301914f0e3e143c11a8231002e13842c5842b1a75005e00b8bb6808b185c1818065001201ec0dd838f009a03540cf80450aee4a6c8da8046808b0c0c03280d50002185c0dd838f07a61fdc400804501e50136000861706060194004807b03760e3c4d4861301fe101c0bc8e670282031c02688090d8a1b2c045800f05760b0425682152566143c19b8571257e16cc267404d909e0e3c1e989a90f521fd4068804703fe013404580a3229e0c7495989450ae24ca463940c780120c0c03284071cce050430b807b03760e3c2be87f71002031c022c083008a3772063c00906060194203861700f606ec42780ff128a07741d280c7012e08d40b1411b8c2e0c0c032800900f606ec1c783d3080e05e42cc86d30236034c06a8139010201f409082111d561f8473983ac82371b4c00485990c2e0c0c032807b03760e3c2038e67027605843f0856f093e02041d2811b04a6332c19b416180120c0c03284070da6166403d86170376213c866838f07a626a407f8a8310121e0c0b08081074a031c94280970e3e05a42c58bed1856059444f88a7224e269418588bd07e235420b4cbed0bfe043c30e4165a3e20aac65b41638c42043e087894a82c3101c0bc8945027a001c0abd1a3014500c60f483d902ae0aec160873100621ec404441598e6606fa0abc3b1011e022a076ca6301d9054e112822f19cd05260d1825d0292027a0a7c1fd00fe01e207bc5f3020237e40ca80f7098d052e1c18f58829305e43bb410f9142460c0878b1e828f0ec417a8146827b07fc363823e80e70ec403940ef81de2f3a09cc38d07a60b0c079410f855647c45aa40fd895e0e92079c0d501a6101c0bc8241047e0ac40ee80f281a3180c76740c993b60aea03ac07501a1031e129927680f7101c1928a6300fa3b7c1d240658192161403d80cb0026213c06380650baa174407e83f9021e21141f7813c81fb01942ea884f108a21646a880271b85031e03d8013019603240a48859108a0bd4427838f0b0a0f4c2a680c707de031407581390f6a0574632918102ae252a063c84505ea0fe400f884f071e0f4c2a680fd02ba31944a584a9018e2fcc17a838f17f20fe41e981771286307401f80ea818f317c633815d129644bc5158c39018e47f20a4c07b002603244228859028b31340138c6682470dec44e9120821f03ec1f985fb0a9a019409585a5030e048c1ba87b52196472c8eb40c98012051403d80cb0026216406440ef89ea2ed2064c84f0c2e06cc4228e7901de03242c5810e81930fcc39780c91799051603d80cb002621644278845028a185c0d98e7918ce04440b28624828b03f473c8138827b04f46d840ef8baa1744077813d804636fa09cc5d50bae2fd208fc599150504762ea85d11b75043e6d780231b7903f62ea85d118c103be2ea85d11b61032e5ac801300f6216442788451886043c07e858b0b1e1614065884f021e34141e980091a0e03bc09c841b015a301a077c58b0b1e0cfc4558cff0f5617ac0778ea7180103f668285d50c02187407e894b12920e3c1e983f905ea02b41378c0a821f043c08e85850b16002473c8cfe823b175491486010baa18744a4912b1a0e0fdc1ae8eeb0f6a04944b38cd2821f213c5b640fd8baa48a4669407ba05e004e009807b16d5004e42c807b00262d72073c2030b0d036e0d48b7280f701ec06d8b7e81c708fc1b0921081b7004c03d885916e503461f180e311d1023e0ef90f080f7023c422807a81872fac58f831917ad01ee047801300f502561658c28811f0254009808e8183067c885408f811e213c060408f811e030606080c307ea2c4c0688e7921f22e7c06d8b9c81a300245d385d50b0a0fd47fa872b1739031e1fa85850baa3fd439191810f6e1e0c3c5903501f60342061cba9018306a442c8b1e81632164618409b82b2187204ac013012a00742fe809b01621cac16589b111ee0fd42eb815d05d23fd4004858f10b22e7c2088b98816321645d4409b97da0fd439582cb136223dc2fe85d702ba0ba43b9800917ae104411a4095803a004c5e6884b013612d404a858500122f3c2c5858f178e02661238bac812b0fd42ff880f0bae05c47fa91810c3a1c8c394894b114244bc04a80ff13c22f3c5a583d100720c641558e3310421bbc04c80fd0eda247447888870956419204ac5d707ea3fd4394872323021edc5e780950bfe175c30e894b225e3fd4407817107a200e441081c106cd026e42c8d68812b0fd44078245079a175c0b884591fea460401c89491296254c39187bf0dde23b445081c10182039c0c140938b1e1872046d10b021e03dc9aa40698f56147c087850526a901562ff84fe80432f1c5a6800b17b5004e009840d02f20084201805517d62dfc5b5881510760e1417a83db0f4a025400e842305e22d4c37383c100d2233c1394055909621040498b6d17022fbc14b80090b0a0234062812900a902368c180559fea1cac5e74021802600845f58b7f16d6007c297883b16a62fb40058bcc8043212c5b68b95004221045f74021804e03fc5aa800b179d004e02a801316d6)))) (q (q (ReplayFast.packedGroup 6 0x36f43c1832d01ea196200cc027000a00cc18180651cf2018c08e8b93085e48a2002c617002e06e40138a630066005c181806518ca30e42ea801918c605744a48935000a21140a24019879e175400b8a2b071e12d418180650c2e211473c806318ce044462f8c4d0bfe056c01c83f112961b9c37786eb1fea0d74897871f0d1e1ed44af80e50f0622fc4b18045024a0d241aa80190d6a07f483d880121ad006618180650c2e0062022c063071e0a4c16e8019009e07f40fa82bf117611b4400907680330b741c781f913520fec53185f30152005412984af00960af426981ff0a1e047c00740058bf60fec1c783d902ee0bd40628eab18be02f432c801903f203ac12980050f6a37348564033909e00c630b80170371009e00b863e80330bd40ec80070665005e00f830300ca006421880170c2e221200cc0190606019416f83910606019400b87ab0676011418180650032216400b840702f2185c0dd83d9148a00c41d889308033007c01380170f560c0c032861700320f640d4811514c600cc1c8809f008e0cdc1d88225044e271c028885e808b030403e40338c2e0c0c0328017004e00641c88a631cf206a43d581f9148a01f40a3885e8033185c0dd84270c2e06ec00b87ab060601941e9838f00c200cc00b83d3060601941c780610c2e01140268009108a009c00c805f076216f406b915b22c63f5404b85fb0b0a043c0fb809a80c30bdc034405f808a101c03e801900e6087a00cc0450f56101c0bc808f1d560cd419987150232094c05a80051faa24f42de873b043e37e400c404d8f56101c0bc86130b2a1044046800100fa03f412c40458f5624ec08b8ea30b3a143c93e403387a6101c0bc82f51da619641998ef3016d009e00b883b1dce213c3d5830300ca101c01983910676009c2ec90b9233e236408a8a4524c20cdc1d88ef6804f005c01983910f560cec77383db10760c0c032861705a21bec01680d90012042c46c8115148a219c023808909960cdc1d882f9046a271c362822501c20ce469f80271b2500ce00b883b1dce1eac18180650216236401985d92336467c1c8833b0112095406b4033822a3b9c1ed87ab080e0b4453181c7009a01dc282402d8bda0c8200cc1ff0d8a08fa00bc01f002e212c1818065080e05e4367839105be00b4000803307b217cc531805f0106006406a815903fa24f4721806704720ec410f81df008a0cd42de81891d95017e5318391080e05e44318241047e07fc0fe8047008b1e741958156805b0c0c032801705be0e44367815510b2212c42086170a06011403f808100660f6403d8009008e1e0c3d4879d00b61da4373803703d207fc06991df0242033c2c2802d0a0217ec0308b9500be41ea030c5d510e2486202fcb95004e0dec6b9404783f20a1400a404585be0e44367840702f23d94431813d048207f400381dd210e0f640798edf024200543ce80a2806700cc00b402d8fca123435740178606019430b8017008e00b421380450375011e42283590376067c5318446805b00b40d48045853e1e9442f402d870a0bd40bc840703760f4c75580bd0cb20ccc77980bf000e02740a540178606019430b8017084e06ec03d800907b2101c1c880450c2a20ec02381a700ea054c02f85a10a1e08d476f85fb0be60a4c2c290f7207a3e747d090fd200618840af894920ba062406784cf203e07f409484a3005a021c86e88cb0a32018202fc3910da6014443e849e80a3101c0bc82a9055a24c411e81df017501161818065002e185c21381bb00f617cc42f83910f4a07e4531807d1dbe00540fe91b70e161bec00482c7080e05e42c28051008a1e941c886170a1e08d486e903d00be0ec417c82c5001e45b434d880880bf1e9440a839107b20ef438283330552062411382252222407c404910d20061b8c48f9174808b185c42f87a5072200241ec86d300fe202424f844d0fbe011417c8500808b03ec5c9812d0089014600b84270606019430b81bb14c6217c3d2839103f201f476f801503fa17cc8db870b102a01ec00483d9080e20042d08a0100fe01441d882f906360b14070819500f213240a440518722185c0dd8a630f4a0c0c03281f900fa3b7c00a807b0b4217cc163870501f606240288407034e053c2de8485099d014609280458b0a2e4c01381231ae1005e18180650c2e005c42281bb008a011e53183d9102e101c06980d5019e03b40908501056a23a2022c30300ca185c00b8845037601ec13f80751dbe002453183d902fe12d40cb8585072201140238e9f0a1e08d487b903d21fa439c801815f20ba0624067901f03fa028404390dd087e2652023c07b04fe01d420383d902f2205c0a383bd1d561854369804701ee1262023c6d307223d9443182b300bd01161c8840702f2205c0a383bd04fe21f42d08505056604047b240178606019430b80450352298c42f87a5009a185c02281a910be17cc8db86fb008e1e9453180170a9a16841818065080e3b7c1c88015127a07f406380c300a1031e11f86c50e75030e110822d0191013606980d507220052023c30300ca185c02380d301aa01140d48a63019e217c09083910e09011e18180650c2e01140d48a631dbe217c1c887a5002a07f403f8f64808b005c30b81bb109e17ec06140178c2e0c0c032800900f606ec1c783d30c26046c00080450fa6) (q (ReplayFast.packedGroup 6 0x213c001d0b9000300040028037003a000c01680210b1e01845ba402d80020014010858b16f100860218039005a0fac2ff8001000a2e04037837b0026000c0108001000a05545b840439096000a01cc037000200145c1402d8042000400280da80430794001c001000a2dfa000c037003a004c010837d0086014402f80010bfe0fac0f688f911f62404893912f11ee420c3da80030baa01bc671815d0afa1e0c00490510a3a050401493548007008400081ed120223dc01b801d005a010c025806101de070c5da4001802600dc00e805100be00b40218021077e05dc02e85d500ce002428e861300c2165400092fb04b200e425688fb031a44bc12f800319c5019e2ea83bf002605744a9887902aa00e202ec03700962fba021c04b005a008402185ff06fa0efc76381ed120223dc174871f07d6103401b801d002601ac5ec86e50eba140c1a04043806e010a025c84b005b012c010805d005a07b448088f711f644bc2ff837d07d600dc00e8beb0baa1d74671861f0dce1e0c277832f0469017e0698ede805b017c016804a80bf0084004805d0bf607b447c912721061ed41bc804b006e0074009805100622e4a028c8a90041012e02e85ff004207b448088f705d22f5a021cbdb09ba2fba01cccf9006e2e5a010c04b10b2012c0d48b39006e007401c85850012010c2c5805117ae0f2c2ea858f0bfe2f345d98ea70f06008441040398096010c2ff8037003a004c02885d50796187401c894b0dce44bc0a688210f1a1e1c0d485ff0baa18744a4912716a61bac4f98b39179a024491490c9096e1c9c1bb40518096213c5f5404b80be012c26e8037003a01442c78b9f00c22e62028c05100960f2c2ea80430bfe18744a5912f10421e0c0098037003a017c2f9806700121654189406786f202445c281551655017e30b80370096207442f405180d2012e5d2884b174d00c620085f303f600c47eb80af0226012a021c05d10b200dc5d4403187160424222911a8043266402189a2802700c42eb80710bfe017c00983b71142252c30e858f068e01dc01b801d004201445b68009048e2d7a018c03100422c3a018c05f035200dc00e802100be004c03380730bfe01e41df837d07d607b447d8901114244bc47b83b705d230140188c090baa01bc30f857d09de08a2018c05f002601cc03c81ed11f622841db806711f2449c425803080e7019c010805f002600dc0398cdf1a06302c67e85d7076e0a042fe88a1217e252c0a182e90c3a1f5c2538d0080cf019c038807700f20fac02f801306fa17fc01b801d004201445b6806f0b1e01845af407980422d7203bc84b00cd01c601b802116dd019e0108b6a80a3008402f801316da13745b240038f06000a019c94b12a6228443c83b703da305c26e8c188043014402f801300ee00844298033006e00742ff918300ce01e40ae861d0c3e00242be858f09de01fc16589ab114244bc1db8071164101fe58b8099179d01e64a4894b224e228416583b7162d019e2ff807d076e227c450912712960b2c1748bc6806701e4010c02100a2017c0099183006626ac4d988a110f20edc0f68b1280670fd4165803305022c5a010c02100ee00dc00e80510bfe017c009808100fe03fc04180670c3a187c2be858f09de022416589ab136644bc43c81ed00e22e9a044c0611759019e2ea8067174e002c5aa4083909601da03fc081006e00742c2815d0c421754425806101dd008603b805100be004c1fa85ff006e01fc07f808105d20082040c94912a6449c43c82cb03da2e7203fc585109601aa03bc07700be06a403f407780a20fd402f8013163e01dc1db8419061501fe02883f500be004c03b830b136621e40f68ba480fb2c8426e8b1880d701ac09480a480ef1cac5e6405180be004c03b805100fa01562ea8037003a01545918347076e002445082471296024c5db407d80be01f4009405180be06a403b805f002601fc02e8037003a2ea402a80510b1e01845db407f80be004c03b807d89ba00dc5ed40798352017a03bc03717de00dc0d040438086429203ac037167901ce0658037068e302a02fc1e500be2ce2038c3cb0451017e02f8b6a80cf17545e7405f80ba008e0118bcc80bb2fb401bc841000a2dfc02e884100e222cc02f801f06fa13745eb8037001214742ca8066806f017c039807111660df426e8bd7003e17541df88450c2e05744a58953225e21e441184170dce00dc1784073908203fc02f80710baa17ec1df801f06fa16140ae8943016601bc4a5895301f60e6446f912f10f20c444118417039a1b9c163828a80e320ec5f5406b974e01a626e8b9e80bf21044228ba4806f00dc02f81890f8623042e1850f2185019e0bc8611102e0964918918b01f61e0c1bf4065985e0d1c6e040618d9a140c0ce859d036a126403580a92402149479d405f9faa0c1c88e405186fa0f9c037404f80c60c5a022c601179e01145f7404d89de06b408340479676091c023404b87420652023c1d5165d011644f88a12382010e8959127061100de3f080b911d100860108b9e806701c45ae4031812a301a013c42d0159005e0be8042800b005c30b81b9000a0c0c2188064803300dc045914e800b00c442c801f002e40bc00280270066005c00c80090b0a04ac5f585d5012221d40ae9229072a25244a58b93126a44bc06288451042) (ReplayFast.packedGroup 6 0x3c00e8005005e0f1401e8001008200943258003008603e401b88f9224e00fa00ec81d0075000e011802f0042000c015800f04f6212c0024003804606e40218027021a011400c803d000612e4011802f00420df41df801d1d8e1c7c395800f006e093416d80d6804f00ec011802f0042010c1be83bf008a00641f585ef0006104c47d912f007a3b1c4a1802d0bbe338c00787831cd6002401c8059003a1cac01b4003804600bc01083bf06fa011400c83eb082623ec8978027006a000a013c023005e00841be83bf008a00641f5841311f644bc01380090c0a00443da88c9004a00e4023801f005200b4862803a805300c40214027806a011400c8023005e00840028027055e00aa013c005004600bc022801907d6011c00f802100860df41df851d004e0494209801311f200b48958eeb004a050402f80290b2a462a013c023005e011400c83eb00420df41df841311f2449c00e860921061ed47c68026808f007c01b801d004600bc010837d00ae23e489382cb00320116420800e807f00fc00c4043a10e003a01fc2cb0039006e40e802f00020f141bd83e5037606e420788f911f6449c897884100321254004801d003600dc07c807b003e4314016403d8c12007201dc005006b212c00740278372008e42c800e80370b2c4d9887923aa0012009c3c102a2104a007c033001e21345f5401187d6327a007c011167200cc011800f11f6004c0748b7e8027003c47d912f114223e48938035174a0f1440689f30606004c5a9801b163e05c41558e33117a2564132866d0dd62f340138bed07d61824434883110661dbc3478955130204143ca4013801e23ec0088b3900660f5c0098b93035602b458f401380222ce40198013004706ac58f4013806a2e9400788fb225e228447c9127006639245eb85e504ce002424a80128037004459c81ab0065003e0198013006a2e941e283eb0826081401a8ba5078a0fac20983751cde0b1c0088b3900661e145bf81ab052e2c7c0048605001e1ed441889ab224e037400d8b52801f0bd420191d701e2080c178803f17f2003a008c0110076002401183b31749008e019803d007600240118beb00220fdc0218167163d010e0d78032807b21245f6403b807600d45d2403b8066183c0118beb00220fa43c2827b11f22f5c28e859109ae004a011c84d006500465bf80330076210c1c2801117da049409580090fae419c0118b6a80772e4c0198013006621345f5803508662e92008c035174a0e14008403590b600ca008c02717da3bac89588f9115644bc4418033081a213401a8beb001200447378b1f07b203145eb81b70bb604dc1784035881a0bd4019884d17d600441e28e6f163e03140318bd705e2176c0424027908600ca008c0330022004e4218bec8023178c1e8803313e60fdc42d8ba500262f5c7c88b7f002210540f988f911f6009c895912711422e4c7758c3321920aac719812f026600f401d80870dae00d4150824a8023004c5eb8f9116fe2e942f1801116a60bc401d81b71725004616383d700220a0c05588f903922daa008c2c707ee18341ba80dd135622ac06f88311dd62dac1a480111725004e5d283f70bc6004c1408b7e802700cc5d28013001204d45c98027070a39bc1638421115644ac06e82e116a500fe1c182f5080605e41eb806d183a2fe43ce803f01ce049a013c38505ea23e401388fa8073000401083790031002e005801c800300045c8403780022da2019c00117c900be0008ba2805b00045df402b80022f52012c001166d00860008b7c803f00045a8401d80022f2a00cc00117d1004e1fb860d05aa26ac45584b703361ed4015400f9032206c007400d80022e8c5a882c916d1000e0008b7d00062f9a002c00117cd000e27e8bd480030014001885916fe00040068021003a007c0098f910bfe15f42c280090032163c0de802510b22e62012c24710b22e7a00ccf910bae0edc450894b0c3e01345eb40138bae15f401b85850b16163c1db80ff00122f645da88a316aa147475388e10f060114081804725f62e52000c00d0042007400f80130796175400085850b1e01f40048b151d4e1e0c41089a5163e21e40f688591625004e2be8001002616142c5858f001230b46108ea70f4e1e6c617850300b61afc00c80cc803b0034010801f003a00940008037026216142c78009048e2eda00ec001006e2c8a006c01d0bfe00e400e85ff0066008401685d5079618744a5912f10421e0c0068009003e14742ca8e36801b0084006801d005a17542ff861d1292449c0008495162100b60008b20803b00cc010800100aa0092006c01d0bae00b40198021003a175c01283470012003428e85950bd64bec05391d300e900b62ff802c804b00dc5f7401d800600cc00980430bfe01242ea861d12920e240128f49003a012c1198008804b000c16e8012803b000c02483cb0066010c2ea85ff0c3a252c8978091009600dc00e85eb10421e0c4a48935224e0e242ff8013080207ec7aa802f0f6a04941b186270aba1c7c28982bd0a8209542ce802501c5012e000885917e5012600080130c2e06cc02480210002004c30b81b302aa0192021c001006e02c2019c0430bfe00e40008021219a010c2ff861d0066012c00081f1164100ce0008032809721646154043804200dc02940398bae00b63ff861c8043))) (q (ReplayFast.packedGroup 2 0xe1417a804307b205dc2008eab017a3bcc0018001070a010c1ec82f50666001c062802b002e013c20080150012087409f82070b0214540928025042e161a000c0450002216401940018042007c00c800f003a001401783c5007a00041f880030086006c0dc837b001a004400987bf005a01ec00440218032) (q (ReplayFast.packedGroup 1 0xac1ec81b9052e002400587830f4a00142ed83c521aa2084006899f126604da005c023005e00641f58007006e000c000806d0016007a003c0030002) (ReplayFast.packedGroup 0 0x110ae003a000c045004600bc00c83eb000e000c0218001018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40988 : (runProg 6 (evenMask 217) (s40988,get4 s40988 0) p40988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h34 h56 h64 h72 h76 h80 h84 h98 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u124 Z3095 124) 128),Z6853,(R u1 Z3 1)⟩,⟨(R u84 Z970 84),Z4134,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1590 93),Z5105,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z5998,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3353,Z7380,(R u84 Z183 84)⟩,⟨Z1137,Z4470,Z1137,Z1137⟩,⟨Z1837,Z5438,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z466,Z3618,Z7773,Z466⟩,⟨Z1304,Z4706,Z1304,Z1304⟩,⟨Z2067,Z5571,Z2067,Z2067⟩,⟨Z2772,Z6372,Z2772,Z2772⟩⟩,⟨⟨(R Z693 u16 16),Z3842,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1440,(R (R Z4836 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u12 Z2246 12),(R Z5766 u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2942,Z6570,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3181 u64 64),Z7029,(R u65 Z29 65)⟩,⟨(R u84 Z1025 84),Z4194,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u80 Z1649 80),Z5155,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6030,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z269 u8 8),Z3452,Z7514,(R Z269 u8 8)⟩,⟨Z1164,Z4548,Z1164,Z1164⟩,⟨(R Z1870 u98 98),Z5471,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2605 113),Z6200,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z510,Z3680,Z510,Z510⟩,⟨Z1345,(R (R Z4766 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z5612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2801,Z6416,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z756 80),Z3877,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1485 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2290 u76 76),Z5800,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z2983 124),Z6603,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R u124 Z3295 124) 128),Z7180,(R u65 Z62 65)⟩,⟨(R u84 Z1041 84),Z4334,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1786 u33 33),Z5228,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2499 49),Z6076,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z300,Z3501,Z7546,Z300⟩,⟨Z1198,Z4596,Z1198,Z1198⟩,⟨(R u34 Z1943 34),(R Z5517 u56 56),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u84 Z2661 84),Z6244,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z556,Z3738,Z556,Z556⟩,⟨Z1364,(R (R Z4800 u8 8) u72 72),Z1364,Z1364⟩,⟨(R Z2183 u98 98),Z5670,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2837 u103 103),Z6450,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3992 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),(R Z5858 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3020 u60 60),Z6644,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3317,Z7275,(R u1 Z103 1)⟩,⟨Z1099,(R Z4406 u56 56),Z1099,Z1099⟩,⟨(R u34 Z1821 34),Z5296,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2521 113),Z6116,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3566,Z7625,(R Z352 u103 103)⟩,⟨Z1236,Z4654,Z1236,Z1236⟩,⟨Z1987,Z5542,Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z6280,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z580 12),Z3793,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1400,(R (R Z4817 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2220,Z5723,Z2220,Z2220⟩,⟨(R u128 Z2881 128),Z6486,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1536 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z5958,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6684,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3102 124),Z6865,(R u1 Z12 1)⟩,⟨Z980,Z4146,Z980,Z980⟩,⟨(R u93 Z1594 93),Z5113,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2396 45),Z6003,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z218,Z3373,Z7493,Z218⟩,⟨Z1143,(R Z4500 u56 56),Z1143,Z1143⟩,⟨Z1851,Z5443,Z1851,Z1851⟩,⟨(R u49 Z2577 49),Z6164,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z478,Z3633,Z7780,Z478⟩,⟨Z1321,Z4730,Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),Z5586,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2776,Z6380,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z708 80),Z3850,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u124 Z1446 124),(R (R Z4840 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2253,Z5773,Z2253,Z2253⟩,⟨Z2956,Z6578,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3197 128),Z7083,(R u65 Z34 65)⟩,⟨(R u84 Z1029 84),Z4218,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5168 u56 56) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6040,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z282,Z3460,Z7531,Z282⟩,⟨Z1178,Z4556,Z1178,Z1178⟩,⟨(R u45 Z1886 45),Z5475,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2615 113),Z6208,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3690,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1350,(R (R Z4771 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u34 Z2144 34),(R Z5617 u103 103),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2805,Z6424,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z806 80),Z3881,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1489 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),(R Z5812 u56 56),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2987 124),Z6610,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3300 128),Z7203,(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),(R Z4354 u56 56),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1799,Z5245,Z1799,Z1799⟩,⟨(R u113 Z2508 113),Z6086,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z320,Z3517,Z7554,Z320⟩,⟨Z1203,Z4604,Z1203,Z1203⟩,⟨Z1960,Z5523,Z1960,Z1960⟩,⟨(R u124 Z2668 124),Z6252,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z560 u76 76),Z3758,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1370,(R (R Z4804 u8 8) u72 72),Z1370,Z1370⟩,⟨(R Z2187 u98 98),Z5678,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u128 Z2868 128),Z6462,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z3997 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z5879,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3028 124),Z6658,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,Z7309,(R u65 Z117 65)⟩,⟨Z1107,Z4422,Z1107,Z1107⟩,⟨Z1825,Z5312,Z1825,Z1825⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6124,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3578,Z7661,(R u1 Z415 1)⟩,⟨(R u84 Z1245 84),Z4668,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1996,(R Z5547 u56 56),Z1996,Z1996⟩,⟨Z2742,Z6288,Z2742,Z2742⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3799,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1407,(R (R Z4821 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2229,(R Z5731 u103 103),Z2229,Z2229⟩,⟨Z2889,Z6502,Z2889,Z2889⟩⟩,⟨⟨Z934,(R (R Z4024 u8 8) u72 72),Z934,Z934⟩,⟨(R u29 Z1556 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z5966,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6696,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3124 29) 45),Z6887,(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z4162,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1628 u64 64),Z5129,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2420 109),Z6010,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3385,Z7498,(R u65 Z232 65)⟩,⟨Z1147,Z4514,Z1147,Z1147⟩,⟨Z1861,Z5455,Z1861,Z1861⟩,⟨(R u49 Z2587 49),Z6180,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z502,Z3641,Z7799,Z502⟩,⟨Z1328,(R (R Z4756 u8 8) u72 72),Z1328,Z1328⟩,⟨(R Z2082 u72 72),Z5592,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2780,Z6388,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z712 80),Z3857,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z4844 u8 8) u72 72),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2269,(R Z5784 u56 56),Z2269,Z2269⟩,⟨(R Z2967 u60 60),Z6586,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3234 u64 64),Z7088,(R u1 Z38 1)⟩,⟨(R u84 Z1033 84),Z4248,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5189 u56 56),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u80 Z2479 80),Z6052,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z292,Z3488,Z7536,Z292⟩,⟨Z1186,Z4564,Z1186,Z1186⟩,⟨(R u109 Z1917 109),(R Z5482 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,Z6216,Z2628,Z2628⟩⟩,⟨⟨Z528,Z3708,Z528,Z528⟩,⟨Z1354,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1354,Z1354⟩,⟨(R u34 Z2151 34),Z5624,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2817,Z6432,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3885,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1493 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R Z5821 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2992,Z6620,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3304 128),Z7208,(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z4378,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z5259,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2512 113),Z6094,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3540,Z7570,(R Z325 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4620,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z1973 u98 98),Z5527,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u84 Z2673 84),Z6264,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z564,Z3763,Z564,Z564⟩,⟨Z1377,(R (R Z4808 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2198,(R Z5703 u56 56),Z2198,Z2198⟩,⟨Z2872,Z6470,Z2872,Z2872⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4006 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1510 29),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z5935,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3032 124),Z6666,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3331,Z7314,(R u65 Z127 65)⟩,⟨Z1114,Z4442,Z1114,Z1114⟩,⟨(R u34 Z1829 34),(R Z5423 u103 103),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2529 49),Z6136,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3594,Z7680,(R u65 Z440 65)⟩,⟨(R u29 Z1267 29),(R Z4680 u56 56),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2031,(R Z5555 u56 56),Z2031,Z2031⟩,⟨Z2754,Z6356,Z2754,Z2754⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3813,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,(R (R Z4826 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2236,(R Z5749 u56 56),Z2236,Z2236⟩,⟨(R u49 Z2907 49),Z6510,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4032 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1566 29),Z5064,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z5978,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3087 124),Z6771,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 (R u93 Z3150 93) 109),Z6951,(R u65 Z25 65)⟩,⟨(R u84 Z1021 84),Z4182,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5146,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z6018,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z255,Z3432,Z7505,Z255⟩,⟨Z1155,Z4534,Z1155,Z1155⟩,⟨(R Z1865 u98 98),Z5463,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2591 49),Z6188,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3649,Z7825,(R Z506 u76 76)⟩,⟨Z1336,(R (R Z4761 u8 8) u72 72),Z1336,Z1336⟩,⟨(R u45 Z2096 45),Z5597,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2784,Z6402,Z2784,Z2784⟩⟩,⟨⟨(R Z746 u16 16),Z3873,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z4849 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2276 124),(R Z5794 u103 103),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z2973 124),Z6594,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3263,Z7093,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u84 Z1037 84),Z4316,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5218 u56 56),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2491 49),Z6066,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3495,Z7541,(R Z296 u72 72)⟩,⟨Z1193,(R Z4576 u56 56),Z1193,Z1193⟩,⟨(R u34 Z1931 34),(R Z5504 u56 56),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6228,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z550,Z3722,Z550,Z550⟩,⟨Z1358,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1358,Z1358⟩,⟨(R u34 Z2156 34),Z5663,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2831,Z6440,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z3980 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),(R Z5837 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3012,Z6634,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 (R u124 Z3308 124) 128),Z7245,(R u1 Z99 1)⟩,⟨Z1091,Z4386,Z1091,Z1091⟩,⟨(R Z1817 u103 103),Z5284,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2516 113),Z6108,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3550,Z7598,(R (R Z348 u72 72) u103 103)⟩,⟨Z1229,(R (R Z4636 u56 56) u103 103),Z1229,Z1229⟩,⟨Z1978,Z5533,Z1978,Z1978⟩,⟨(R u49 Z2694 49),Z6272,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z573 12),Z3769,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1383,(R (R Z4813 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2209,Z5716,Z2209,Z2209⟩,⟨Z2876,Z6478,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4012 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1532 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z5946,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3041,Z6680,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z139,Z3339,Z7345,Z139⟩,⟨Z1128,(R Z4456 u56 56),Z1128,Z1128⟩,⟨(R u34 Z1833 34),Z5433,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2549 113),Z6146,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3614,Z7716,Z455⟩,⟨(R u93 Z1287 93),Z4692,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u56 56),(R Z5560 u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2764,Z6368,Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3821,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1416 12),(R (R Z4831 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2240,Z5755,Z2240,Z2240⟩,⟨(R u113 Z2928 113),Z6518,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z962,(R (R Z4042 u8 8) u72 72),Z962,Z962⟩,⟨(R u93 Z1580 93),Z5088,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z5986,Z2382,Z2382⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6831,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u124 Z3096 124) 128),Z6856,(R u1 Z4 1)⟩,⟨(R u84 Z971 84),Z4136,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1591 93),Z5106,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2393 45),Z6000,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3357,Z7390,(R (R Z189 u72 72) u76 76)⟩,⟨Z1139,Z4474,Z1139,Z1139⟩,⟨Z1838,(R Z5439 u56 56),Z1838,Z1838⟩,⟨(R Z2574 u98 98),Z6158,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u12 Z471 12),Z3619,Z7774,(R u12 Z471 12)⟩,⟨Z1307,(R Z4714 u56 56),Z1307,Z1307⟩,⟨Z2068,Z5576,Z2068,Z2068⟩,⟨Z2773,Z6374,Z2773,Z2773⟩⟩,⟨⟨(R Z694 u16 16),Z3843,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u84 Z1441 84),(R (R Z4837 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2247,(R Z5767 u103 103),Z2247,Z2247⟩,⟨Z2946,Z6572,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3182 u64 64),Z7039,(R u65 Z30 65)⟩,⟨(R u84 Z1026 84),Z4196,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u128 Z1650 128),Z5159,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6032,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3454,Z7515,(R Z270 u8 8)⟩,⟨Z1165,Z4550,Z1165,Z1165⟩,⟨Z1871,Z5472,Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6202,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3682,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1347,(R (R Z4767 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R Z5613 u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2802,Z6418,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z757 80),Z3878,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1486 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z5801,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2984 124),Z6604,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 (R u124 Z3296 124) 128),Z7181,(R u65 Z63 65)⟩,⟨Z1042,Z4336,Z1042,Z1042⟩,⟨(R Z1788 u33 33),(R Z5231 u56 56),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6078,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z314,Z3503,Z7547,Z314⟩,⟨Z1199,Z4597,Z1199,Z1199⟩,⟨Z1948,Z5519,Z1948,Z1948⟩,⟨(R u124 Z2662 124),Z6246,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z557,Z3739,Z557,Z557⟩,⟨Z1365,(R (R Z4801 u8 8) u72 72),Z1365,Z1365⟩,⟨(R Z2184 u98 98),Z5671,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2838 u103 103),Z6452,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z3993 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),(R Z5871 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3021 u60 60),Z6648,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3318,Z7285,(R u1 Z104 1)⟩,⟨Z1101,(R Z4408 u56 56),Z1101,Z1101⟩,⟨(R u34 Z1822 34),(R Z5299 u56 56),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2522,Z6118,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3572,Z7641,Z406⟩,⟨(R u84 Z1238 84),Z4656,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1989,(R Z5543 u103 103),Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z6282,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z581 12),Z3794,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1402,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1402,Z1402⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨(R u128 Z2883 128),Z6488,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z926,(R (R (R Z4018 u8 8) u72 72) u103 103),Z926,Z926⟩,⟨Z1553,(R (R Z4893 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z5960,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3080 124),Z6690,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3105,Z6866,(R (R u1 Z18 1) u33 33)⟩,⟨Z981,Z4148,Z981,Z981⟩,⟨(R u93 Z1595 93),Z5114,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2397 45),Z6004,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3375,Z7494,(R u65 Z221 65)⟩,⟨Z1144,Z4506,Z1144,Z1144⟩,⟨Z1852,Z5444,Z1852,Z1852⟩,⟨(R u49 Z2578 49),Z6170,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z491,Z3635,Z7789,Z491⟩,⟨Z1322,Z4732,Z1322,Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),Z5587,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2777,Z6382,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z709 80),Z3852,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u12 Z2255 12),Z5774,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2963,Z6580,Z2963,Z2963⟩⟩⟩,⟨⟨⟨Z35,Z3209,Z7084,Z35⟩,⟨(R u84 Z1030 84),(R Z4237 u56 56),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5174 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2476 80),Z6046,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z283,Z3462,Z7532,Z283⟩,⟨Z1180,(R Z4558 u103 103),Z1180,Z1180⟩,⟨(R Z1894 u33 33),(R Z5477 u56 56),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2616 113),Z6210,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3691,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1351,(R (R Z4773 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u34 Z2145 34),Z5619,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2807,Z6426,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z807 80),Z3882,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1490 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R Z5813 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2988 124),Z6612,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R u124 Z3301 124) 128),Z7204,(R u65 Z69 65)⟩,⟨Z1065,(R Z4356 u56 56),Z1065,Z1065⟩,⟨Z1800,Z5249,Z1800,Z1800⟩,⟨(R u113 Z2509 113),Z6088,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3524,Z7555,(R Z321 u8 8)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4606 u56 56),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1966,(R Z5524 u103 103),Z1966,Z1966⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6258,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z561 u76 76),Z3759,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1374,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1374,Z1374⟩,⟨(R Z2188 u98 98),Z5679,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2869,Z6464,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z3998 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z5890,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3029 124),Z6660,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,Z7311,(R u65 Z118 65)⟩,⟨Z1108,Z4426,Z1108,Z1108⟩,⟨Z1826,Z5418,Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z6126,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3585,Z7662,(R u1 Z420 1)⟩,⟨(R Z1251 u72 72),Z4670,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1998,(R Z5551 u103 103),Z1998,Z1998⟩,⟨Z2743,Z6350,Z2743,Z2743⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3800,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1408,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1408,Z1408⟩,⟨Z2230,Z5736,Z2230,Z2230⟩,⟨Z2893,Z6504,Z2893,Z2893⟩⟩,⟨⟨Z936,(R (R Z4025 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1557 29),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z5968,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6756,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 (R u29 Z3125 29) 45),Z6903,(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z4164,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5139,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),Z6012,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3388,Z7501,(R u65 Z233 65)⟩,⟨Z1148,Z4516,Z1148,Z1148⟩,⟨Z1862,(R Z5456 u103 103),Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6182,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z503,Z3642,Z7805,Z503⟩,⟨Z1330,(R (R Z4757 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨Z2781,Z6392,Z2781,Z2781⟩⟩,⟨⟨Z715,Z3861,Z715,Z715⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2270,(R Z5785 u56 56),Z2270,Z2270⟩,⟨(R Z2968 u60 60),Z6588,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z3235 u64 64),Z7089,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u84 Z1034 84),Z4250,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5208,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6054,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z293,Z3489,Z7537,Z293⟩,⟨Z1187,Z4568,Z1187,Z1187⟩,⟨(R Z1920 u103 103),(R (R Z5484 u56 56) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6218,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z529,Z3710,Z529,Z529⟩,⟨Z1355,(R (R Z4777 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2152,(R Z5648 u56 56),Z2152,Z2152⟩,⟨Z2820,Z6434,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3886,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R (R Z5824 u56 56) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z6624,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 Z3305 128),Z7209,(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z4381,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),(R Z5273 u56 56),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2513 113),Z6102,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z3545,Z7571,Z340⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4624 u103 103),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1974,(R Z5528 u56 56),Z1974,Z1974⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6266,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u12 Z567 12),Z3764,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1378,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1378,Z1378⟩,⟨Z2199,(R Z5709 u103 103),Z2199,Z2199⟩,⟨Z2873,Z6472,Z2873,Z2873⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4008 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1527 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z5938,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3033 124),Z6668,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3333,Z7318,(R u65 Z128 65)⟩,⟨Z1117,Z4446,Z1117,Z1117⟩,⟨(R u34 Z1830 34),Z5425,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6138,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3595,Z7697,(R u65 Z441 65)⟩,⟨Z1278,Z4686,Z1278,Z1278⟩,⟨Z2032,Z5557,Z2032,Z2032⟩,⟨(R Z2755 u56 56),Z6358,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3816,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,(R (R Z4827 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2237,Z5752,Z2237,Z2237⟩,⟨Z2916,Z6512,Z2916,Z2916⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4033 u8 8) u56 56) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1567 29),(R Z5069 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z5980,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3088 124),Z6798,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 (R u93 Z3151 93) 109),Z6952,(R u65 Z26 65)⟩,⟨(R u84 Z1022 84),Z4184,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u80 Z1640 80),Z5147,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2457 u16 16),Z6020,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z256,Z3434,Z7506,Z256⟩,⟨Z1158,(R Z4538 u56 56),Z1158,Z1158⟩,⟨(R Z1866 u98 98),Z5464,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2602 113),Z6190,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3651,Z7835,(R Z507 u76 76)⟩,⟨Z1341,(R (R Z4762 u8 8) u72 72),Z1341,Z1341⟩,⟨(R Z2107 u33 33),Z5598,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2785,Z6404,Z2785,Z2785⟩⟩,⟨⟨(R Z747 u16 16),Z3874,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z4850 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2279,(R Z5795 u103 103),Z2279,Z2279⟩,⟨(R u124 Z2975 124),Z6596,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u124 Z3291 124) 128),Z7110,(R u1 Z43 1)⟩,⟨(R u84 Z1038 84),Z4325,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1765,Z5222,Z1765,Z1765⟩,⟨(R u49 Z2492 49),Z6068,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3496,Z7542,(R Z297 u72 72)⟩,⟨Z1195,Z4584,Z1195,Z1195⟩,⟨(R u34 Z1936 34),Z5509,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6238,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z551,Z3733,Z551,Z551⟩,⟨Z1359,(R (R Z4782 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2159,Z5665,Z2159,Z2159⟩,⟨(R Z2834 u103 103),Z6442,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z3982 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1498 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),(R Z5848 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3016,Z6636,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 (R u124 Z3309 124) 128),Z7258,(R u1 Z100 1)⟩,⟨Z1095,Z4388,Z1095,Z1095⟩,⟨Z1818,(R (R Z5288 u56 56) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z6113,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3551,Z7599,(R (R Z349 u72 72) u103 103)⟩,⟨Z1231,(R Z4642 u103 103),Z1231,Z1231⟩,⟨Z1982,Z5537,Z1982,Z1982⟩,⟨(R u113 Z2708 113),Z6274,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z574 12),Z3771,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1394,(R (R Z4814 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2211,(R Z5717 u103 103),Z2211,Z2211⟩,⟨(R u128 Z2877 128),Z6480,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4013 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1533 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z5947,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3044,Z6681,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z141,Z3341,Z7346,Z141⟩,⟨Z1133,Z4462,Z1133,Z1133⟩,⟨(R u34 Z1834 34),Z5434,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2552 113),Z6148,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z459,Z3615,Z7725,Z459⟩,⟨(R u93 Z1292 93),(R Z4694 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5564 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2768,Z6369,Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3823,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1419 12),(R (R Z4832 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2241,(R Z5757 u56 56),Z2241,Z2241⟩,⟨(R u113 Z2933 113),Z6520,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4044 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1581 93),Z5089,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),Z5988,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3092 124),Z6848,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u124 Z3097 124) 128),Z6857,(R u1 Z5 1)⟩,⟨(R u84 Z972 84),Z4138,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1592 93),Z5108,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6001,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z194,Z3359,Z7490,Z194⟩,⟨Z1140,Z4476,Z1140,Z1140⟩,⟨Z1849,Z5441,Z1849,Z1849⟩,⟨Z2575,Z6160,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z472 12),Z3620,Z7776,(R u12 Z472 12)⟩,⟨Z1309,(R Z4716 u56 56),Z1309,Z1309⟩,⟨Z2073,(R Z5582 u56 56),Z2073,Z2073⟩,⟨Z2774,Z6376,Z2774,Z2774⟩⟩,⟨⟨(R Z695 u16 16),Z3845,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1443 124),(R (R Z4838 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u12 Z2249 12),(R Z5770 u56 56),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2952,Z6574,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3183,Z7054,(R u65 Z31 65)⟩,⟨(R u84 Z1027 84),Z4206,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5163,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 Z2469 128),Z6034,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z272,Z3456,Z7516,Z272⟩,⟨Z1167,Z4553,Z1167,Z1167⟩,⟨(R u45 Z1873 45),(R Z5473 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),Z6204,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z512,Z3684,Z512,Z512⟩,⟨Z1348,(R (R Z4769 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2133,Z5615,Z2133,Z2133⟩,⟨Z2803,Z6420,Z2803,Z2803⟩⟩,⟨⟨(R u80 Z758 80),Z3879,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z5805,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2985 124),Z6606,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 (R u124 Z3297 124) 128),Z7185,(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R Z4338 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1789 u33 33),Z5233,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2506 113),Z6080,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z315,Z3505,Z7552,Z315⟩,⟨Z1200,Z4600,Z1200,Z1200⟩,⟨Z1953,Z5521,Z1953,Z1953⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6248,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z558,Z3741,Z558,Z558⟩,⟨Z1368,(R (R Z4802 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2185,Z5674,Z2185,Z2185⟩,⟨(R Z2839 u103 103),Z6458,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3994 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z4875 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z5874,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3023 u60 60),Z6654,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3319,Z7307,(R u65 Z115 65)⟩,⟨Z1105,Z4414,Z1105,Z1105⟩,⟨Z1823,(R Z5308 u56 56),Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z6120,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3574,Z7652,(R u1 Z408 1)⟩,⟨(R u84 Z1240 84),(R Z4660 u56 56),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1990,Z5544,Z1990,Z1990⟩,⟨Z2731,Z6284,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z585 12),Z3795,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1403,(R (R Z4819 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2224,(R (R Z5728 u56 56) u103 103),Z2224,Z2224⟩,⟨(R u128 Z2884 128),Z6498,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z927,(R (R (R Z4020 u8 8) u72 72) u103 103),Z927,Z927⟩,⟨(R u29 Z1554 29),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z5962,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3081 124),Z6692,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3115 29) 45),Z6867,(R u65 Z19 65)⟩,⟨Z988,Z4152,Z988,Z988⟩,⟨Z1606,Z5118,Z1606,Z1606⟩,⟨(R u45 Z2398 45),Z6006,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3382,Z7495,(R u65 Z226 65)⟩,⟨Z1145,Z4510,Z1145,Z1145⟩,⟨Z1853,Z5445,Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z6172,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z492,Z3637,Z7797,Z492⟩,⟨Z1323,(R (R Z4753 u8 8) u72 72),Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),Z5588,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2778,Z6384,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z710 80),Z3854,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u84 Z1450 84),(R (R Z4842 u8 8) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u12 Z2257 12),Z5777,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2964,Z6582,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,Z7086,(R u1 Z36 1)⟩,⟨(R u84 Z1031 84),(R Z4238 u56 56),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5176,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6048,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z290,Z3463,Z7533,Z290⟩,⟨Z1181,(R Z4560 u103 103),Z1181,Z1181⟩,⟨(R u109 Z1905 109),Z5479,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6212,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3703,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1352,(R (R Z4774 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u34 Z2147 34),(R Z5621 u56 56),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R Z2809 u56 56),Z6428,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u80 Z813 80),Z3883,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5816,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2989,Z6614,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u128 (R u124 Z3302 124) 128),Z7206,(R Z87 u98 98)⟩,⟨(R u93 Z1070 93),Z4362,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1801,(R Z5254 u56 56),Z1801,Z1801⟩,⟨(R u113 Z2510 113),Z6090,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3527,Z7559,(R Z322 u8 8)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4608 u56 56),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z1971 u98 98),Z5525,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u124 Z2671 124),Z6260,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z562 u76 76),Z3760,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1375,(R (R Z4806 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2189,(R Z5694 u56 56),Z2189,Z2189⟩,⟨Z2870,Z6466,Z2870,Z2870⟩⟩,⟨⟨Z883,(R (R Z4000 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1508 29),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z5899,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3030 124),Z6662,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3327,Z7312,(R u65 Z125 65)⟩,⟨Z1111,Z4433,Z1111,Z1111⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6128,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z429,Z3589,Z7663,Z429⟩,⟨Z1254,Z4672,Z1254,Z1254⟩,⟨Z2001,Z5552,Z2001,Z2001⟩,⟨Z2751,Z6352,Z2751,Z2751⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3810,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1409,(R (R Z4824 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2233,Z5737,Z2233,Z2233⟩,⟨(R u49 Z2895 49),Z6506,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z953,(R (R Z4026 u8 8) u72 72),Z953,Z953⟩,⟨(R u29 Z1564 29),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z5974,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6766,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 (R u93 Z3141 93) 109),Z6946,(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),(R Z4174 u56 56),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5140 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2424 109),Z6014,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z244,Z3410,Z7503,Z244⟩,⟨Z1149,Z4526,Z1149,Z1149⟩,⟨Z1863,Z5457,Z1863,Z1863⟩,⟨(R u49 Z2589 49),Z6184,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z504,Z3644,Z7806,Z504⟩,⟨Z1332,(R (R Z4758 u8 8) u72 72),Z1332,Z1332⟩,⟨(R u45 Z2084 45),(R Z5594 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z6394,Z2782,Z2782⟩⟩,⟨⟨Z722,Z3866,Z722,Z722⟩,⟨(R u29 Z1468 29),(R (R Z4847 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2271 124),Z5788,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z2970 u60 60),Z6590,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3242 128),Z7090,(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),Z4313,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5213,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6056,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3491,Z7539,(R Z294 u72 72)⟩,⟨Z1190,Z4572,Z1190,Z1190⟩,⟨Z1924,(R Z5486 u103 103),Z1924,Z1924⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6224,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z531,Z3716,Z531,Z531⟩,⟨Z1356,(R (R Z4778 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u34 Z2153 34),Z5653,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2822,Z6436,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z3894 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1495 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R (R Z5833 u56 56) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,Z6630,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3306 128),Z7213,(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4382,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),Z5279,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2514 113),Z6104,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3546,Z7581,Z343⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4628 u103 103),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R Z1975 u98 98),Z5530,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2681,Z6268,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z568 12),Z3765,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1380,(R (R Z4811 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2204,Z5711,Z2204,Z2204⟩,⟨(R u128 Z2874 128),Z6474,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z908,(R (R Z4009 u8 8) u72 72),Z908,Z908⟩,⟨(R u93 Z1528 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z5939,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3034 124),Z6674,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3335,Z7323,(R u65 Z129 65)⟩,⟨Z1119,Z4450,Z1119,Z1119⟩,⟨(R u34 Z1831 34),Z5429,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2531 49),Z6142,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3596,Z7698,(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),Z4688,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,Z5558,Z2035,Z2035⟩,⟨(R Z2757 u56 56),Z6360,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3818,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1413,(R (R Z4828 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2238,(R Z5753 u103 103),Z2238,Z2238⟩,⟨(R u113 Z2921 113),Z6514,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4034 u8 8) u56 56) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1568 29),Z5071,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),Z5982,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6809,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,Z6953,(R u65 Z27 65)⟩,⟨(R u84 Z1023 84),Z4186,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5148,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6022,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3437,Z7510,Z267⟩,⟨Z1160,(R Z4540 u56 56),Z1160,Z1160⟩,⟨(R Z1867 u98 98),(R Z5465 u103 103),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2603 113),Z6192,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3665,Z7844,(R Z508 u76 76)⟩,⟨Z1342,(R (R Z4763 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z5599,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,Z6408,Z2786,Z2786⟩⟩,⟨⟨(R Z748 u16 16),Z3875,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2282 124),Z5796,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z2976 124),Z6601,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u128 Z3292 128),Z7145,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u84 Z1039 84),Z4328,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1770,Z5223,Z1770,Z1770⟩,⟨(R u49 Z2494 49),Z6070,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z298,Z3498,Z7543,Z298⟩,⟨Z1196,Z4588,Z1196,Z1196⟩,⟨(R u34 Z1937 34),Z5512,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6240,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z554,Z3735,Z554,Z554⟩,⟨Z1360,(R (R Z4783 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2178,Z5667,Z2178,Z2178⟩,⟨Z2835,Z6444,Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z3984 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R Z5849 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3017,Z6638,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3310 128),Z7265,(R u1 Z101 1)⟩,⟨Z1096,(R Z4392 u103 103),Z1096,Z1096⟩,⟨(R u34 Z1819 34),(R Z5290 u103 103),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2518 113),Z6114,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3561,Z7605,(R (R Z350 u72 72) u103 103)⟩,⟨(R u84 Z1232 84),(R Z4648 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1983,(R Z5538 u56 56),Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z6276,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z575 12),Z3773,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1395,(R (R Z4815 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2212,Z5718,Z2212,Z2212⟩,⟨Z2878,Z6482,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4014 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1534 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z5954,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3045,Z6682,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3351,Z7363,(R (R Z164 u8 8) u20 20)⟩,⟨Z1134,Z4464,Z1134,Z1134⟩,⟨Z1835,(R Z5435 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z6150,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3616,Z7769,(R u12 Z460 12)⟩,⟨(R u93 Z1293 93),(R Z4696 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5565 u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2769,Z6370,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3830,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1425 12),(R (R Z4833 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2242,(R Z5762 u103 103),Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z6524,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4046 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1582 93),Z5091,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2384 45),Z5994,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u124 Z3093 124),Z6849,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3098 124),Z6863,(R u1 Z6 1)⟩,⟨Z979,Z4142,Z979,Z979⟩,⟨(R u93 Z1593 93),(R Z5111 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z6002,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3366,Z7492,(R u1 Z195 1)⟩,⟨Z1142,Z4494,Z1142,Z1142⟩,⟨Z1850,Z5442,Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6162,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3632,Z7779,(R u12 Z475 12)⟩,⟨Z1316,(R Z4718 u56 56),Z1316,Z1316⟩,⟨(R Z2077 u103 103),(R Z5583 u56 56),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2775,Z6378,Z2775,Z2775⟩⟩,⟨⟨Z696,Z3847,Z696,Z696⟩,⟨(R u84 Z1444 84),(R (R Z4839 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u12 Z2251 12),Z5772,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2953,Z6576,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3195 128),Z7082,(R u65 Z32 65)⟩,⟨(R u84 Z1028 84),Z4210,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5164,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u80 Z2470 80),Z6038,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z281,Z3458,Z7520,Z281⟩,⟨Z1172,Z4554,Z1172,Z1172⟩,⟨(R u45 Z1885 45),Z5474,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2614 113),Z6206,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3689,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1349,(R (R Z4770 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2136,Z5616,Z2136,Z2136⟩,⟨Z2804,Z6422,Z2804,Z2804⟩⟩,⟨⟨Z776,Z3880,Z776,Z776⟩,⟨(R u93 Z1488 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z5806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2986 124),Z6608,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3299 128),Z7202,(R u65 Z66 65)⟩,⟨(R u29 Z1051 29),(R Z4340 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1791 u33 33),Z5238,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2507 113),Z6082,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z316,Z3506,Z7553,Z316⟩,⟨Z1201,Z4602,Z1201,Z1201⟩,⟨Z1954,Z5522,Z1954,Z1954⟩,⟨(R u84 Z2664 84),Z6250,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z559 u76 76),Z3756,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1369,(R (R Z4803 u8 8) u72 72),Z1369,Z1369⟩,⟨(R Z2186 u98 98),(R Z5676 u56 56),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2867,Z6460,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z3996 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z5875,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3026 124),Z6656,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3320,Z7308,(R u65 Z116 65)⟩,⟨Z1106,Z4418,Z1106,Z1106⟩,⟨Z1824,(R Z5309 u56 56),Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6122,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3575,Z7660,(R u1 Z414 1)⟩,⟨Z1242,Z4666,Z1242,Z1242⟩,⟨Z1995,Z5545,Z1995,Z1995⟩,⟨Z2734,Z6286,Z2734,Z2734⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3797,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1406,(R (R Z4820 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2225,(R Z5730 u103 103),Z2225,Z2225⟩,⟨(R u128 Z2886 128),Z6500,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z929,(R (R Z4022 u8 8) u72 72),Z929,Z929⟩,⟨(R u29 Z1555 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z5964,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3082 124),Z6694,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3121 29) 45),Z6876,(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),Z4154,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1627 u16 16),Z5128,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2409 109),Z6008,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3384,Z7497,(R u65 Z227 65)⟩,⟨Z1146,Z4512,Z1146,Z1146⟩,⟨Z1854,(R Z5450 u56 56),Z1854,Z1854⟩,⟨(R u49 Z2586 49),Z6178,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z495,Z3639,Z7798,Z495⟩,⟨Z1327,(R (R Z4754 u8 8) u72 72),Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),Z5589,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2779,Z6386,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z711 80),Z3855,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u124 Z1452 124),(R (R Z4843 u8 8) u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u12 Z2260 12),Z5778,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2965,Z6584,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3232 u64 64),Z7087,(R u1 Z37 1)⟩,⟨(R u84 Z1032 84),Z4246,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u34 Z1723 34),(R Z5188 u56 56),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u128 Z2478 128),Z6050,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z291,Z3465,Z7535,Z291⟩,⟨Z1184,Z4562,Z1184,Z1184⟩,⟨(R u109 Z1906 109),Z5480,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z6214,Z2626,Z2626⟩⟩,⟨⟨Z524,Z3704,Z524,Z524⟩,⟨Z1353,(R (R Z4775 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u34 Z2150 34),Z5623,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R Z2810 u56 56),Z6430,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u80 Z819 80),Z3884,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1492 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),(R (R Z5819 u56 56) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z6616,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z88,(R u128 (R u124 Z3303 124) 128),Z7207,Z88⟩,⟨(R u93 Z1076 93),Z4374,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1811,Z5256,Z1811,Z1811⟩,⟨(R u113 Z2511 113),Z6092,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3531,Z7567,(R Z323 u8 8)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4618,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R Z1972 u98 98),Z5526,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6262,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z563 u76 76),Z3762,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1376,(R (R Z4807 u8 8) u72 72),Z1376,Z1376⟩,⟨Z2197,Z5701,Z2197,Z2197⟩,⟨(R u128 Z2871 128),Z6468,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4002 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1509 29),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z5930,Z2329,Z2329⟩,⟨(R u124 Z3031 124),Z6664,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,Z7313,(R u65 Z126 65)⟩,⟨Z1112,(R Z4437 u103 103),Z1112,Z1112⟩,⟨Z1828,Z5422,Z1828,Z1828⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6134,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3591,Z7669,(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z4674,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z5553,Z2030,Z2030⟩,⟨Z2752,Z6354,Z2752,Z2752⟩⟩,⟨⟨Z618,Z3811,Z618,Z618⟩,⟨Z1410,(R (R Z4825 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2235,Z5742,Z2235,Z2235⟩,⟨(R u49 Z2902 49),Z6508,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z954,(R (R Z4030 u8 8) u72 72),Z954,Z954⟩,⟨(R u29 Z1565 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z5976,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3086 124),Z6770,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 (R u93 Z3147 93) 109),Z6950,(R u65 Z24 65)⟩,⟨(R u84 Z1020 84),(R Z4176 u56 56),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5141,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2435,Z6016,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3427,Z7504,Z247⟩,⟨Z1154,Z4530,Z1154,Z1154⟩,⟨Z1864,Z5462,Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6186,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z505,Z3645,Z7810,Z505⟩,⟨Z1335,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1335,Z1335⟩,⟨(R u45 Z2095 45),Z5596,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2783,Z6396,Z2783,Z2783⟩⟩,⟨⟨Z724,Z3868,Z724,Z724⟩,⟨(R u29 Z1469 29),(R (R Z4848 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2274 124),(R (R Z5792 u56 56) u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2971,Z6592,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3245 128),Z7091,(R u1 Z41 1)⟩,⟨(R u84 Z1036 84),Z4314,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5216,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2490 49),Z6058,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3493,Z7540,(R Z295 u72 72)⟩,⟨Z1192,(R Z4573 u56 56),Z1192,Z1192⟩,⟨(R u34 Z1925 34),Z5492,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6226,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z538,Z3719,Z538,Z538⟩,⟨Z1357,(R (R Z4779 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u34 Z2154 34),Z5654,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2828,Z6438,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z3978 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1496 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),(R (R Z5834 u56 56) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3011,Z6632,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 (R u124 Z3307 124) 128),Z7240,(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),Z4384,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1815,Z5283,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6106,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3547,Z7582,(R Z347 u72 72)⟩,⟨(R u84 Z1228 84),(R Z4632 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1976 u98 98),Z5531,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u49 Z2682 49),Z6270,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z569 12),Z3767,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1381,(R (R Z4812 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2206,(R Z5713 u56 56),Z2206,Z2206⟩,⟨(R u128 Z2875 128),Z6476,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4010 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1531 93),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z5942,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3035 124),Z6678,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3337,Z7325,(R u65 Z130 65)⟩,⟨Z1124,(R Z4454 u56 56),Z1124,Z1124⟩,⟨(R u34 Z1832 34),Z5430,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6144,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3613,Z7705,(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z4690,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z5559 u103 103),Z2041,Z2041⟩,⟨Z2763,Z6366,Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3820,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1414,Z1414⟩,⟨Z2239,Z5754,Z2239,Z2239⟩,⟨(R u113 Z2927 113),Z6516,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1569 29),Z5072,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2381,Z5984,Z2381,Z2381⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6821,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3179 u64 64),Z7009,(R u65 Z28 65)⟩,⟨(R u84 Z1024 84),Z4188,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5150,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6024,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z268 u8 8),Z3451,Z7513,(R Z268 u8 8)⟩,⟨Z1161,Z4546,Z1161,Z1161⟩,⟨(R Z1868 u98 98),Z5466,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2604 113),Z6198,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3675,Z7846,(R Z509 u76 76)⟩,⟨Z1343,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z5608,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z6414,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z755 80),Z3876,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1484 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2285 124),(R Z5798 u56 56),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z2978,Z6602,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u128 Z3294 128),Z7165,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u84 Z1040 84),Z4333,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1773,(R Z5227 u103 103),Z1773,Z1773⟩,⟨(R u49 Z2496 49),Z6074,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3500,Z7544,(R Z299 u72 72)⟩,⟨Z1197,(R Z4592 u103 103),Z1197,Z1197⟩,⟨Z1940,Z5514,Z1940,Z1940⟩,⟨Z2660,Z6242,Z2660,Z2660⟩⟩,⟨⟨Z555,Z3737,Z555,Z555⟩,⟨Z1362,(R (R Z4799 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2181,(R Z5668 u56 56),Z2181,Z2181⟩,⟨(R Z2836 u103 103),Z6449,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z3990 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z4871 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5852,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3018,Z6640,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 Z3314 128),Z7266,(R u1 Z102 1)⟩,⟨Z1098,Z4396,Z1098,Z1098⟩,⟨(R u34 Z1820 34),(R Z5294 u56 56),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2519 113),Z6115,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3564,Z7614,(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1234 84),Z4652,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1984,Z5541,Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z6278,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z579 12),Z3774,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1396,(R (R Z4816 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2217,(R Z5721 u56 56),Z2217,Z2217⟩,⟨(R u128 Z2880 128),Z6484,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4016 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1535 93),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z5956,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3051,Z6683,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3352,Z7370,(R u84 Z177 84)⟩,⟨Z1135,Z4466,Z1135,Z1135⟩,⟨Z1836,Z5436,Z1836,Z1836⟩,⟨(R u113 Z2555 113),Z6154,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z465,Z3617,Z7770,Z465⟩,⟨(R u93 Z1299 93),Z4702,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5568 u56 56),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2770,Z6371,Z2770,Z2770⟩⟩,⟨⟨Z671,Z3837,Z671,Z671⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R (R Z4834 u8 8) u56 56) u72 72),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2243,(R (R Z5764 u56 56) u103 103),Z2243,Z2243⟩,⟨(R u113 Z2939 113),Z6528,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4048 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1583 93),Z5093,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z5996,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3094 124),Z6850,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40988 ok40988)
