import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s34108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 123155906297886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 1008906378532208694) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 1071971070926241872) (lf 15906709733) (lf 15906709733))) (node (node (lf 145136138895364) (lf 3260777) (lf 145136138895364) (lf 145136138895364)) (node (lf 7449468943) (lf 138551351017536) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580940) (lf 1130538755527983112) (lf 184724396580940) (lf 184724396580940)) (node (lf 139104127393965) (lf 9002947946860493013028) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14026907785) (lf 1597518) (lf 14026907785) (lf 14026907785)) (node (lf 34638441930775) (lf 963856087936253980) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116164807) (lf 1130517865612050452) (lf 135804116164807) (lf 135804116164807)) (lf 8523800631)) (node (node (lf 1286299) (lf 95668451000366) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 117659019165774) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1130533259983028262) (lf 14832738461) (lf 14832738461)) (lf 3187075))) (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 95669054717996) (lf 128104447402149) (lf 128104447402149)) (node (lf 972891882211819656) (lf 117661166649422) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7986798631) (lf 1071984265065775208) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 167130062766124) (lf 14362001486) (lf 167130062766124) (lf 167130062766124)) (node (lf 14430150867) (lf 1130512367516958732) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 9076861048134287851600) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465171) (lf 878288799225069596) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 7822194193255813709854) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764553) (lf 137998776172566) (lf 119311441764553) (lf 119311441764553)) (lf 9372058511608756486326)) (node (node (lf 10671546511) (lf 112163609403468) (lf 10671546511) (lf 10671546511)) (node (lf 12684992669) (lf 864785691690139692) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1062950677531951160) (lf 14967038111) (lf 14967038111)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 129752774959212) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 1108016360619688046) (lf 15638257833) (lf 15638257833))) (node (node (lf 10537246853) (lf 10469531676) (lf 10537246853) (lf 10537246853)) (node (lf 31339638579237) (lf 6420178592157042720796) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 1130485979371716622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679219)) (node (node (lf 954862087519248530) (lf 954870333990141982) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543157) (lf 9298077834343338311710) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130504672546062372) (lf 1810643) (lf 1810643)) (lf 2072827)) (node (node (lf 303139) (lf 117653516173379) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 8265096202707324796972) (lf 12819292319) (lf 12819292319)) (node (lf 1843409) (lf 138003205521476) (lf 1843409) (lf 1843409)) (lf 3277079))) (node (node (node (lf 2617434119) (lf 3539291) (lf 2617434119) (lf 2617434119)) (node (lf 95119232770189) (lf 139650057355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784583) (lf 137997836648456) (lf 52232238784583) (lf 52232238784583)) (node (lf 59930564993069) (lf 7674584206371291693076) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961593105863866925062) (lf 13087703092) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 1130533258372415502) (lf 65426915254295) (lf 65426915254295)) (lf 139104664576181)) (node (node (lf 100615985488019) (lf 878297596391964716) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 1144013272673927220) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1098968479434702884) (lf 6510321741) (lf 6510321741)) (lf 14093884496544365527102)) (node (node (lf 125906229469349) (lf 116558702215196) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 1144009971320078382) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1062958374113345606) (lf 1892515) (lf 1892515)) (lf 3162407)))) (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 100616656707719) (lf 11678318638) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 954868679756595264) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1044953871208480856) (lf 15906676901) (lf 15906676901))) (node (node (lf 17716813828) (lf 3244397) (lf 17716813828) (lf 17716813828)) (node (lf 91277957943849737030778894) (lf 14228717652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206733) (lf 1130484879725854732) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324271) (lf 9076861025044543668262) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 14362001443) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 9298122869240100470812) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 1130533258775068692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310421719)) (node (node (lf 1286173) (lf 918841538447507508) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 1135023665605214292) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 1130537658029604902) (lf 6510338127) (lf 6510338127)) (lf 3260675))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 13423181868) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045320) (lf 1135024767264325718) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638257863) (lf 1108013062084804712) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 3416479) (lf 24740957888523) (lf 24740957888523)) (node (lf 20401618988) (lf 117661971955796) (lf 20401618988) (lf 20401618988)) (node (lf 14430134419) (lf 1130522263121756172) (lf 14430134419) (lf 14430134419)) (node (lf 1958125) (lf 9076897092324469669996) (lf 1958125) (lf 1958125))) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 6641611579735509680158) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866687700) (lf 1130517865746268182) (lf 123159866687700) (lf 123159866687700)) (lf 7986815065)) (node (node (lf 105014031999119) (lf 117661167280214) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 1008916279237279788) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 1098979474550980664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 123156980039726) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 1130481580922486792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638012073) (lf 9076861008551869251592) (lf 15638012073) (lf 15638012073))) (node (node (lf 13758603405) (lf 1376291) (lf 13758603405) (lf 13758603405)) (node (lf 64325255864357) (lf 9371657643955939688476) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 1130494775464869902) (lf 121510599237781) (lf 121510599237781)) (lf 16443662547)) (node (node (lf 1237015) (lf 95668787241006) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 9372080983420424912926) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 1130512369127571492) (lf 1827027) (lf 1827027)) (lf 2072701)) (node (node (lf 1351843) (lf 1135024766928781398) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 9371756733043346669614) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 138004547862596) (lf 827459) (lf 827459)) (lf 3490077))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 12214452278) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 1130517864806744072) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484331) (lf 6789140491931134230550) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222795) (lf 12885426211) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460773) (lf 9371729701549977747484) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641372183) (lf 1130537656418992142) (lf 52232641372183) (lf 52232641372183)) (lf 139104664330421)) (node (node (lf 118208171532423) (lf 109964250415148) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 1135012670488936512) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1130504672680280102) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054)) (node (node (lf 125905692565637) (lf 139648446742556) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412128261) (lf 8264961099116549947444) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 1098987171132375110) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 127005338427527) (lf 1638568) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455614601) (lf 7896161332227578953792) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 1071975468972752984) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004101) (lf 3285391) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 17047289982) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843409) (lf 1130493675819008012) (lf 1843409) (lf 1843409)) (node (lf 13503584176538450182190) (lf 1098992666072973380) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (node (lf 93694038668630720082395158) (lf 109962438361118) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 1130537656821645332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204310323383)) (node (node (lf 85837127663780156267462668) (lf 1135014320695902262) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 1144052855092527228) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 138001057873976) (lf 8523604055) (lf 8523604055)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 117659287601196) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772262603) (lf 1135024762163740750) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1099008061853302892) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997285959254020) (lf 3359103) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 1130533258238197772) (lf 64327135158293) (lf 64327135158293)) (lf 1958097)) (node (node (lf 117108525670547) (lf 1144021518205829148) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 7527091324072197799966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1062934734277804054) (lf 778333) (lf 778333)) (lf 7852597305)) (node (node (lf 15100797085) (lf 112155421147203) (lf 15100797085) (lf 15100797085)) (node (lf 4228309023) (lf 8265060173910305767468) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 108856349327387) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3408215) (lf 1105927) (lf 1105927)) (node (lf 3020251149) (lf 105565196386356) (lf 3020251149) (lf 3020251149)) (node (lf 1062970472298815690) (lf 1130485978969063432) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040960235) (lf 7674512145478718750734) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 11543085091) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 963862689703706652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990910679573217428) (lf 891797947900542990) (lf 990910679573217428) (lf 990910679573217428)) (lf 8389566579)) (node (node (lf 30238650327047) (lf 13423149219) (lf 30238650327047) (lf 30238650327047)) (node (lf 516157) (lf 94569274916908) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130517866685792292) (lf 1728715) (lf 1728715)) (lf 16980549869)) (node (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 918844286823923758) (lf 1581247) (lf 1581247)) (node (lf 843811) (lf 138005084799044) (lf 843811) (lf 843811)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 138550679928886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 1130531058946473992) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484325) (lf 7674593222366639472676) (lf 16980484325) (lf 16980484325))) (node (node (lf 783713206178758790) (lf 1638563) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 9297978754052024352796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 1130493676355878932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1135041812513849524)) (node (node (lf 963857191810515078) (lf 107213927071788) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056383) (lf 117661167321174) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 1130512369261789222) (lf 8389369885) (lf 8389369885)) (lf 2089185)) (node (node (lf 8412526037914533249156) (lf 98966650126366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910645915652) (lf 9371810779537410097204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 972891874627551259) (lf 7047258181) (lf 7047258181)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 14362673238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 9371909865326282195008) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986864231) (lf 1108004265991782488) (lf 7986864231) (lf 7986864231))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 123158993305676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933395) (lf 1130504670935449612) (lf 5704933395) (lf 5704933395)) (node (lf 17114718443) (lf 9076861042636729712710) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 7084324430306089467934) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 1130493676490096662) (lf 5973401685) (lf 5973401685)) (lf 1144050111280365750)) (node (node (lf 1302559) (lf 107215269249088) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 9371729710346070769708) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 1130517868027969592) (lf 8523603999) (lf 8523603999)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3408207) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962452104) (lf 98967723868206) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551710789) (lf 9371954913417183887446) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 1108015258960576620) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 139653010145376) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1130537656284774412) (lf 64327403610133) (lf 64327403610133)) (lf 1908945)) (node (node (lf 117110136348821) (lf 878307491057238046) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 109961766617118) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 1130537656955863062) (lf 778315) (lf 778315)) (lf 1693418338862694456)) (node (node (lf 1581213) (lf 1135019269370642508) (lf 1581213) (lf 1581213)) (node (lf 8523341855) (lf 963864884029276204) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 138002668585028) (lf 1843421) (lf 1843421)) (lf 3293461))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 4094009357) (lf 116560312827956) (lf 4094009357) (lf 4094009357)) (node (lf 1062970472097464460) (lf 1130494775062216712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444023324234301610) (lf 7969885230639977381902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603750407) (lf 11677491246) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025331) (lf 7527046286976412385308) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269854716052) (lf 1130522263255973902) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 8389566517)) (node (node (lf 10256777031044682629126) (lf 116561320149076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516123) (lf 1135002774884286510) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 1062939682415673380) (lf 1663131) (lf 1663131)) (lf 2089087)) (node (node (lf 99517413531813) (lf 105563585773596) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 918829986730311726) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 936857584546742342) (lf 1990885) (lf 1990885)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 7449468971) (lf 12885540928) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 1130534357481406472) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 7969930278730879074340) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171593) (lf 13690830915) (lf 1171593) (lf 1171593)) (node (lf 9002857885867424645268) (lf 918844285615964188) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 85222083821588) (lf 122610110881943) (lf 122610110881943)) (lf 2023543)) (node (node (lf 7896026205551422750854) (lf 109962841055278) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 954875282463555660) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1130522264866586662) (lf 14832804045) (lf 14832804045)) (lf 2072769)) (node (node (lf 10846928735012479320070) (lf 112160789856286) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664488512300269574) (lf 9371954894725486215220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315693605) (lf 1044949473161969744) (lf 7315693605) (lf 7315693605)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 138549069316126) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575462789314) (lf 1144014369366589494) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 1130534362313244752) (lf 16443580645) (lf 16443580645))) (node (node (lf 145136138895364) (lf 3309929) (lf 145136138895364) (lf 145136138895364)) (node (lf 61026049810471) (lf 139650862661696) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085556937) (lf 698136016963354636) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 9076734923155465437220) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1712269) (lf 14227767331) (lf 1712269) (lf 1712269)) (node (lf 31339772698647) (lf 1144000075715428380) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 1044920335634071572) (lf 135804116164759) (lf 135804116164759)) (lf 7986667575)) (node (node (lf 1302683) (lf 107214061289518) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 123156577386574) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 1071947981182058534) (lf 16980353181) (lf 16980353181)) (lf 3195139))) (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 98967589650476) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044949476249747592) (lf 139651399532622) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 6912794663) (lf 1130534363923857512) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 20401471532) (lf 15033172046) (lf 20401471532) (lf 20401471532)) (node (lf 16309199059) (lf 936833944040112140) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 9076861052532334362712) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 107213659275292) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 7895981169550786134046) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 891797948437413910) (lf 123709622509769) (lf 123709622509769)) (lf 7986913385)) (node (node (lf 14966579351) (lf 13423108174) (lf 14966579351) (lf 14966579351)) (node (lf 16980091053) (lf 9298023798844391161900) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 1130533261190987832) (lf 17114587295) (lf 17114587295)) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3162451) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 11677581358) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 698134917183275016) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 1130538762373087342) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11610988677) (lf 13087506460) (lf 11610988677) (lf 11610988677)) (node (lf 31339638579221) (lf 7526983236581629083676) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 738675560569667598) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986896979)) (node (node (lf 954862087049461892) (lf 1135014319085289502) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 9371864810638310735902) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 90170355908644) (lf 1810635) (lf 1810635)) (lf 2089211)) (node (node (lf 319523) (lf 117660831105102) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 9371900847131911159852) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 127553751547972) (lf 843877) (lf 843877)) (lf 3375389))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 103915460010125) (lf 105565330604086) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806791) (lf 891797947497889800) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792429645) (lf 7674737328758622568468) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9961593105864873598986) (lf 12214255651) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702591025317) (lf 6641611578635998052380) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 1071941932995690510) (lf 65426781003847) (lf 65426781003847)) (lf 134706483601589)) (node (node (lf 118208171532435) (lf 878307491996762156) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 109963377967158) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1130537657895387172) (lf 8389402717) (lf 8389402717)) (lf 115457101795695841518534718)) (node (node (lf 125905424130181) (lf 117658213859356) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 8265096203806836424750) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1130533262130511942) (lf 1990891) (lf 1990891)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3506491) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 12080971828) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 963875879145553984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 1130531064315183192) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520455) (lf 3309933) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 14362935382) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712333) (lf 698140415009931276) (lf 1712333) (lf 1712333)) (node (lf 69826438291535) (lf 7969930289725995352120) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 9371954881531346681884) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 1071941933398343700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310421687)) (node (node (lf 51129237020685) (lf 878307492667850806) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094074925) (lf 1008923975550238806) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1107976778201088038) (lf 8523620447) (lf 8523620447)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 112161729380396) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 963886874261880910) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3441021) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1044920335097200652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16040960209)) (node (node (lf 10182836931262867980292) (lf 878307490923020316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311374647496) (lf 1130522263792844822) (lf 119311374647496) (lf 119311374647496)) (lf 7986815033)) (node (node (lf 8191210140077751713934) (lf 138551888470140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 1135017068803883052) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1130537659237564472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 138550143057966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 698139315229851656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 6789077436038792790028) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758734477) (lf 1376419) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864341) (lf 810740302372831260) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 1130504671069667342) (lf 134704738771093) (lf 134704738771093)) (lf 16577880275)) (node (node (lf 30238650327059) (lf 98967321215011) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717040857256) (lf 783720904437121068) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827019) (lf 936838887815544859) (lf 1827019) (lf 1827019)) (lf 14020088513050675347516)) (node (node (lf 1368227) (lf 1144031966183538774) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 900819992709611566) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 130852286480452) (lf 827427) (lf 827427)) (lf 3522845))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 116560447045686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 43435743043599) (lf 972862740790706184) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726093) (lf 7674584207470803320854) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671480967) (lf 12885450816) (lf 10671480967) (lf 10671480967)) (node (lf 134702859460757) (lf 810733700068573212) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 1107970730014720014) (lf 65426780905495) (lf 65426780905495)) (lf 134705544077493)) (node (node (lf 118209782210711) (lf 918828892922937388) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 112163609182284) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 91269867536422) (lf 6241820701) (lf 6241820701)) (lf 2089213)) (node (node (lf 6641602578041397330052) (lf 11275583518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940565911115702338) (lf 9297978767246163886132) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1876069) (lf 1130537660177088582) (lf 1876069) (lf 1876069)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 13691584588) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906183) (lf 9298113881832055013440) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 1130534362850115672) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261111941) (lf 3342703) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780147877691534) (lf 13690847308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 747682759690207244) (lf 1728595) (lf 1728595)) (node (lf 13503516619794991923246) (lf 1108015258624950340) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570224147) (lf 15033983072) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 918826693564137502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1107970730417373204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310192311)) (node (node (lf 10537312397) (lf 1144021519950659638) (lf 10537312397) (lf 10537312397)) (node (lf 8389107757) (lf 900815594528817196) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 891813891691561016) (lf 6376054815) (lf 6376054815)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468516) (lf 123156845821996) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980235) (lf 1144052852273938510) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 1130537662727225452) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797112474035109892) (lf 3383707) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076869) (lf 1071941932861472780) (lf 51133264076869) (lf 51133264076869)) (lf 1941737)) (node (node (lf 117110136283283) (lf 774708756708950046) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 819741998834958366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 1130533258909286422) (lf 761939) (lf 761939)) (lf 7852466233)) (node (node (lf 1581215) (lf 112163272900684) (lf 1581215) (lf 1581215)) (node (lf 8523341879) (lf 9298077842039919706156) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098192) (lf 108862053597252) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 7315234859) (lf 13423247412) (lf 7315234859) (lf 7315234859)) (node (lf 990906280989769868) (lf 738675560167014408) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906726091) (lf 6125057700878335901710) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 11543273516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 1008898685977493532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 1130512367651176462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329415253)) (node (node (lf 47830836371463) (lf 13423370408) (lf 47830836371463) (lf 47830836371463)) (node (lf 499739) (lf 109962841096238) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 1130522264732368932) (lf 2056403) (lf 2056403)) (lf 16980549853)) (node (node (lf 10773348923200854310916) (lf 95667980976156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581245) (lf 109962840358958) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 135250333057092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 1062934733338279944) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 7674674287159932289060) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722761) (lf 1638467) (lf 9597722761) (lf 9597722761)) (node (lf 9002857885867424759956) (lf 9371765730346996776988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 747682760227078164) (lf 119311441748167) (lf 119311441748167)) (lf 1103514964915290292)) (node (node (lf 963870386419851410) (lf 1008913530458210348) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466539) (lf 123158725460064) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 936839992360697894) (lf 15101305045) (lf 15101305045)) (lf 2089153)) (node (node (lf 8412526040113556504708) (lf 100066161770526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 918844287226576948) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 972891879123910736) (lf 7047258149) (lf 7047258149)) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 15033761888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013001) (lf 112163608445004) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 1130538760896692312) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 138552156323916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7718232147) (lf 85221546950668) (lf 7718232147) (lf 7718232147)) (node (lf 16040943791) (lf 8560262142076933308496) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 17046683683) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 900814494077648926) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 1130494776001740822) (lf 6510288983) (lf 6510288983)) (lf 1144050111280234678)) (node (node (lf 10551960982613777399830) (lf 963877535526600768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1130522266074546232) (lf 15101321431) (lf 15101321431)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3457359) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 100067235512366) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 85221278965768) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 1130538762238869612) (lf 1908841) (lf 1908841))) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 16308920467) (lf 139654889193596) (lf 16308920467) (lf 16308920467)) (node (lf 51132995510293) (lf 1107970729880502284) (lf 51132995510293) (lf 51132995510293)) (lf 130857723298000)) (node (node (lf 117110136283269) (lf 109962102816798) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 963880282023968798) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 1130538756467507222) (lf 778267) (lf 778267)) (lf 1693417238545760312)) (node (node (lf 1843357) (lf 1144026468625399884) (lf 1843357) (lf 1843357)) (node (lf 12953575607) (lf 1008900880974069804) (lf 12953575607) (lf 12953575607)) (node (lf 15101272273) (lf 118753161936923) (lf 15101272273) (lf 15101272273)) (lf 3326229))) (node (node (node (lf 1543626759) (lf 3440987) (lf 1543626759) (lf 1543626759)) (node (lf 7315234829) (lf 117659824472116) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472298815628) (lf 828747552714588168) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1941613) (lf 7969930266636251168782) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794823) (lf 13087653934) (lf 43432789794823) (lf 43432789794823)) (node (lf 99517816152213) (lf 774704903049543708) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1044920335231418382) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 10256777044238822162438) (lf 138551552704636) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1007679) (lf 109963243749428) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 1130533259848810532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902529118)) (node (node (lf 95119098552453) (lf 13423050780) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 9298077843139431333934) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1130517868967493702) (lf 1876163) (lf 1876163)) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154436111) (lf 116561118134336) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412365) (lf 1098963530357309448) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 8560226089090658467876) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026924169) (lf 13691805772) (lf 14026924169) (lf 14026924169)) (node (lf 1499191) (lf 954873082634993692) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 137998641954836) (lf 135804250415303) (lf 135804250415303)) (lf 8523800691)) (node (node (lf 1269787) (lf 109964250431534) (lf 1269787) (lf 1269787)) (node (lf 2056363) (lf 963882481718313036) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 1044926383417786406) (lf 16980353237) (lf 16980353237)) (lf 1843393)) (node (node (lf 10847144912193109418018) (lf 10603839518) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736546106338197510) (lf 9372080995515052818484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564549) (lf 1130531063778312272) (lf 7852564549) (lf 7852564549)) (lf 3195187))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 96218610196615) (lf 139648580960286) (lf 96218610196615) (lf 96218610196615)) (node (lf 963880284776317062) (lf 8265105215404137693238) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 1130537660848177232) (lf 15638241445) (lf 15638241445))) (node (node (lf 145136138895364) (lf 3342697) (lf 145136138895364) (lf 145136138895364)) (node (lf 61026049810447) (lf 13691846732) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432137) (lf 1130481581190922252) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 9076861023945032040484) (lf 1957999) (lf 1957999))) (node (node (lf 1712265) (lf 14227767363) (lf 1712265) (lf 1712265)) (node (lf 65424767508519) (lf 9298113862040845713436) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 1130531059751780372) (lf 135804653068487) (lf 135804653068487)) (lf 65428660084791)) (node (node (lf 1269907) (lf 1135014320159031342) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 138549740404814) (lf 4362575917) (lf 4362575917)) (node (lf 9298167940976408625308) (lf 1130534359494672422) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3219847))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 100067101294636) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296258696) (lf 1135023667752697940) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040927463) (lf 1099005862830047336) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 167130062766124) (lf 16912449614) (lf 167130062766124) (lf 167130062766124)) (node (lf 14295916691) (lf 1130517865075179532) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 9076861061328427384936) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801122323) (lf 878296495806578716) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418983) (lf 9297933719155262193694) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493385) (lf 1130512368188047382) (lf 123709622493385) (lf 123709622493385)) (lf 7986913369)) (node (node (lf 14966579343) (lf 13423370318) (lf 14966579343) (lf 14966579343)) (node (lf 16980091037) (lf 918844286689706028) (lf 16980091037) (lf 16980091037)) (node (lf 1144037465621446814) (lf 1071957876786708536) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3293523) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 116559910174766) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 1130480481410842632) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 1130538762775740532) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758472325) (lf 10603749406) (lf 13758472325) (lf 13758472325)) (node (lf 64325255864371) (lf 711654508266242076) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 1130493675953225742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 111830139851395719213236274)) (node (node (lf 7822230220957683957892) (lf 94569275613228) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107974313) (lf 1134993975838097438) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 137999715696676) (lf 2056413) (lf 2056413)) (lf 2056435)) (node (node (lf 352291) (lf 138546787237955) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 9298122878036193493036) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 138004279394372) (lf 876645) (lf 876645)) (lf 3391773))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 13423263798) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 1130512367248523272) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 8781587009179482718228) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105864873598982) (lf 12214362166) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702591025301) (lf 783712102304301084) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 1130534357884059662) (lf 47834326425623) (lf 47834326425623)) (lf 139104664461525)) (node (node (lf 118209782145171) (lf 109962706837548) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 963870387090407478) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1107975678689460260) (lf 6510321693) (lf 6510321693)) (lf 17114783983)) (node (node (lf 99517413499013) (lf 123155772080156) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 9372080992216517935150) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1071965573368102982) (lf 1925315) (lf 1925315)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3522875) (lf 286731) (lf 286731)) (node (lf 100617059360903) (lf 12215189558) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311039013063) (lf 1135012667535769664) (lf 119311039013063) (lf 119311039013063)) (node (lf 1099008067021611172) (lf 1062968269717995608) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 13490004103) (lf 3162479) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971431) (lf 15034024032) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206729) (lf 1130485979237498892) (lf 15101206729) (lf 15101206729)) (node (lf 69826438094895) (lf 9076861034940148318264) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 9372080982320913285148) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1130534358286712852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135805995245751)) (node (node (lf 10478164998020038606868) (lf 100060793167926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 1135030262674980960) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1130538757541249062) (lf 6510338079) (lf 6510338079)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 11543363628) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 1008922871206674510) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 1071986464089030764) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3506557) (lf 42333143932933) (lf 42333143932933)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (lf 1958121)) (node (node (lf 10182981059645083369476) (lf 109964250284060) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 9297942726354516951070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687688) (lf 1044920335768289302) (lf 123159866687688) (lf 123159866687688)) (lf 7986683961)) (node (node (lf 1302685) (lf 139651399835774) (lf 1302685) (lf 1302685)) (node (lf 8523358271) (lf 1144024268058640428) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 1107986673805738040) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 139649654702126) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1130484879457419272) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 7674584201973245181964) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 1376323) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 109962438344732) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 85221681168398) (lf 134705007206549) (lf 134705007206549)) (lf 9224480056519836713138)) (node (node (lf 47830836371475) (lf 98967321337908) (lf 47830836371475) (lf 47830836371475)) (node (lf 105565532897448) (lf 109962706878508) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056415) (lf 936838892849070116) (lf 2056415) (lf 2056415)) (lf 14020088513050675216444)) (node (node (lf 1400995) (lf 86871887822876) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 8264961095818015064110) (lf 4362592313) (lf 4362592313)) (node (lf 876647) (lf 138004682096708) (lf 876647) (lf 876647)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674252) (lf 117659958689846) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197556239) (lf 1130522262853320712) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726061) (lf 7969930271034297679894) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745222791) (lf 13087801408) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 9297969746852769595420) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 1130538755930636302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1135041812513980628)) (node (node (lf 118209782145159) (lf 918841537910636588) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 13423149134) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 137999849914406) (lf 8389369933) (lf 8389369933)) (lf 17114833121)) (node (node (lf 8412526040113757855906) (lf 94568603549726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953868503918561476612) (lf 9371765743541136310324) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315726437) (lf 1107994370387132486) (lf 7315726437) (lf 7315726437)) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 1376334) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502125705) (lf 9371900858127027437632) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 1098997066737025112) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490266249) (lf 3482023) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176664260774) (lf 116561923440716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 1130494775330652172) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538449985582) (lf 7969930297422576746566) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 92369580572702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1130538756333289492) (lf 1777753) (lf 1777753)) (lf 135805189939383)) (node (node (lf 121506572181645) (lf 918841539252813888) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107741) (lf 7527055302971760164908) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 1130512370469748792) (lf 8523604047) (lf 8523604047)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 138550008840236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1053954476615417994) (lf 9298122900026426048596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 1108015258624950299) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 139652339056726) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 1130534357749841932) (lf 64327403610181) (lf 64327403610181)) (lf 15906709713)) (node (node (lf 99516339626117) (lf 878296495940796446) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 8264961087021922041886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 1071941933532561430) (lf 1007709) (lf 1007709)) (lf 7047159865)) (node (node (lf 1843359) (lf 954875276826345539) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 9371864818334892130348) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 138001997414468) (lf 1843423) (lf 1843423)) (lf 3195157))) (node (node (node (lf 1543577607) (lf 3490135) (lf 1543577607) (lf 1543577607)) (node (lf 3020201997) (lf 112162266251316) (lf 3020201997) (lf 3020201997)) (node (lf 1062963875027697804) (lf 1130493675550572552) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943819) (lf 7674584203072756809742) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 13087637548) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 1134999475544096796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098997070630109332) (lf 936833944174329870) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 68727329415221)) (node (node (lf 47832447049751) (lf 112163273637964) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007677) (lf 918829992770109486) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 1044925283906158628) (lf 1728667) (lf 1728667)) (lf 16980549821)) (node (node (lf 10773348927598900822020) (lf 98966515908636) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581241) (lf 954873083842953262) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 138005219033156) (lf 1892581) (lf 1892581)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 3154468903) (lf 13423345728) (lf 3154468903) (lf 3154468903)) (node (lf 100948774286038799349235726) (lf 1130533257969762312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 936838887815807012) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171597) (lf 1638595) (lf 1171597) (lf 1171597)) (node (lf 9002839869819446395028) (lf 7896071240443822080028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1130494775867523092) (lf 119311441748119) (lf 119311441748119)) (lf 9298262528114529304756)) (node (node (lf 963870385950048390) (lf 1144021519279570988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 138551888248956) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1130517866820010022) (lf 15101305037) (lf 15101305037)) (lf 17114603713)) (node (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1144013269854961716) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 972891876976427088) (lf 7852630117) (lf 7852630117)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 16912810108) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 954875284611039308) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 1062977065811017832) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 139651667968076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 137998105083916) (lf 5839151123) (lf 5839151123)) (node (lf 17114718439) (lf 8781623070961850581072) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1130504671606538262) (lf 6510288981) (lf 6510288981)) (lf 1112522164304265398)) (node (node (lf 10551960982613777399822) (lf 112163608428579) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 7527091331768779194412) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 1044936279022436408) (lf 17114603743) (lf 17114603743)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 105564793733166) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710733) (lf 85221547401228) (lf 59928551710733) (lf 59928551710733)) (node (lf 197919140266084) (lf 1099009161364930670) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 95118293049483) (lf 1597475) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 756691609286066204) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045589) (lf 1130538755796418572) (lf 64327672045589) (lf 64327672045589)) (lf 1990771)) (node (node (lf 810733704834072708) (lf 918841536971112478) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 1135017067864358942) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 747687708499165220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1024123)) (node (node (lf 1843393) (lf 116553870327875) (lf 1843393) (lf 1843393)) (node (lf 12953575599) (lf 1135001672419491884) (lf 12953575599) (lf 12953575599)) (node (lf 15101272273) (lf 118757658394692) (lf 15101272273) (lf 15101272273)) (lf 3162391))) (node (node (node (lf 2617368583) (lf 3473755) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 123157382692916) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 1130504670667014152) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478797) (lf 8781623034677966864398) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863667727) (lf 12080021539) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573477) (lf 7822194192156302082076) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 1130531059349127182) (lf 65426915254343) (lf 65426915254343)) (lf 68727329169461)) (node (node (lf 10256777044239291965446) (lf 783720896249823267) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 417835) (lf 918833291304992820) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1071946881670430756) (lf 1810525) (lf 1810525)) (lf 14093884496544902529086)) (node (node (lf 125905692598437) (lf 112160655638556) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 9371864819434403758126) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1044943975603830854) (lf 1990887) (lf 1990887)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 117660629778496) (lf 7449468967) (lf 7449468967)) (node (lf 184723389923404) (lf 1130537656016338952) (lf 184723389923404) (lf 184723389923404)) (node (lf 139104127590605) (lf 8707800041680603316260) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1712271) (lf 639011) (lf 1712271) (lf 1712271)) (node (lf 31339772796951) (lf 7822338307344378200092) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 891797948303196180) (lf 119311441649815) (lf 119311441649815)) (lf 8523800679)) (node (node (lf 237595) (lf 918829992434565166) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 1135019267558703180) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 1130531060959739942) (lf 14832803997) (lf 14832803997)) (lf 139654889996480)) (node (node (lf 10847144907794593103878) (lf 116558836432926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 8265006136212335362102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 1062963871671484496) (lf 7852564517) (lf 7852564517)) (lf 3309875))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 11544100908) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035937878814244998) (lf 9371954895824997842998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 1130538760359821392) (lf 16443613413) (lf 16443613413))) (node (node (lf 17716813830) (lf 3195245) (lf 17716813830) (lf 17716813830)) (node (lf 61026049777679) (lf 1638478) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 698139315498287116) (lf 14027432137) (lf 14027432137)) (node (lf 69826438324303) (lf 936839987327434790) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114358739894408) (lf 14228676692) (lf 114358739894408) (lf 114358739894408)) (node (lf 65424767508503) (lf 9371900838335818137628) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 1062934734143586324) (lf 135804116066455) (lf 135804116066455)) (lf 69826975031351)) (node (node (lf 1269899) (lf 918833285130903604) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 139649252048974) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 1098969578946330662) (lf 6510338135) (lf 6510338135)) (lf 3227907))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 105564659515436) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 1144030867007455316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 1130537662458789992) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 20401618990) (lf 17046683726) (lf 20401618990) (lf 20401618990)) (node (lf 16309215443) (lf 972862741059141644) (lf 16309215443) (lf 16309215443)) (node (lf 16040960233) (lf 9076870070726705397868) (lf 16040960233) (lf 16040960233))) (node (node (lf 29139004465157) (lf 783715955829489692) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418967) (lf 9371720695450234617886) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905638600) (lf 936833944711200790) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 7986913337)) (node (node (lf 14966841503) (lf 116561655652436) (lf 14966841503) (lf 14966841503)) (node (lf 4362592311) (lf 954873083708735532) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3342675) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 698136016694919176) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 7674584199774221926408) (lf 15638241449) (lf 15638241449))) (node (node (lf 11611119757) (lf 13087522846) (lf 11611119757) (lf 11611119757)) (node (lf 31339638464533) (lf 9297870667660967264284) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 747682759824424974) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577896691)) (node (node (lf 954862087519248516) (lf 107213927809068) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115288719529) (lf 9371909846634584522782) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 891802896575283236) (lf 1810587) (lf 1810587)) (lf 2056427)) (node (node (lf 417827) (lf 139651063988302) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 9298167914032467279916) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 129752774836292) (lf 942181) (lf 942181)) (lf 3473693))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 846771849111306380) (lf 112162400469046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61029271347279) (lf 936833943771676680) (lf 61029271347279) (lf 61029271347279)) (node (lf 13429720636300764741676) (lf 9076861015148939018260) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671480971) (lf 13087719478) (lf 10671480971) (lf 10671480971)) (node (lf 103915996881045) (lf 9297942725255005323292) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 1098963530759962638) (lf 65426781003799) (lf 65426781003799)) (lf 139104664461493)) (node (node (lf 100615985488007) (lf 109962706051116) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 1008906383364194358) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1130538757407031332) (lf 6241820749) (lf 6241820749)) (lf 17114718431)) (node (node (lf 125906229502117) (lf 138548935098396) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 7822239241346715402292) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 1130534361642156102) (lf 1990851) (lf 1990851)) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 12886278208) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 1144019866924728384) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 1130533263338471512) (lf 1892455) (lf 1892455))) (node (node (lf 11342520453) (lf 3211631) (lf 11342520453) (lf 11342520453)) (node (lf 131404458746023) (lf 16913072252) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712329) (lf 738675560435449868) (lf 1712329) (lf 1712329)) (node (lf 13503584176538450182222) (lf 936857579513495620) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5570207763) (lf 15033172003) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 864783498035593246) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 1098963531162615828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310323415)) (node (node (lf 10478164998020038606860) (lf 963877534855512118) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107765) (lf 1144037461929738336) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 101165472186424) (lf 6376054863) (lf 6376054863)) (lf 3326211))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 116559775957036) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302214667) (lf 1008923970718318670) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 139652204838996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 1062934733606715404) (lf 46734814781461) (lf 46734814781461)) (lf 16040927441)) (node (node (lf 99516339626131) (lf 918841536836894748) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 9371756724247253647390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866671304) (lf 1130531059885998102) (lf 123159866671304) (lf 123159866671304)) (lf 7852597337)) (node (node (lf 12953313437) (lf 112161125417036) (lf 12953313437) (lf 12953313437)) (node (lf 4228309039) (lf 918828887218683948) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 1130538758749208632) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 3020251173) (lf 100067638165556) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323533) (lf 698140414741495816) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 9076861010750892507148) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093893) (lf 1597608) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 918826693429919772) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854716114) (lf 137998239301646) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2007157)) (node (node (lf 47832446984211) (lf 13423149091) (lf 47832446984211) (lf 47832446984211)) (node (lf 105565532881064) (lf 918828893258481708) (lf 105565532881064) (lf 105565532881064)) (node (lf 1826971) (lf 936838890701586468) (lf 1826971) (lf 1826971)) (lf 14020088513050138345532)) (node (node (lf 1466531) (lf 11275567132) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 9371810776238875213870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 134150821412932) (lf 843843) (lf 843843)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 123157516910646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 1044920334828765192) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127639757) (lf 9076861016248450646038) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745353871) (lf 1638435) (lf 11745353871) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 7084369465202851627036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 738675560972320788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1135041812513980596)) (node (node (lf 819742003734659206) (lf 94568939372588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564827) (lf 116561655693396) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 891803996086911014) (lf 6241755165) (lf 6241755165)) (lf 17114833089)) (node (node (lf 8412490009117514285188) (lf 95668115193886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512599404548) (lf 8265006135112823734324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 1130538759688732742) (lf 7852597349) (lf 7852597349)) (lf 3391789)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 14228455508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 9298122889031309770816) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1130537661385048152) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812293645844612) (lf 3391859) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 117661435084876) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7718215763) (lf 828747552983023628) (lf 7718215763) (lf 7718215763)) (node (lf 13503584176538181550126) (lf 8781623065464292442182) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1144006674933071902) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 738675561106538518) (lf 53332287348821) (lf 53332287348821)) (lf 1144050111280365782)) (node (node (lf 8117414155484147122316) (lf 105558351306816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 783720898397323308) (lf 12953559221) (lf 12953559221)) (node (lf 6375989279) (lf 936849887965347896) (lf 6375989279) (lf 6375989279)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 139649520484396) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 9371954912317672259668) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1108015261108060268) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246859) (lf 3441023) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 138553498501216) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1098963530625744908) (lf 48933972254741) (lf 48933972254741)) (lf 1941713)) (node (node (lf 117108525670533) (lf 878300893987373086) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 7822284265248361283614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 1130534358420930582) (lf 778323) (lf 778323)) (lf 1693418338862825528)) (node (node (lf 15101075615) (lf 954875284275494988) (lf 15101075615) (lf 15101075615)) (node (lf 8523341871) (lf 954857684640317484) (lf 8523341871) (lf 8523341871)) (node (lf 15101305049) (lf 114359611818052) (lf 15101305049) (lf 15101305049)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 7315234853) (lf 12080234548) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132620) (lf 747682759421771784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 7674593210272011567118) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794827) (lf 11677319203) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740197) (lf 1144006674798854172) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 1130517865209397262) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389566549)) (node (node (lf 10256632915856606773254) (lf 13087604814) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516147) (lf 95668786544686) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1130531060825522212) (lf 2056395) (lf 2056395)) (lf 9335178535360133824700)) (node (node (lf 88255274414894044026257412) (lf 100066027552796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 963880283097710638) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 936857579513495579) (lf 1925349) (lf 1925349)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 3154468879) (lf 112163071557696) (lf 3154468879) (lf 3154468879)) (node (lf 100949364644900102929465358) (lf 1071941932593037320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 7674737337554715590692) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026924173) (lf 13690830883) (lf 14026924173) (lf 14026924173)) (node (lf 9002857884217955877012) (lf 9298023790048298139676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1130504671472320532) (lf 122610110881991) (lf 122610110881991)) (lf 1135041811574325428)) (node (node (lf 963870386419851398) (lf 878307492130979886) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056371) (lf 139651399876734) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 972868789379727398) (lf 15101304989) (lf 15101304989)) (lf 2072801)) (node (node (lf 30239724199943) (lf 13423067166) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834057990151) (lf 9371909858729212428340) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 1130522267685158992) (lf 7315693637) (lf 7315693637)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 17047027838) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874766045382) (lf 1008918480139583564) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 4362461229) (lf 14227767374) (lf 4362461229) (lf 4362461229)) (node (lf 102158438002440724053245970) (lf 891797947766325260) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 9076770976141740277840) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 774706002561171486) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 85222218039318) (lf 123709622509781) (lf 123709622509781)) (lf 1144050110474928310)) (node (node (lf 86441664369572064459407374) (lf 112163609141324) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091061) (lf 9371765739143089799212) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 1130531062167699512) (lf 17114587351) (lf 17114587351)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3211601) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 13423198254) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162629) (lf 127553751703656) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 1130537662861443182) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093899) (lf 13087604771) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 6346391615862070296604) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 698140415144149006) (lf 64327135043605) (lf 64327135043605)) (lf 7986913395)) (node (node (lf 954848892909928580) (lf 107212987547678) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543159) (lf 7822338308443889827870) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 1130494776941264932) (lf 1827037) (lf 1827037)) (lf 1040507)) (node (node (lf 123158188507292) (lf 116561319460942) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292335) (lf 1144008871808450604) (lf 12819292335) (lf 12819292335)) (node (lf 1843417) (lf 118755510911044) (lf 1843417) (lf 1843417)) (lf 3211543))) (node (node (node (lf 4764852231) (lf 3490139) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 138550545711156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806795) (lf 85221278515208) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792478765) (lf 9076861011850404134926) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448981879698046982) (lf 12080144436) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916265447589) (lf 8264916049926136627228) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1062934733740933134) (lf 48934106488855) (lf 48934106488855)) (lf 139104664576213)) (node (node (lf 84023517546408279781031942) (lf 783720904101576748) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124558540946620442) (lf 1135006073419169844) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1130534359360454692) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902398014)) (node (node (lf 99517145063557) (lf 10469621788) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 963865983540903982) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130531063107223622) (lf 1892547) (lf 1892547)) (lf 3326245))) (node (node (node (lf 145136138895364) (lf 3228009) (lf 145136138895364) (lf 145136138895364)) (node (lf 7449600047) (lf 123158187999296) (lf 7449600047) (lf 7449600047)) (node (lf 184724396580942) (lf 1107970729612066824) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127590573) (lf 8781587017975575740452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155209) (lf 639043) (lf 1155209) (lf 1155209)) (node (lf 65424767508531) (lf 954848888547295260) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415255) (lf 1130512368053829652) (lf 135804250415255) (lf 135804250415255)) (lf 8523800663)) (node (node (lf 253979) (lf 918841538044854318) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 1144026466813460556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 1062940781927301158) (lf 16980353229) (lf 16980353229)) (lf 3162371)) (node (node (lf 10847144912192639614982) (lf 117658348077086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 109963377229878) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 1130533262801600592) (lf 6778560549) (lf 6778560549)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p34108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff426d85bf20434064294501f8386188c0ff501d8c563d2280dc7651cfd4066256901787e239d280ac64f0d21404e01b8e74a017174c327900ca00b070c18181ff200a1f827c5ce7700b239e48058e73202639c40e5862b044a086418f8f8aa02739dc31181c300b2021c3d288630fd207f413e900ca02309ec0fe500b80b20f6c3968733010e3a0c74087a70f4a189c363880f10c620c43f490091ce2402c1958e6b09be0ff4807c61b201b1ab473f500b87b61c747c984db1cfe186c1fe500987b6070c31181ff07fa0bec26d871ca00f09cc0784f8b9d063e2c7fe500591421e7c0435003905e3fb40fe50018a1e28627ffc19300963d627fec3db0c3e13741fe4ffb8216055a7fcc5bf0a513fde2df852c9feb203c4184ff3802a00847f8c4cb1fdf0b940a14fed90c61fa27f5c54b08a13fa631687210bc61a9227ac4f909ea156a7f3cf6510f53f9613e81fc9fc70f642fd84b507e114463b2871a8a1f143c2a485109fc301e478e4fdf894214327eec4b707e13f561ec806309d63f447ea815a9fb70c3c7e14fd98be239d27ebc035006239327eacfaf10593f4e26f8a8a9fa3187c27583fc9f9f220c7e6c0851f97218c3d24fc980d2025a19ac63300da1022199c33306d60cd27e3c6030c953f1602d809b00253d6e0e08f5a9f87070c7d94fc1838609ec0fe80df0fcb1f947dfc89b0f613ef627e84089f77006400a816e9f7300540b84fb7838607f47dacf7901093ece30b806103fd3ec6363871c88070f842014faf91221f027d6c073080d0be60ef813b05eb0be41b182f49df305fc39f858b07721d7c75b819a82ef01e477c417382ee00840b94fab839201340f546f7822a04f2378c6f70bb21bc27d4c6c70ddd3e9e1df832c9f4b04540b8425d901e22120e9c1c1007609740e94fa38d8e3e4a7d0c11502853e7e09c82f29f3b1d0c3a0877c8e3f1b1c379471b8e36177438f4f9b8396086e31a821a9f330ef441b4f97917620361af881b1019201644f88049f2b1c0c37f8a729f2718b43b287189f231c6438b832b0a15128e25186cc9f1f0734121802c9f1b3e047c5cf6b010d3e2602c8f6e9f0f0c140ff4f85804617a27c1c6231f030f6c1fd4f7f87b601941fe4f7d85620dfa7bdc1cb0c6217a27bcc8190f3d3dde04187d98fb23dd645187a09ee721fc3fbc89b0fed3dc631e81fd1ed3206443d47f391421fca44ec89d1ed2020a7b7c3db07f63db60418f6b904e3da6450879e914f1304455884b913e212a365c5e90e8a1b2c2ad489d87b6070c3f0882703fe1c0c1fe4793914e1e4c43385ac8e7322ac39c87958f2a22723a5c3890e953d9e1ec83ee9ecb22844134f638a8e15642294f61860a2d8a7afc1c103a51d2e39e874a8d931d143644f5d87b217c41f746c98d92156a7adc2c70be600fc0ea4f59822a04fa7abc42d0ac211227aac57908a51b960bf83b501ba067236fc6e50dbe17a27a9c3930cca1d3a3e8c86b10da205a25cc4ef1dea1f420a3c17d0b5a12e40c64141828200640a3478580261e143c14f518caa10d27a7c5af0ec23d3645888649e970f1c3b44f4983960c7411282189e5317cc0e947b987c23ca23c6c78d0f713d1e27d84089e8b0ae41bf4f438af2115a7a0c2b1065d3cfe27e840a9e7b04540ba47698e861da2797c3e11e5d0ba6250855a85bb0b74174837e9e77228c3da488d9142223279ccce519c6156a79bc86310453cd645187d89e670afc1a44f318676282a797c4fd081a1012796c40f1e5718a47924f2989fa10342044117822e0dfa3efc04f05da050a3c8c7910fbd1eee3c887ba814b061c0524f2787c21012792c3e1080d3c8e31b82949e3b0f8478e4f138ae215945e34bbb8b1a165c5dd47cd9e261f32790c68505313c7e3a1821b0c6218d43b44f1d8c6e101a78dc63504313c660e5821a9e2f046c0b74f15822a05ba789c8b310c93c4609b8131005920de12082988f3b15e426844758b12159423a879d106d3c3e1f0840a9e1b3bdc2d74f0b87c23c2631b840a9e0f072c31b821a890715d424184529e0b090433c826c9e07128426b4f0190421eae44d87aa9dff22cc41b47b791221eda444c89b11113bf636386ec9df7228c40f4ef98c6e0862004c009000217dc33383ef1112226c410484f9166213a41dc7c510cd1e5e3cb883a8fdf22a43f7479d8f3a21942d74ef79d7a219a42ac86d10a93bd63ca88529de7208c43187dc9de30e6476d4eef903e228c43e4eed8db20e3c3a64eeb9002227c4554ee984820a52773c79911593b96053865b1db53b8e31687189dc322c44524ed9871a3b6276fc33706e60a7276ec1cd039e0dfa76dc24104d921c639e88709db31cf42b886d90e990c561d383149daf3b141e74ed590261f1645487c49da707641cd82669da3204c3ffc8a90ffd3b3e1f183e50ab53b3608f86cf09a53b2e1588ec984820e6c1bf4ec782fa15c40c64ec59d7a204a761c34114a50c56156831490e315c43a6481991421f823cdc79b10311e063c088710ba51fc644a87f09d8304540164ebf8942134a75ec8a9114d3aee4088eb991661f3275bc8b90fab21b43ea48b1916622c275ac0a704d93ace1cd82689d63174c43d88a110e11f2645888b310211e663cc87c89d5f05f42b2838703193ab60bf858d0756066a2d9c43108a116c62d985310b613aae32c83790ab5) (ReplayFast.packedGroup 6 0x14473587b11ce201c472a8e6b00a20054010802320260f6c04087a10f4e228c407881f0f5220c43308e7f105a04fc0c481931c9a026c0598e75088a1a9c73e482d9eea4062011d01300a2008c04046618c3611c47c040239cc2042c0388e550c5639cc1ed8051004600943d087a71146203c40f87b510623f447418e7510e6136c41684ad07e204b416585c30bd617dc7408f811cfa1b1c23886610bd121ce3cf88a10f7a1e9c40788310f42228c3c183db07fa05641fc85d101ae004a3d7c3db0f5d20b6730882d1d0217ec25f83f0905b180c36386f30dda1c74158839f05dd1ec60428f79001d1ebe311831a801f0c0c80f40038006391c73d800f080f0f843148417080d13660e5817689ab070c07f80f91c9a395404d827b00ba08043f280e0896713542a084d888730194815431b8606405a007ce7b0006391c73b84b3001e39d420e8e79045e03fc726803d08724074738862300ca070c1ed80f91caa026c13d831b069a06cc0b781730212136c00983fd1fea1e3a21cce7b0006391c73b84b3001e39d407f8e4d007a107473c83db1cd6018c26f84390c460ff4417882b10c6226c3f487b10c46070c03180f91caa180404d827b01be052c10044399cee39e473584df1cf6000c723822f1ce2072c3158219063e400218dc62303860bec19082011d061fac7fa8ffc801f08bc0078e710f5e39ac04b80451c9a03e472a827b147e10e418d8293053609043538a2904b639f221cc4391f751ebe117800f1ce203fc7268097005e011c730810b01f23954300c62300ca070c1ed809b04f63f143c7878b0f06203c43188a310621fa43d783fd0402055406f400f87b6072c3158f490432192c7e38e6b05f60c7c2f586011d02018c7418e7d0d7e187c2758fd1105220b4451889110e61f040ad800f2015225e311806507b61f8c3f588a3101e207c41883fd09b614ac80c803d1ce912ce44b84b28c9b03847df882a896739cc73b83db01fe12cc7358fc11422107473c8e751c9a233c46587330e5a3a0474186030d8e189c81e85e910461acc32688631cfa222c12d84450ccd3f061138fc11ce140f601e83ef07e21114256815d1cf93f067268fc1207703e472a4fc18c4601940e183db04f6026c0fe8fc10fc61fac0cc88a3101e1e0c41883fd09b63e940b88e61021200e400944b39ce639dc1ed814900c640ec2598e710c460c0c81e841d1cf2137c80bd01707f940f673880f91caa09ec5b18b53206f3e9c1df8373052512ce73b903b01fe39340e5862b0432085c81e8e7707b639d417d8063083a39e426f90371cc239cc73c83bf01f239d472687330e5a3a0474186030d8e12cc35686b3053239f422d82412083111481fc25b145540f673a803d0c56072c10b827307b6192c3008e7d088a0fbc41188630ff2096c151503b80c639cc1ed82271ce2070c311830303fe1fac407883107fa136c26f8e79083a3fda81cc1fd054e1fce3f987e0a06f010425b810b07e2056c40e903591421ef2819c30303fd40c62fd8e749eeb132c7ba8e74a05f0b94816c4cb0de540ae7fe8fed0113070c0444fbd8c9e199a760c04b1d8116de31483e11f7913262db84c90a5d3ef62098fbca053177c2f0802ca04f0f6c1878fd1202f407c7f6cfed105d403e02c80849f43207c451868e9f17188c1ed82fb0642407c73587eb09be203c41883fc9e8f0f8431384131e8d3e1e8098084800739ec44b80029eeb17ec74048999ed6021a44bc6b31cfa17dc73a4755914621cc2e946c583960862347c7a1010119863288e7e8caf070c02b80898c423e1a043c0870002022232ac7510de1141618f82188a030f6401b83f0887306cc1a6432589b60bec0ba40039cf61acc001427f89fe3cf20aec6c70ea21bb2001ce7b1cfa3e2c8128e79000639c402b815d1ce6021c3d088a3103e0c9473a83d9006e0fc41f78fe3096e09fc25684451d0239847418e4d05ca0c3c0258fa11cd509fe1ec827e864b015c0e187a10f4a228c431881f0fd207fc2e786211d0639d413fc03707e23f8c25b827f1d020b94730415da04a39e402b80870f42228c40f87a510c61fa402b872d1d06057417d8303064a141c735415d838607fc008c61d2019000e73e90251cf218a40e5815d1ce63d241128e6b0432085c02a82fb063e09cc0438e830f421e9c3d2879f09c2228c4078863114221cc40f88930ff21ef40ad8011001e000c3568e75054639fc1f786610c32403c348415d9cfa072c0ae843902ed1336124837e864b18a438e86c7064910e631486491e490ca67ba881e864b3a0473a82eb806e3f8a13fc03707e23f8c2568e810c061c7a0aec2fb204a39e40e5862907c21cb43998e831d020cac19283290c061b1c73585e900aa021c3d087a70f3e228c40788a110e6207c44987bd02ba173c13f815b2026405a13fc6c71aa235340858e6109663c3c28085050ab6195c1bf82eb0eaa1bba0aec64d1d063a0436386030c5235446a68f0f09b61404282815d02b6003c001810b0226044473084b30ab6195473f80111a9e174c3628897113222a444f88b510b610e4349868f04fe16643af44b3899a1d4c37644399a9e352c2cb8e7507e20fbc25984390a79405e28c9016a04b18a4811c3e10826101a807c6fb0ba53e2e73d8e771f1639ec80780592026020c3d3880f10620f6c3d088a3103e)) (q (ReplayFast.packedGroup 6 0x1984143900289eb000c3988e810d8e13263b28716884f1d6438d421b80ea072c195821a82ef000c398871d0d8e3a020aec60702b9008e72380030046109c26d84f51cee132479f81771cd6141c7f2417789b613d473b81771ce240bc7c380030c2e070c3d288630fd23f0c0fe8fdb05f609f47418e7f0e5e3e8c7404177839614ac0bb4f3f8992391c011842709b613d473b80030c7608d479f8e6b0a0e40467f28002a017203c3d380869e7f01547c380031fca136c27a8e7700f21e9c407852b1e0e09cc44988850c6e3c26001872f1d021b1c7c987191cfe1d6430886910b8a18f2295c003063e3f9227ac00307b6185402c84f4884f000c7238023084e1324784902f1e7e39ac03b8fd31ce214ac3f088a10f3e40847308f3d06423f963948e829fa7072c81c4f3fa05e3f4c738852b20221f82295c0030c2e0f842958f3f08153f4e0e58177063e3a0c2708a189e13109c1f080030c763c2411a44c98006008c28a863b08521322784c0791e111326001863b1fc9109e0018e470046145431d8e77084e402c26482351421132602c80030c2a3f4c7308033010a405c3d38ffd101e3a0c44284c89fa73f4c7358075063a3cf2809c4df07f9402e00180230a2a18ec2138fe58472284279fc6370c5e39c473f85dd83863f92295c00300f201cc73890371ca9008e2958e790046391c2ee8e610066402c739902f1e7e13ec741901301093cfe7238e79004614ac2ee8e61201639cc0198f3ea05f015c81e81cb1ce1404e80987a69e7f14ac73c80231c8e232c81e80851e7e1e9c8098e829e7f02143198f3f1ce2072c18f8176a01700cc73c80030e621cac7408e830d8e13ec319871d201639ac1958e7100ae02143198f3f1ce2072c1958176a01700cc02a80850f4e203c442902f20163a0a817c03300aa02141f086331e7e39c403c840aa05713b429e885390a6227c42d45dd8a5639e401190311ce6177427d8e8300061c8c74082e507aa0d3a2eece79206239cc2958e47000617747358077022a05d417d831d064239c474181c30c2e015c0ff87eb2027203c442900a8bbb000c02a88291ce2404c2ee85d50c6640bc74187231d01404e80980831e7f000c30b87a510c61fa48158f3ea07b015c02a8e711cd640e618e8176a06f185c18d50318a5639e4001903109f61cac74150319cf23fe600187311d02132c7fc502b80e63c3a7ebc5f11f9f184431e4f3f86363952295c52b1cf1141631a85048a57000c011863b0846284227ad01707f9132631a831f1f6218f42f78e808047000c31d82350a5639ac03a802307c218dc79f4023800618ec11c852b1cd608d47238e7708460164001861507b60c7403a81cb1f9e136c1fe882711421e7c8158e61022a13e402c8d511a9a132427a8ecf004600bc7eb80a1005940ae02c90218066020a7e7c52d036a05ca416c0371f9d20a603c8f0a8047000c30a83db1fee136c1fe88291146207c41680228a57391c02a80030c7608d429583e100f218dc73a8037010a1e9c407888520163a0c27d840aa017000c73a90098be2184c31e452b8a56000c31d84228a57391c001863b047208d480482fb0a56402a12ec25d0f4d14ae02a800307b6185480b8fd107fa3a0c26d86351f623a042f7852b1cc200cc80cc0851eeb1e9c40788850c7914ae7ba852aa02f209c808c8a10f3e3e1a806c5ed0c793dd61ed84ad1eea39d401b8fa107e14026804900b9fc239da804c05507b6299418f8e8311323f42800c7a50546218c3fc45b780ee16da7fac3e100ee141c2044f4f8b163d3a443c8a3110d1eb645087ac9fe7096c2fb84451f793f063f982a29edb09cc1514e7b804e03c244bc1c32071201e02380968f6b06840b844d581fe135472680d7007a180612d8445016906de3568298804716fc29740119166201c1af40039cf6000c01180731caa01b472380791ce2014404387a510c61fa4008831a8047000c73d8e77004606dc0358e7100ce395413d805100d239ac31181c3045e0f6c3008e7909be0ff4414882f1146218c40f87b50fd2080417d834b057e39d444b8e6105ca3a047f1803d1e9303fc7264897821621ce25b8041025918060358e7100ce395413d805100d239ac31181c3045e107407f8e4d0c0239847f98e812062225c10087b185f60f541a64601821600e430041b79cf6000c0db806f1caa3d247388e4700a21ec473b431b838640420dbcf491cd639dc73886231c8e01440db8e7909be0f6c44c83fc836f39ac73b8f491ce201440db90271d0506de0288e771c8e3d2473890130c460f6c0db8f6d07f906de0288e770046391c7a48e711cd60c6c0db47af8d8e1c5a0dbc4db0c4e404c1ed80850f421e9c3d28e751146203c431881f10621fa4804901f0d8e0bec0aa8e81069a27ac2fd81b720410c6e809862307b6409c0428e830f421e9c3d286271146203c431881f10621fa41fe90091cea136c3638e810bf60fc432484ad0a55008e73b802300d639c43118e7300d239ac1ed80510f5e39e426f831a8f5f01ac0338069083a39c47398e6b06063954532827b206e28fa011ce771e9201447398e47004639e473887af1cd601bc43947af89be1eba7a4ce47202639dc72380711caa014404087a7101e20c4330900c80470144011807500de39c4439ce550f63404c31180b384f63eda011d0131ce6) (q (ReplayFast.packedGroup 6 0x1e9a3f3c8630fcd1e2e431878a905f218c4174833912a20d2400c89f10011fb645487ec8fc722a43f1482b915220ca3fec8b30ff9200e4598802904f226c420478991461e2211fc8a3047d1ea645187a88fd722843f5477f91421dfa2e9c8790ba5208e43b85d2903f21d42e9453d90c214f2405c85b0a79202642e853c8ffb215c29e47fb90be14f23f6c8590a79127e423849e8fd7210c24f47e7908a127a1afc80b06bd1f8e404835e855f1ff415747898ff60aba11fc7ed047d004e3c480128f0f1e1c009477f8efe004a3c5c78b00251e3e3c780128fc3188c03284651f01198602f86608f83019480f47bd87c23eb2251c7450945074e2fc81d28f7301947c1478387c63d42372c5970dc91d5e03b8f2e8d9b01dc3dc411d830a047232cc7450d99092e0e6824a842f072c10b42158396085221ac3e30869065e0c0819683e707240f941f1839207c20f6c1c903d907be0e481ee8427072c10945c58e8e1962204c3e108110af60e782bc89570f9425541eb839207aa0d5c1830355109e3a0875688170e5443843fb80ea22021f8c6331fe90fbe03a901c84e301e4783417780be0194729415986e60db41974003800639dc0bb805f208a3952001c15904e2000c73c84fd1fed09c601184151cf2000e0ac80030e6a1ca43978e731d063a04283863306423ec20afc0e700590566011815900d639ac13880631cee18dc792800302be39cc0118e6b04e2018c73b84150e6a39e2138c15f07f509ae135836504e1057e011815900d6057c73c83f107de05da1f8c02302be39e40ac806b1cd6018c73b83ef8c6e1054792415f82b2008c0ff901082b339ac73880030c2e070c73a85f102b213d47d941599cd639c421381591caa000c030817702be39e430b81c305f60c3c741863304f607f43f5880f110a224c78441598006057c73c8fe500c205dc001802307de39d42f8861700da1e0c730804702be39e41f081c30c66102c31e84db10fa21ec45188a1103e1ef43f081fd04e60fc40788199012a056446585c487e3008c02380030be20f64013809f1c9a00f41f88fe3095a3fbc74047839cea057c73c80030a22208c431888309ab17c4202c6170c790c9629e835f064a217a1f7c06102ee057c73c802300da3c9400186331fc9057e011903b0046000c0308177066a3a0c30b830f1f8610143918e811cea209c3f388910f821f8c45187a90f060fbc730804705ca3fc426586f102121d440af84d51cf90fbe01181c3021603fc1f78e4c904f0f6473a44058046105403683e109b61012213ce6b1ce201841fdc42707f514460208fdc884f008c0bb8003084e0cd474186130f6239fc28884f91ce11ec620a87a580da1a463178f248a2310540368f1c866b10541f084fb06690fbe01c8fc486970efc765432590da202a16cc1150d2105de73b8023000605dc73c87350e521cbc7398e831d0207fc3638e711f160fba0ffc06b044614120bbc2d9084e39dc0bb8e7103fe228443d800304ff185431e4219901e1faa0ffc00303fe39cc10c8e6b204e3a0c213861507b61f8441383fd09b6000c27c8fc31cfe0bec28842198046011c0018069022a3fc474087231d060c8413f41ff884e000c30a81ff1cd613d43d241ff884e008c001861500d204540ff88a110f618f20bbc02305b2011c73b800300d605dc73582191ce6088c2828e830e4639d474084cb05ca0d2c0a182fb02123f5210cc2d9084e000c73b86151fce000c30a83db07fa136c7fc417780060864739872b1d0618d427f832b02ed07fe0e183db0fc2209c0ff832507f91a4619581748b8b042401644279fb2000a1f7c0031f2639fc0e1861507b609f427c81fd0b8a1fac407883111260ff434884db084d0b6616c8e7107de39da264c62d099113e60e1827d1ee113d67b4863c87df000c30a83db1cea17c41f78fe707f90fbe0e180030c2a136c1f7901f03fa0bec381827d20363a0a1f7ce75000618543f5880f110a405a16cc3ef0006008c03582230a0a3a0c16c87291cf10b6601183ef044601ac2828e831cc239dc73a82191cd6042c3d88fd48433000c011822300d6141474187231d02072c73b8d511a9a0c74109821906960d34318839705b20ef473f837f09ea0a2c27c8e551e9611c4553870114d113d61398173033203bc72a866108e220ac7df80e487df0fbc1fdc0031cf21cd473943ef8a2a39cc73080031cee18546a78d4b09ea39d42f8872b0c7a01041ed887d10f6228c450881f104e0fbc1f883fd07f612ec257858f085a14f442984ee9103072c1958f1a89eb39cc73b8023209239c403590471cc2042c7398003209239c473a85f10082410c74181cb0c6a086417d888111221f040ad84db11920f6c01190451caa13d4407878f1f8a3d2227ac8310cc213d2823d0471ced3f9e7f3863ca093000c30a87a50fd6203c44290031ce9411e01190451caa025482344f589ea39fa823ce610216000c30a83db004623bc07f8e4d00723f142df878f101e20c429684db07f9411607c8022a0870c1c7ea488180061854440863ca07b10a47925039863e0d32819c1cb063e18d410a45058396141280dd01b0e35212645488489fbb0f642f88fdca06300dc042501387b6404a817c635063e3ec280bc003200717c431e4f87897e3cfe1ec83f09c8f070c0ff47a58386185c819452b8386) (ReplayFast.packedGroup 6 0x1fbe72f800d1d1a0b1c7248ea70b9a206404e8e89044a3d9402986611d32136417d862b00f20fbc73790351cce042c34bc15b09b63c3a34ac46908e23a8474c80791e5917360068e8d0b8e0b1c72480530f3e01fa2e3c2c71c9200bc01a80331d0a399c160c22b0c0a097e17081f0801b0b1c724800d01c700dc749400d858e39247538053209e1e7c7b28661001a3a6204ec61d10a500367538e391c6a0a041638e49203a014c82787a10f3e22343d187f7209a1eb407180e1001a002c04e8f3505460a9c2e68385079a16643af88b511721fbc3f187d504be0b040cd81d505fa171c3c445cd8d2a173434b504d9d4e11a4826840f1d4140761638e491d4e0a0402980310136413c3cf87ad01c211a4238904d203a3a82827c2c700fe3922826c2c71c92014c75384711d323cac03c807f1d121e7c30e881910a5411e03b8f2aa06f17fc7b34ff58c523fd280dc61d0062406a451c5ff1145171621885c4a04f0ac4198501d881e3a6280dc2871f6d3de67bc81fc9fcb0b1c7248f6f1fca3a627fac40f0f793f967968f2b1d42104c2208f291d453e1e7c38ea89f2318dc10b4f6f8c36016401884631edd101e16f8f90858f03fc20382c71d1a088c744822f1d4a185c1148e851c9e00ec12a88431e6a21f47eacfe50c79101e7fa8e4f080e40747ea8097082a107474c901b1d253f5672780491d263a1413582551fa94076028806d00d6019c74c8e8910ea397a80dcea52027185444f4fd588f2110422a8b4e9fa33f5480b42c7858e03fc7e84fe7860628327e8ce4f1fa23a847498fad88aa0bd62208a12858f0bd41138e8920363f44750840705ea10741638fad00ba1f9404d90129fa31ae417a47b19fce3e023d2cfd11ecd0bd67528ff51d260b1c44f9012858f101c1638ea50c22185475387b11d310b1e203841d058e3a24311861d1d321e9475342c7880e107430783391c7638dc0358227204e201c7e38e851cce0bd41638b5aa02f00ec12a8f5e9d57010416381d49a9b01841818e46882f13f46a644079c7638dc75190171d0a012480e806d206e101c75284171d1213648238637042e0d2c75581eea08f101c7529037202e3a140248ea303e23aae305872f1d51105e80e9047080e3a9420b8eaaa09714fc28650498baa3c92823d01d00da40dc80b8e850092025a822c5d503dd410e1cd8eda880f101c80e503b8196115281bd0171d0a08b47528ea304521cd47465027845a01240358fc4a03b3a6407c810501fe397c7508e4f00be119480e501f8c0a07ba80ec83d1d25406e07c8e5ea02f074407f8e4f04d6095480b8095140d405e727825503a209ac5144fad88ca3eb2809c0ff1c9d404602185ff1fda0b1c7fcc8250f2207527fac1051d413fc62ff8e929fdf019431185dc9fdb12dc79f4fd19df63f427f2c5f11d253e4613181ea882f105c2088e931d4a3e447504fd990863f5679a8fd190fa18f27e2c62b0c0a3efe362821703e20d2c0f74fb386da09b2203c06d080d3eb674c8f9380da3caa7c8c61701e6227c7274eab9d26397c22dc6171d55115622a854308b520c6311806504fa118c4184f2980823ca27c5c2910c623c620afc11502be3e92435c29110d53e0e0319012913f227c436483d807a110441e48a18b5a1fb4433483d88fa20fc41e8efb1eca2282326c05f0cc20a043264f718a362a827b4c2b105dd3d5e31a821681cb09242f440e381ca00140714f538dfe2a82765cf651d9535466a8886c9e0317dc04d803d04b602d47808f669ea3169c0df4f49899e050a797c43f1eb93ca625b83ec9e3f0f0c1bf4f1b85ca0d3a784c0691f493c1e3e487609ddb18bc7874edf8ffa1f0a3f0c05d0fc13b2e43d90029d5717c431e887b10322242741c19302813a060a6878489c30c1c2708a6c9cff1b1c2644e7d82660472436c03d10d939e62fd8f3e9cef3bbc1f54e759c8e3fb41fe4e738be213e23c3c78701c11f9613d87e49ce312dc44e47af8c4e1eba60ec4bf183939ae2e18f668f0f3efc3c34e618af239562688e538aa2114a726c4df1841354641388209a9f026c3c24d4d80da3c9a6a5c5a30355232621980a49167351c6a4855a91530efc76f48a388823d9a450cf670b863e0244fceef2005227680185f1008221f444dcefb1e7d225628d8a8a912718547c0489180ba40da442c61703f92206317840890f31ee443bcfed0f8121d6232827b0136188c3f2487184a20b0c3f1486d88823d72418c8310f7102de05b802c8fc31f84311827b10611f9607087e503f920c6418821903f921ae318821690c70bec0b947b78f6e004a430c63708111886310889c828f15940a3485f8c6a3e4242ec0571f6d13e630b84f88a57186c295485b83963c7a42cc7471d550b6603a82d890af014c81b485380ae0c6a423c065204d21161ed8fd0801f0194007484383823ca2420c73d1ea520d623d8f56831b05f40c6419d82fe06720ebc1c103ad07560e081d4831f05f40c7419182fa06421f5c3d907d50fb61ec83ec862b0cec18a419f82fe067a0cdc17f033508060e1820083f3070c0fc43fd87b60ff20fec1c303f907ee0e181fa8ebb1cfc3ae47638e7e1d8a3afc73f0ebd1d6e39f875a90371cf4776474d8e7a1d321fcc3db07f11d3e39e874e8ec31cfc3b047cb90361f2a3fdc86d0ff5203e436886a8f1f203c3c747a7901e)))) (q (q (ReplayFast.packedGroup 6 0x3cfc36d8a0a8017005c006821510d63a2431183db058e392402b8033010a1e843cf8fcb1eca220c3dc83fd00160b8c75485ef0c79002e2c782c71c9200cc77d8407001a08544358e8900ae03543428e351c7207c40268e931c9e17c479f886d09561254005830c802f003410a886b1d12188c09582c71c92015c71d8e371d1a09d41848e670066021442e87a10f3e09cc77d88191eca101c3e083fd05f6136c3988ea905ba009c00b81a902f10b7610a80a3834203c200bc01701460b740f8430985be1cc4754412b842a01bc0398e9902563a9413a800d10d63a2422e8309058e392410a807302560054006886b1d12015c0f885eb0c163a4c2118ea9006e2d6c04287a10db6226a22ec2c71c92188c02b82e105c6399c75480330bde4062217c8830c790c261638e49042a01cc74c812b1d4a00344358e890c460f6c0378e6f00ae03543428e351c7211e418487e90f82021c3d0879f1eca1ee41fe84e909ca053c749830d9df6015c0e180370be21e1479f8f67085e159c23b879710110c261638e49051f3f2c34a4275801a08544358e891cde3a341998fe68257003410a886b1d1201cc74c862300de39bc1638e4900ae04ac8028e8c8257005430281ef049a08540378e6f03e20afc006886b1d1201cc74c8623058e392402b8e351c72171c3a982e31cce3aa408586af1d42021414787a10f3e1e8c230845d1e7620643fb812d02561f040fe82a9097a12c41c38309061a09d4192486b80e221aa10ac2151d4d397e0688140842b085474482c71c92397c3cf88190f06215c7524fed80663fb27f2c04d03dd3e1e27e8f0e8f071ab40064753809e0b02255cefb058e392401884070f5207b412680b11d260f642f88f3f0252048c4a58784880f17ac3058f871d250b7e027860b05da07c210ac2c71c92397c0298215080e0b7a23fc5f3202d101e00682c71c923a4c01b85f101061e847e58efb1e763cd44418f3f1ece400c21b86151d321ac4750831710da393a18bc00d0c6201e42568e930be20b1c72480370c760c5c742821d1d1a1cd43988ea31d523c940068e3b1c6e3c3c29184fd1cde0fe427987530b0a1bc40c48195057e399c085812a862f00343588079095a0b1c7248e93006e18c471d8e3703aa0afc36d8ea90de21d4c18b84291e1e13cc1fcc0a10f050c5e03c800d0c623c9216fc2d70019085672f800d042a0b5e3568ea4851f0b1c72485c701063e243d0879f0f46170c77d8f65104e0fe423f84db09be169c7518529095a3cfc7494215858e3924006863100a6085418b821704e60a3c74280350be6020c3d087a31e6a1fdc0ea8341054d0a3e00682c71c920a3c0268e4f1d26021c3d08efb0d6221b4750428f801a18c410b828f04e61b1419c82df06c60cc41638e4905ae3a6418ccf0f09fa1cd47514317858e3924029800d00f23a6430a80870f3e3d947c084650d623a8216fc00d1c7638dc139828f051a0dfc1638e4905ae3a6426c82b103d6400404342d78c2a021c3d18fcb0fee220c151863d049a17ac0f74215858e3924006863100a638ec71b8e8d05be085426c86c5051e0a3474c8021002a3f147428fe506fe0b5c15e85d903e10b7e74682c71c9200340298e3b1c6e0c7418c83171cde12ac139828d06fe0b7c01784071d0a01340278e4f1d26399c04d83d90be2042c04187a11f961e1444185d10c79101e01782c7080e392216fce8d058e392402982df1d0a00d4203c5f301061e843d18f350fee075415382bf07960d3a16fc2c71c92101c16f8e4f03d64164800c24d2001416e3fb82a29fcb0b1c72480531f8a3a142038fe51c9d3f1630a8fc489570c5c18c800d0c620b1c7248053042e007c00a80791d3218542558e851f8b00d42f99018895738ec71b84ab1fca393c2038fc49fcb18541638e491fca4162255c1eb03de0b7c2eb824b06fd046626586f10ea6156c27986c9023212aa7e8c5f30c223f4282cc03120af014c041505580ae1732006cea71f96220c0064fd3843a3f4a753c2c7010e3922006cea7001a3a943088fd4a0a700c4308901889e713dc279855aa0a33b0431e504d886e3d9a80ec04b03263ffc37b84ad057e3fe479f4fe59f96220c7ea4fc584c20dfa760c8830fdf3f2c043413d85c204f23d8c5f120311a5634a80848bbb17c42ee4695858e038c72440e18c22118c3d8400d9d263a9c0708e990c360b1c724800d006e3e2423180fd1d41177679f8f670ace12542258833101103860068ea7058e392471d8e3700e63fd475080e10002015402b8e6f1d12021c3d08efb1e6a3a4c34a8e850bba01340278e4f1fca399a34acff51d42072c03983e111461a547278e67013e3b02070cea7058e39240708e67006601fc3cf88190b9a3a243d08f351df600347fa8ea100e638ec71b8e931fca393c34a8e85009a177234ac2c71c9200cc31485ff03aa3fb475582cd1d463a347548413044a3f1a070c2c71c92038c753800d1fea3a8403982c71c92020c3d0879f1df620642e68e890d2a038472746958d2a013c74288a31d251a5671d8e371d26228c74285dd84423f122e6c61d0bb9038607a800d9d4e0b1c7248e5f00a60a040068e8d0b8e173440c8f650f5a0274744862b044a1a5407080990136393c3308e9900f2136410b8319053209043f781930096034c21b81031d42020c23e88270f45) (ReplayFast.packedGroup 6 0x42266598caf0bda0d9c1bc826d030a0dbc0c38c93052a09f48438257191e072401683e1193e019427c5087830a061c4b0895f0059421612b8c8ea107061c0c28c9b0c22072c840802d07c2176c64f81ef043e18f46218883006e01647e6508180924144621507f891e25a283ec2e303d941ee057818ea0f319ac33985e8a0ef181c26750758ac63b5c3a74311874e0c441e79073900a2052838c1cd03960a4a837c16302d200b2836c4850cee15fc250852120ba133c2d986dea0d7162c39f817d0aca1fb2834c50f0a261284297506789421484268429b85da0a6a832c2470531418e1f184508897158422546698ce219a42f450618dc21b9c2f4505f8b160c5c7a685ac862f0ecc18b505d8c7e0ffc20f40cf819e065a827c5510a961432816c19d20431f342d6501784060a5a14dc60b03e50a5e14d836d052d21062b087b51081400633b84509ff7080c0acc15905293fc607b82989fcf1b6436d8c249fab158c40d4fad895204720cfc59907721c1c0cf4f97877216643b04f8b8c1207ba3f8c11f0fe13e0e17286ee8ec71cfc38082ad1f2e1d7a0cfc1550ec63adc0cf4f2181aa3c827b5c60903d93c5645883189dd7080c14a4ea98abe14742d443178b160c5a753c56d1081112e216844a9d4b196c2134ea3841a3e9a750c3e907ce3a663c588229d2719d433685e89d1b0eb444dc59111353a261d6875e9d0b22bc2604e81871e1b743a643098b260ee437f8309098139ee06180b9005939e60ec82309ceb0ac41794e6f8df205241994e678b320c6272fc4d30aa2115a223c42d088d393e0fa831285a70e3c169874c9c931a841e382951c7701c414c4e3991621d8271ac4a5023921363e5884c91371bfc3af4855872a15c432d874e9097076417848098942142a3f8c6cf05e51f7e21684768fa701c401647b5915a203c2d447978cf6032c136478387721d7c75b819c8d2b1a343b042d39dd60b4a2e3c8b509ef3af440d44e986e609a20c8c0a7032113962b486d70e99130636b840a897b3b843a644ab8ff622e222ec84b0981101e1de829887f31c1c3af431987660c5e380875e861b0ab400843099dc21d7a16ec0ef05310b1e42a88b8851f013c0f5427582921be4198421584060a4a0bcc60503d9055e02b8623010a3dac1fe41198bfe405a084c605009207ba071ceab01331f64043400b8f06002a007c62303f900367bb9016801700341638e491d4a09d4742800b00a2015402b80591cde3a2474c8fd30c620c64746400b801e3a6475280991cce038c75082c71c9200cc8278fcb11061e8479a8f3b1df6002c74985f11ece3cfc4369003086e393c30b83171d11038e006821501460b1c724840d0611026613a8e85009e08540078e9900e600343178f0f01463a9471d8e3701c63a3439a87311d463aa420684f70a42182c17687df205a046401385e3086a026422a40e3858e3924071828f1105038e752800b04ea3a1410e8e890c2e3f52007c2c71c92038c00740999cbe07ca007cea50c2a0f6c13a8e8500160854006904f0f421e7c40c8f65206a0ff40bc8f831d46003c4428e8900e20a4410e82891d1a0bec3988ea9042a02640cc81088133235c07889ef01323a02007c2751d0a3a94827879f02f2206410a800d02ae0bec1448e89001e3a3422e83d506910a260388f8a82af09d47428ea5209e1e7c7b2861502f23e0c751881907fa3e0481a87a107b6002c10a800d0d0a1f047448071043a3a343988ea9051204267fd81571cce042426587de851309cc06a81990dca05341da80f10fa602643f88785038a0a220bccea50c2a413c3cf8f6507fa136c40c82151cde0b7474487c1110a0bec13981a102f10c2674980171d4505e60378e7b02f10b7610a806f1d4a413c3cf86151eca0ff426d800d1f160a4416e802702c203c216ec21500de1ed216bc0351eee11fa13ac2c71c9209d474c80591f8a3a9213ac21504ea03d472742759d4a003410a8073058e392401a81d1001611fc11c82350fba3e2c7e5831d01060154737400b858e3924006821510d63a2402b800b1d0a00d404187a11e6a09d47278ff1202d09d607a8214832b185c095c5f30c79028e0398690801704ac1638e49001a08544358e8900ae002c74c862f0d223c3c0518e6705be3aa413a8ea50bde0b5c20685211d263a8401b8fa1058e392401b84fd1cde185c00680571c7638dc4368f671c9e10dc1fc900509e63a340ca82e102810b5e0518e6705be3aa41638e49001a08544358e8900ae002c74c812b0d2209d4752872f1d4509d61638e4908263a4c75180371f423f8a051c00d1d260b5c1638e490066003410a886b1d12015c30b87b0802f00cc81083291fb9002e006821510d63a241638e49002e399c01980a300160b8c7548275058e392401982c180ae3e82005c00b1d4a18140f8804d1c9e3a4c00686af1f5a3a8213ac1a91d25028e1638e49002e399c019800d042a21ac7448623025609d442e82730582009c05142c1801a08544358e890c460b1c7248057002e399c01980850f3e3d941fe84db10321f0417d8275025606840bc41a9897e39e200bc00b1d4a0034095821510d63a2402782c104ea045431182c71c92015c10a81a10f6a3c5426d82fb1ce9002e1638e49001a08544358e8900ae005c0058e6705be0b8475485ef1d2600dc04287a11df6)) (q (ReplayFast.packedGroup 6 0x1f6a004c37906de0aa414a803b06ce09b42ac854708b2013c139802f00121fbc30047f985463f343fc48599a3e363c3f9c31d1f751fbe04187a10f463bec3fb82a304b6326c64385f71fda06a47b38ca7196e163c8418cab044218ac35ec4191f8d18066598dcb04b611145a781df040608745cd8b9d067a3692004c005010e1e843d18efb0f521fdc0048cb30c02372a004c05500b20024151825b1936321c64f85f71fda18dc7b38ca70d9a163a004c64f1916347c12d84450011159e7db842f85461fbc3fc42a986ce0de413685671f6e24a45ca82a918a610bc3f98d3c885f159c5ca82a9085e314c1b3837904da00ec4948fb7005e061c0c18859200e3c6468b90190f461fdc5d786bca083163481650199f6e00bc2ac854f0a8e155482b807f198601644598ff508ae000c2218a2a9a2f00bc62982391aaa0c7468b805500fe18442f68f74a00f183c31b862b1a8e355402c85ed203121660c3818316960a0435ec0f11985199e07e8c46855310bc1b3837904da159c494864f1f6e17e40e987db1112199c22187f7175e0aa40c381830d7a03c466a46bd879606040c18491892206fa217cb9506ce0de4136803b0ace24a47db85470a9e15642aa8859005e323c62185f91ebe1f5c40c9007085e4154649442f8c9e323c2fc802f1ebe1f6c44486671e6a21f43ee8fcb0fae070400d801d1f9e32ac3158c9b0b1e0f6421787810d7a191c2f4442f8c36327c7fa842ea00f0d9c1bc826d030e060c8428b4a972b0d9c1bc826d0076159c4948fb7172a323c2fc864f005e3d7c3ed88890fee199c2c780fb175e320a5cac5470ab200ec22c836706f209b42b389290c9e3edc5ca85f903a61f6c44487f71fe6199c2c78baf01f633325d7c28105452e566a1897b888a24d60478b4e92533edc65985590a8e11646e584451455159e1b3837904da15642a384590ace372c8208cb28acf151c2ac845900760124017836706f209b449489351936310c2fb85671926085c307862b210232aa49ac1870306096c49a8445172a25ec0788f2c92f72e542a7836f042e18d43b48bb50d1a2eba49ac25b18be24d46b582170c6e18ac6d98dc300b217b4829493584fa2d2a494c049005e24a412d893518be25ec6b587f384fa187402b82a30fe607f24bdc2211b8618444b4cec12019251e27d8330926b11142fb888b9fe6222c79b8f66925301240178c9b188617dc2b38c93044232ac30890808acf061c0c1827d0c3a015c0fe87e91f9603c4217d057190500ee1b3837904da15640c2836f0a8e061c217803b0392074423b802d08b2159c494825b20fe32cc6499089052a09f4655864912f524a61f085470ab211641bc818106de32bc7168dc71bc224d414a8d7f04fa25fc0578928926b186c01e821f044231cc70e80590f61159e1b3837904da151c2ac8459085e0dbc41c8567195e38b46e384411bfa24d484380fd053124d614080fd19bd159e1b3837904da151c2ac8187030a00ec22c81c9005a0744217836f20fe0a542b3403b885e0d9c1bc826d030a0dbc0c390071f6e20e401d8299052a072c01689351f6e06044928caf1ab202b44a3403b9f6e06140c39087211e159c7168d5904fa00ec6bf81cb005a251e4b489471c39159e8438187030603c40c281871e5a072c2b3802ca11f421c0c381831966421614080f119053ede7db9085195d401e2ac854708b13ede12a825b1ab13cb6796828104f6360a796c5590a9e151c2aa8cc704fa3ce2620c187030603c24b0cd6b04f6333223bc185030e2582217c42f06ce0de41368559030a151c0c3847704ae096c64781c9005a11641f085db03de1ac42c789a112df0254324842292db061c0c180f104e63eda4b0c1ef0392176c016447786ce0de4136908f085e151c2ac845908ee20e449ac0fd0b1d24ce1d583ce907306140c3896b12da00b22c7c58f088610fc64d458f994611146db447786f206141b7818703060a4c8438567005a25bc499847712d5159e0c1897112da24d423bc0dd199a1114641442f86ce0de4136908f030a061c217802d1b8e0d9c1bc826d1afe07246ac8caf04aa25142f085590a8e046422c87d712d620642208dfd08ee37847928f2d012a08d223bc1870306188c0328476885f0d9c1bc826d211e35fc6578685030e060c1f08dc71bc200f43118065085e356412a85ff1ebe159c3eb442f9afe0f846f080650c46371c01e85db030e060c0f7842f1c3a08b463980830f3e159e40c8477863610ee0fe900719bd10be6bf83e11bc201943118dc7007a31041bc817b03020dbc2f8842f1e6e20bc79f8f6710da3e041fe8567087612542c787ed107211dc06a827b052624a40578960885f188c217508f8ab206142a38187039600b41f085db08b2423c6578dc71bc200f48498d5903de087c1108c731c3a425e02c90958c2a1ec2849cdc7007a09544b684411bfa25a4846c6af1c39251e6e385ff04aa00f41f08de1128e089c8468c7292d30f846f0884312d2251c3ee80951f96403c639508f8a8e156422c83e120fe095c2fc896d211e326c64f8043212632ac30a8fd8a127151c2ac845904ae25b4848d08f193610fc3578ca2a11f111422186b11b6d423602c800ca0ff176c1f0908d04b625b4222844320fe36da846cc9b193e323c2fb81ef043e08846218cab006e0164845c6152031) (q (ReplayFast.packedGroup 6 0x1e843cf8f35103217346ae81191b950aa62e48171195631bc6fc8d7b1b86015c018844101061e843cf8efb10323d9c2e1885303fa0aa466d47db9f6a17322e4c171159e31bc57d87db091e17246558cdb1c422d3c78e8d7a969f014c80d4afb82e22b3c57d8ddc963b1fcc6964afb82e22b3c3ed8e21195616dc07e8cda959f1ad4003497b9926360c6b785b7198d24a614a8c4090e700c401b8c9a8fdf186c7c447db8d56001a2f1c0350062323a2e5c81910a6336a2e4c37906de061c0c180f11e461ef22ddcfd70cc2333221dce111fae36f2154c273188105c62dd843b000e1a443f78171055112066d9864d1a850aa6018863b030e060c2408db31b6e18547c48f6f08ca372c66682a9169d12060188481212e37620b8c5bb000e10ec34887ef02e237cc6de8481972a21b20b8c007087616ec34887ef0fb61aa40b88d5d0006184444f8d4282e31a4400385bb08761fbc35483e1006215640c281810a8e061c0e4802d08a6013c2408dcb19f21844439863d0b92172c2f78dcf0ea205c42f18d1f00aa01fc08587a112521e122f1c60903be076c37785e30d0524a650980ab139d21ce018887d11063bec7e5807f02e221ca240c031090221f44418efb1f9621b403f81711a4d12067eb90030c1e184c2408e4090e7349c4368d1e8fb7095423f82d70fb6014c02a87f7054609cc0b88c41197d1fbe65387ef10e6323c01a89291f96220c64d8fd70d5232ca439c7ef07c206140c381c90c1200b464d802f009e321c439892980fe05c464548738f423f2c77d888303523f5c8018cb71966184c30b86511976324c3638f7a8fdf327c30a805919361ec601b87b08d231adc003464d80b23f122ddc0070d6e163c63b861118be310c44f8c668b6f026c238864c8b1f1aa4003448189f63c3a230c4fb205d10ee21d8515000e1cd439787290a8e15546c78dcf08c2374a21dc515000e1cd439787290876151c2aa8c5b18f631fc230c60702ba1b1c3a88f8309a110ee0038087006e1ca439785f10f423f2c77d88831e7e3f5c25686a91c82057471e441b80b20ff220cc6511ef505c60c2818309fa05c2207c1e504cd07b60c28181027d02662df83d5037d00ee0c28187205100263c885d2800f002401d800718e601246ac8dc7195e00bc08c87dd1e6e228c00bc1051bf9001e004836706f209b401d8dc70a8e156422c8caf005e02646ac804f1a0e001c70e801703da378420c8e2d1fae103c43d8637103241546bf441998820a4458e8d7e881f184444f889d1bfa12dc3de840d1c1907b60c3818300b218540418fcb01e225b44418d7f1fae0a44716401780120d9c1bc826d0076371c0178caf0a8e156422c80991ab2013c0038e1d0be2341c66f805320b2005c3d0879f1f96383477d88191eca220c4368f3f112237f42568d7f1fae38b40f685bb079a37841fe84db0a510f36206869083db184c30a8e371bc213ec2068860800f371c04c8d590c0a341c03e80870f421e7c3d18efb1e7620643fb8827035238c400381ed1bc2103c6bf82210c56085c83e82731b420f3432586b908410f360c081830a2a3f1c20c8dfd054e20f42208465090211841e68acf16261594816440f830e060c3118853087507b6302862903da104c7a3864b001608841158d7f011236820f6cd071b8e06042a385551c1a134479484b7088237f42078ba7015e2bea003c605000e016402b80551bc235fc69882210b6e07b470682bf10e5026608c87dd1f96106c70e8099201e378220dc1190fba3f2c82c80831fa2337c02b8e2d18820a446bf409982321f7479b8fcb20b2228c66f8ff51bf901fe02a807e801300ec1b3837904da002404c858f08351af604d80b4883700ec004809906ce0de4136841b0ab2151c62f844508b200ec004809906ce0de4136903f0835163e20d85590a8e1164082825b0b1d106e01785590a8e310c024804708b2326c7db8c8f190e106c4948caa8b1f163c515441b8bee210c3ee8f351e6e21f47978fdd1946329c20d869104fe327a04cc009007600bc4bd86bd193e1fbc65585ed175e02645ce4baf805e013c64d8c87175e18bc792840d194e2e547ee4baf9936328c7978b95a016209235ec97b001200ec0178b9519062ebc6558625005e2ebc655805901061e843cf8efb1e6a20645d886bd0442324c311831a9763323c2fc8b9c8d7b00bc0278c9b190e17dc7b38fed0352163c65386bd196d2e560178b94973b3edc7af8c8e972b01640c3818301e20a445d88c9292f7002401d802f0fde25ec5ca8059173a2ebc66d8c41052235ec5d8c62312d92ebe02c85ed21152e765ce81d31b852e762f686151eea41625cac02f172a096c6ee8b9d0f421fd415182731882415c6684b9d8bda3bec6d98b9b888a3d9a5cac62f091e3c925a7cdc3163a35aa4bdc58f0ab2151c22b87ef00fa00241b3837904da25ec0834b1d80ae185c4b6497b81aa096c0c18b1d03022b6403e8187174a10a428a85bf17622eec0788565205a1a841dc8bb49253424451548879f423d9a3f7c6ad0011159e0c3818305530a4407841d3888a3c02004c379055209cc01d836704da0024017856703a6310c0248c9b1f6e323c2fb87ee83a7096c15187f5110e3cd47f981d318be01246a145678ab2151c6598c7704b611644bd8dca80130aa413980090acd1fbe7af8601a0b6) (ReplayFast.packedGroup 6 0x6040df83cb00760f6c621809b00a20de41b3846f08d611c463b814518961aac0c5826d18e61fd412d895d0161051600a81ed099612b462f8c7b007a17ec0a288210fee062e35582a504b631ca0a2cf3f18bd02c63d48479187605ec01c8785028a02c412d86ab18e50516087818b0ffa292443285aa827b0354083803b027a315c03a8c4f09be14542a7855507e6142c621837906ce060c0a2828118ee1aac1368c7304b62c8c06e8bb8828b00ec09e8c5700ea313c28a854f0aaa0fcc285814504b2137c621837906ce09b4639825b146109661bc80d506de055e3558298828b00ec03a8c4f09be14542a7855507e6142c2478bd6827b00ec3118c430136014418d87e50fd21194238882f18ce31dc1fe8ffd09b631fc3578c6f0e5e39fc63d40f189be055a05ac185030200cc2f1813d190d00ee348803a8103010c2ff80810231024e30a900281033bcc7b3403b8b1e020407881850302117c01d8223043e024c6478cab1966326c64b80430be63f5c43e8efb1e6a3cfc0ea8f5b095a0afc64380470289024e04080f108be00ec10f80b501260c0412c82a902ed0c062ac808101e2151c0e5845308be00ec1b38379043e099c05a8007011e119a049c1cb030a061c1f08637005a024c79240b5994638046fc8fd1000500ee22f808101e2072c0c28187060200ec6518df9016a0f847c8802d04e6012400183298c0211fa05ac03b1c0202046518dd90b6e03e466a403b810203c41bc836f016a012401d8328816b0204078845f060215642a381cb08a6001c1bc836704ce119c05a863701223c9205ac5590a8e114c5a880b50b92110449a45c99b66118c6e54467830a061c01688390bb61794341897108f61ddc4b94301849a172423383008b93012423b4467839609640c2818708ce05dc1f0802d005e011c2e482551aaa357441ec611113d17260c08c8f195632cc64385ff0c2222747eb84b710fa329c79a841503aa04a4566446784b206140c383f3055202d44ab8b6d012200b2154c255088235546ae8d510551117e04080f106f20dbc113862b0653085c07c82988603328c12a800284b3119c64d400588c6110400240f1860203c20bbc5590a9e151c2aa8c9f04aa22ca078c45f01e2001c2e481771e5a1a9c12c832908fe1f7479b886d12c10ca666d827b1af5096669e827b198505de2e4836f06f20a4c1b3845f04ce06040bb895f124e02bc7b1897c82ef03c41b78379052605dc0408559030a151c0c3845304b20ca401645c986de0de414981770102327c6498c8304f60f840c28187065200ec0168f25012a2522194c091011e2d4a0bbc0f101020de40c2836f030e0ca4180829302ee324c641846504f62d5c4c0808f005905de1b7837906020a4c2ac832906ce117c13380f10102151c22985c9088220f40bb8255126905de69e817710ea330a41ec185030e00b441c89af04aa1a3e2328cc28b93350c6668d6b04aa119413d8b9689770de41b7892886530c04194446784aa350a194c379000e15642a3845301e20dbc194445f81e20204003855906f206141b78547030e07240248453005a0964180832985260ca422f8f2d0d4e119c6638d6b08ca017c41e44678c4609ec666889f19b5117e4bf8983088210be2328ccc8653324c641832588ca09ec4c1430181f2020212cc3e10102327c6d9844101f20f846b7837906de0a4c668827b12fd03c60408185030e03c46ec83e104b20724024802c84b335cc651808106f20d9c1b782670006095407c829319aa09ec5a5808f210d03c66b9808104b2328c003862300ca061c0c180f119aa026c3f284710d52380212cc37906de05c607c8292816b0c0464f4005807a11f441e883f000a1ea405a408184b205c42e4885301010c062318cb28553118c23e40818ab206140c08547030e32ac6378df91bba00c41ed80590552020412a8d550392114c2118dc315f226744d080a9005a013c681868f1df61e1409183ec810332ac6378df91bba0aa402c80310ab206140c08547030e0c046aa81c908a6108c6e18af9174a2684016804f03ca340c5f9812901020ca41f6430185520164018818703063dbc041800d1c421e842e187a90d7a336c4b680f1052235ea154c4411b8509660b885c910a637e42c78e2118de30fc6558187030a0f8415481cb005a00bc31b817b1b8611044518d55009e340c217825904a22b3c69680550d2e020417d87a10f46136477d8827043a0fb423e8d9d097612bc233845f06020bf41924acf830e06141f081cb005a00bc6558df9114635540278d03088218dc04387a11df63ca47c38e088d2f015408580810f3e40d434b442f82e20aa44298cab18de17246fc8dc30882061c0c283e1039600b401788a31aaa10bc2ac854708a628aa217c187030a0f840e5802d049a076c7c88273085d214e359800685530aa400386a710a6315c2e482a906f20dbc14a8c7704fa319c62185590a8e114c62f844116aa19245e848538552001c4298c9300ae21cc041879f103217343538cb290a7172415480070d4e00c41f08185030e214c0e4802d009e2b3c02b80830f421e7c77d88190b9a38046e58d0b08823ca48128e10959f214c0c3818507c20724016804f0c5235cc6b58cf30882021c3d08efb1e52408c6bb48538062214c6b98d6b1a7a228e08c8ef31145214e01880570106))))) (q (q (q (ReplayFast.packedGroup 6 0x3d421740f1809a012c0c180f10f42020c02c805700aa36cc67e8d471ade348c2f880e30fe6364a078c4811e6a3bec00385f11e7e12b484b8cfd1a8e06a40ea8de9057e181c04386f31f961b1c44190091bd90266011809901e237946d981199d823f5a078c0590c2a3e240418fcb110603c40498dca81e3001c23884631fae1934078804d090103c604e8181030e333406980f704ca000a04ec44f1b6d02660038181030e000401780370066372c6d9848119f2099414d80d31b9e113c2f780e11b6d00c602b8015005e25b2011c03b00a2008c03885cf0132324c01880831f96220c34840998076008c03885cf013a0464439803b00a2020c3cf8819110a09f401d80510c2e01c40378d3501e2401404c8da4823300ec0288cab1af6388401887da804702740118ddd0b9e327c6688de520b23f2c4418fd71b65008e011809d0076014408c861504b205ec01880831f121e7c7e58f6511060b5c23585bb19c511ae0288075197e21146758615000e182401286511ef6180431e42d788ca11c40498db7000e1aac6e5417b8c2a05ec61e8c83010e1e843cf8efb1eca3e041fe846b08de119443985dd1935096601d8051000e09640188c83192614ac3f08cb30d56328a12cc07d007601ec30a80510306020c3cf88191eca0ff426d825905ae331a12cc03b00a2020c3cf881904b10b5e43187c084b318547c48465000e22444bd86ab1ae505de21b8f5c8233001c66d8cab0b6e1aa47104023813a00ec02885e301061e8479a80231bba05dc4218d46804700ec02885e301061e7c7b281190c2a3e24011864d04b1008e03e80070d5619343478022823300ec02885e301061e8479a8d55195604646e14259998619846ae40b58d56001a04ec03b00fa01cc083803b00f2027402880070d5602d46bd8d3d05ae324a05ac03b00a202d47108d5d05ae32ca05ac5e3007601443ed409d807601cc03c8051002a01f40038259046e199c355809d19c6336c6638e731999027605a879f1f962064441869110ae027471046919af6360c7eb8d6a8ccf01f401d8073020d18062f786c719cd173e3548006816b020c82c80b484b300ec00a80070c1207bc126807300fa096408343259e1a1d3a06fc04d01bd05161bc836f206638ec28240df8c1209940f7401781fe00ea003cdc7000e005c0358c73006e01c466f80791bc201440a28dfd01061e7c7b286611c5a037c30a908c81bf001c00b80791bc201c466f806b18e600dc02880830f3e3d943308e2d1f96220c0a28dfd0d5e400c70e4017800e01446bf801718e600dc06f8de10c460c940a28dfd029203f403d40df9afe005c6398037000e01440a28dfd00e601dc66f8d3104f6020c3cf810301be026c65743259a6201bc0598cde802f051400b4007800e05140818dfc829f06140c381cb00f200b20a2c3251ab2371c2ff804308f2151c2ac8451029e337c0a28caf0302061c2e78c7300a6020c2e487a1049a3bec069804b1a0e038c7f68da11c1a02660c081830131173e1bc83670302061c022826901a517262ff80430b1f3ddc7af4325828a32bc0c28187039201342c78d7f0b9200b46e383e11bc20194311832501e631cc01b896c864b05146578187009a06142e481c9005a0f846f0858f1afe0de41b78cdf05260c922e4c5c90c0234c22e4c5c91bc2163c6bf8149029e173c66f46018b9237842c78d7f00de1f8466f45cf86f20dbc06a846504f601ec149808d17a51726028858f1afe0514657804d08f215640c08547030e01b40398c7319be371c228803701a6093413d87f88b1f163c028807100d601e466f8c731bc2119450a82211c3a18547c6458f828a32bc02681c908f206140c3802d07c237840a78cdf08ca26942c7821f0442108a2c7c187030a07240a28caf009a00b41f08de119be11944ab414f828a03d46574145814e172466f86010b9e163c63985c919be11e405386671c3a001c018805701061e7c7b288190f4207d40e185590a8e029c22b8181030601cc0378de11a6205141ed86230f820ff41158155029e2c4c55e80ab0f09199e2c78c730062015c04187a11df621b46e346019afe01c401d45cf9ab2371c2c78c730062228a2c7c5c919be029c2c745c9814e172463985cf08ca378403680068b9f173c6bf80d508f215642a380a708ae0de41b3818106de09b4149827b15ca2f640578b968b9f172463980a700d6001a2e4c0d508f2029c03e810681bf070c3d6881903fa07e406f85cf02961dfa2dec5990339163e033800689bf01cc6204477809e11da078cde51a6a360c0788e10892315c41ca874e88cf1b9422fcebb079d0c065b68b5301ba2c42154c0791f210a962b8874e84b30d9c1bc826d007601e403980510d56096479680310ff1096601d80511926062c65941459afe34c46f08da10c464012058c03b00a2310c0588c4700e2051412c8c7304b61ab462b818b18ed0966359814483db1a9c63b418b84fa3f042e64145807602c4623807318c601c462b8623188631bc0a28c67113e317a0a2c0b10ccd04f63db812c8163035405886b9020d02c601d80b118c601e462b827b00a206040c18c6f0c2e04f444b83cb092102c606a810701620a0463b8145188502c662180b106f203541b78299027a051662f86ab03a631ca09ec0d5020d02c606a8107148604f463585bd0306) (ReplayFast.packedGroup 6 0x31bc0ab8c6308ca017c30a8f811d96317a0abc0230036005c05a8c6f0132311c1f08157029e315c22d8c5e82af31bc00a8c5f0852116c78e8c56816b001c04c837906de055c00386b502ba006c00b8099188e008c63580b118de02d463b82810c22065463183e1029e012c62f8e71189506561f98471084a2f4a0aec01b002e0264623800718ae017462b86ab18be31dc73986b518dd026600d801701ea02c2011c023002f065403680168047001c00d8023032a317c2098c6f0be20f8404c814f005e02c40258c4b009a314c14d8c7b0b9e31dc3088fd7113a21f42568f3502ba075204ccc5f082631bc62b861708b6400c623887b00e6206404c862f09be3c3c13984fd03fa0184627409980e612ea011c01b01620654003809918de03d40118c470162040c63383e106f20dbc0a78c57052609ec3538c7708d22f4a04cc01b0162317c0ca83e10132053c62b80f508b6311a04cc5f1002a026443e8fd70c7a31dc309888109f631fa0cac01b060202c40818301003609640ca80b118be17c4631861518ce18f443e887b1eca0b5c04ccf351df617c40c0802f0096013479f8c4b18a602640ea42d7803602c41f7805105ae3e021f7c3ef05af119416b43018602005a1f7c185030e268c4d2802c860309641bc836f030601ac033829307de0c0466843ef820a01ac033854f0ab2001c2a3855507de335466388310d523ce21f7c25906de01ac1bc80670526060c180c08b060106560ca801b18de04140ca8ddd003631bc6fc801700d6019c6bd87e119b50b36032852a853706a41668ff884b3065400d800704b20a6c6318c6f18ae01941f786ab18be39cc63b43ef8536065421142d781ea311a14dc0ff011a00ea12cc25900d6005a12cc195091e108a0cac6b3000d051602185ff1ebd006e00386b30035049611080de804b00947c240e39eee038a078c4630fdd038e2ff8eaa8063155400a80070a9e08941f786a7028a14347854023802a3caa00dc01b1b8600dc0718d7b024a3774011862300ae020c01885cb0f3d008e00d80e31af6015c0118dc3006e01f400380f1010635543d0860901be09940f98efb046e0b841718d0303523892092c01b01c635ec02b80231b8600dc0038181030e049400a807301e2336c0418d550f421e7c1328efb1032034c18d84371cd504961f0801b004606140c381251aaa05ee0e4804d0059049601180e3003635ec02b8dc3006e020c3d08f351df601f40c081d10bfe03c411a8f3f03aa012c6818129139d038e00d80231b86060c09283e1029e012c0268d031aaa17fc071817b1b3a015458e417b8036008c6e1812507c2053c0268d550bfe012c6818037000e020c3d08efb1e6a3cfc0d481d5095a38940aec2bf0ca904966e18037000e06040c38ddd00b204946aa8265009a034c21b844f010637e43d08efb1ece03d42e18cdb08ca3e22092c0591b8603c40258d030bfe016401b80070306020c07187a10f3e367477d8f351eca3cfc0d481d5095a389415f86070de61b1c7148845163903c66e185ff006e06040c380830b921e841268efb209a034a04ec05709f1026609489da80370264011809d01e20054025804d003604942b3815d0be23b047eb90031aba342c30980e31c82369418f8f9b04e605ec41088250fee1e4415381d507963cca0bdcfd70352144471e8461087505760c18d4319f217cc6e586110c7a21f44418f351f963d6c03f8858824b013402583e1000e04946a18cf9199a17cc02980830f423f2c79a888303aa18f416686130c22373c6e9817b1b950496026804b024a060c4128efb0f4e21f4041900300a601543098cbf19d60cac7dd4125824a1e8404341259d823cd42f88f3f095a001c8018613024a33bc68981d5057e1b6c68786070e3d049680186130ba23f5c2f88f3f095a0f8400381a90a22065409280071c2a057470c41959aba35946b0817b8ca21b1c3038f7a824b3cd425685f107b2001c0ea80e3025204940bd8da902ba36b20bdc17b19d61184673417b8302060c4e680530f0a035c4ef401b810e008c078804d0096006c04e80991f96220c0bd81951f96220c3d08efb07c2001c6b5869119e6194431781a92006361c30986071b161b1c2f441959f96220c0ca417b9a86135469e40f1813a02641f08185030e053c078843702f6096404187a10f3e3bec40c8f5d1a8635ac0e48857005a01cc6664259830a061c0288057005a072469e417b80460274078809907c2053c0bd84370f423f2c77d88831eba06546b540f181320f840a7809d004606040c380d3049a03c442187dd1f9605ee041805700a603d466340f1800e061c0c080d304ca0f840a78d3d00ae185c041879f1f9620644418857110a400c078409d81320f84011807d000e00bc01b80350066053c04e40f1999a09cc26f409d9a8633e430480df04ca07cc17082368133008c0038099013a00bc01b8033090233e4304826503e60a6c1708dcf0e62363a04ec17b01e2001c12c805901061e8477d82d7086e3d7404e42d780b2020c3d08f35000e06040c380d3049a099442186ab000509660038181030e376422780f701a63344126826500a6351c04187d9108505ee078817b0f42020c02c805301ea33420bdc0070ab206042a785470aaa061c77d8f3502f63d7421b80d3049a09944219097116505ee6d986151f12)) (q (ReplayFast.packedGroup 6 0x3af476382cb0815337e30186ee99b70f942674c07809a012c1774c0599b630146034cdb8e021c0c61c48039006204266ac16702b933461cf8c77084d3336179804f05e1331e023823088d70ecc23587c2998716641dc819a997f0e7c374857b084d16f61dc85bc88b315e422c855109ad32ee13a8810926b24d453f40bf848e02fc4644cb7879e1f2418c4cb38d0a035414b4caf8a4212843ce4af995f21d82655c1cd03960a52653c20d1d4601bc14b4ca3873a1f6409c8c7e993f0bbc63d81ee840f081c14b44cd8e8e133264dc4a10a42325e2bc84ce988f22c4623873f076205fc75c88b10b7a0c2c06a801104760a62649c4790d75323e0b3816100590c2e1d9859909720c2c0cd4c3d987a1f0a645c8a50b2a3c523f8c7450fe11b1614c82930c621b12174c57905d1033e2c0839d019d321e16384ec972f0ac41e08b9699071ba44514c7f98f63f94177424b8496115a13ac59907723ae4458827498f70bbc30582f28f070ac43c14c7785e218244304c7387261392637c57f0cee109a401c8b109710a0e1d788b110060a0c0084c6b8b4206aa633cec50815318e1588b9698bf16840b581aa8d331e6445c466b8d3219aa62dc5530a8a134262bc5a31d9d2fce3128bf298a73b541e743ef8b260fba627c63f0d75312e033806b05252b9637c814915c9311e3428f9698871bfc2e84c41872a3b1a567c3b90b322b3c7cb4c058dfe30125cec3b9173930fe158832c987b165471c4845872a21125d8c0a7176126761ca8571133930ee32085e897e7189c3b44bd9823e0bba5ebc6270e312f4e1ca8ec70f963a125e8c59307720fe40aa8ace97770edc44d4bb585b60dfa5d8c79903292e7612082931dd203543428b9d0b792ebe03586c4974f010c80e4b9d9d6e3e5a347c6750d1d2e5e0b5833096a322c45a847d98afa1f625abc56d08861d3a5a8c69515452d3e1df8241073607641a2820304d23ba43538232908b3b1c205811f10892cae2bc8e5e8437168c1e4821a96470e243a64b1d8e261da229dc53b0ebd2c4e1c3838515bd1d762a38ea5000d0a0e141875c8cd719ac2e24afb83b209aa351c6a31e950a2633d826a8437086c14487dc8d2b165434a4af98f5a22ea572c4b9159f3adc0cd4275897209d40cd41cf839e216255ec20f1dd126061d68980935f3e5c79085bc933b1d3c773819493071d1c122837e93032294457897f88d61eb2429c0d110a525f636785ce92f7029c7a1435d85560042141c35d05060c4a4b9c18505663b2209ac571072a25cc0c640cf826a033a4b9cee7081525c6269896d8d9e1d323f3c6750fcd258603a821692bb1bb41794949825e04d40164935867e29ba494c57908a1249e36788a3873a3e7a44bc4bf113922161d483ab1655216e1cd837305b6099a10dc21b10b601c40ae42898512216c03a81aa91030dcc1b2837901c921d65588155140121ce1b9836505e1218e15a865890c30bc4179804f03dd2166159802c8d5f15e435784ce90af3ae40ce48538b02065a425c0df05ed211636782f68fa71c443e947f3852a1fcc14c424b886210cc125483f878e1d0c388870b01cb3b74072837e90730eac1d38b348ff33af40f647f380e21b123f8c2b506fd1fbe375860c8e3b17642ea871c84df09bc17b47eb86fe3b7412285e88fcf079c13547e5804e05d23eec5a307921da23ecc139032d1f4e38585e88f6f0e9c76b47ad8f360f3a3d4c6a10c921aea3c4c59303391e161d080d104d91e0e1e0837e8e3f076414d82ee8de7055435ac59303351abe2a884508d570ac42e7426f86e609ba348c1d904711a3e1cd81e70ccf090413446558d361a7c2f446518e7e3d3a300c6172019178e1c490748bbb015c042444b88f6112a2e8c5990f05173e1cd884a8637017418d45cb87be1f9a2ddc3df0fd5127e1ef849e855f071c1574567838e1e2211fc1c5047d13a61c884e88973166425c43f987660fe20cac395032915660219036801f0194007452b8ad23a020d4c041035114160318844829f0f840a74109845a042227ac07910c113be1dc8eb91162166425c819b0df2052428644e98ade41ea271c56f079e3b5483d44df8b32229475c88b1033a12ee1408f9689730ee43af4481872a15c43e28ebd031a1fc4205446f84063e9a1fcc59107f111ae2cc8eb91162066c183875e88c3162c2d6445b8b1a146c0aa84ef1d5a14cc810444f87360604063834b0a8a065a21dc5870aca16b2217cca9194e156a1f7c4b9033504f604d803902790dbe2d683019e9a1d7a10ac3bf04290b5e3e885ae85370dcc1b181d904d1027e14a8299013e1f4a12cc39b09d20bc20f6c38909c906562b8818e82f7138c3f6415d8792352a0abc21d0a0904963038418816b015c44240b18c4e192a04cc0691e7900c60c2818702f5008e27d871a80370194070401789ea07f2003c00706f20dbc00d80170132311c05a8c6702ae008c62b829304f602c40188bd2816311a40f640318036005c0ab836f01320de40118293188e315c13d864916ad008e011801b002e31ac0ab80b1000e05746318c5f07c2053c092804b18a6312c808803118b505760ab8017003602d46338099188e008c058800708ca1f8462b812518a6317c63583f30a9e15542ff804308422db41128c5b2022312c80e8c4f0a1639320abc017003602d46338099188e) (q (ReplayFast.packedGroup 6 0x363413e8e43108f18bc35242cd84520b3420bc72b0e52366a166c415082d068643d881d0452087c116837106ee3c546cf8d7d1e56377c03282cd0df2211c1828089065e34bc43c87e9105e3a9426d81730342337423281051bf50b36116821f045221ec78a8d7d103a3cac6ef862300ca38ac7a381fd0fd220bc75284db059a18b47a742cd9afa388c166883119ba03ec6fd4f4f8e8a1d0c38b4f47845a38ac10f8d7d0e8e1d0c139827d1c463cee31686a49e6f17d425a843f07d53cae116821f1afa1d1c1bd855706fa15341b885450aa607241f08dc51e5638ac36583350bd618243058e0b099e387c71384b51fc60fac01e843f195a37ec07984110526337413d8bd49e5708b410f822907c2367c3a3874506e20ddc0e486f9065e3cac2f4860b0e4e389a799c2730d493cae6be830506f60dc431782951c4609f451d4f159e2a3c867908d6909aa3642790c3e10e8e155c3a2837d0a9a15140e48f210d9617a43178f2b1e5b1cac6ea4f2b9fae3ca63958e429e4738bc7eb8dc89e4318243058f1d0c2e3c7e3988d889e3b403478bc7311c653c5678a8f171e33185430b8d709e2f403480186a91b913c5678a8de71fae36d278acf150126373278ac6151fae18f42f68d6d1b9220c435b8db89e1b3d9440c88911b0a19846b845ef8be217bc6e84f0b80ba09ec00b4f01887e17dc7c080011ecd394e2bc8e5309ad005e30b80169ce70eb42b18e729de714742af84609dcb1f1475e880f028f051c2054ecb867e33ca2fec34f0661075e01b85f71e7d00fe01f85fd03ad3b1e12b858e9d7f00dc84a4ebb85f61f0275ac0c908a93aae01a80829d4b188c7bf488b888a00f44454d9d8b1636747444ea38ae6133a2a1c5510a86133a180c58b06013a1641d85aa9d0315cc28f8ebe84df0e6c0ec826e9cfb15c42d48ef7081539ce1c4846106de219c4378ebd0f361ce65918727079d19be39c8b228b8b19bc2e24e718772226a698c3831a6139ae2c3851b0b59397e1c6818c985f0edc1b744a5870e129234ac58b185d0de61db869486cf0de4003865b06ce09b234bc0330d2d027e655809e82bf01bc0af462180ca188222dc70308b5314e1c38c5289bf0ea426f4e2d8b1638b42d6440989fa1022727c3930e99009e013813e9c9b0e440c744a587221292629cc53031d2d1e2c5858d0b0e2d1a720cee71d4d38f63e28195014e0e6c1368373090138ee240819506e63ad2325c2310c9538e643385ae881301dc2044e378c6e17a2718c3b90ca1134e2a8854309a536766ce88b886030c042d74e2d9c722192712c58b1d1107360e481cc9c43160c2134ba3875a19423ecc37305621fca252c3951745128e1ce87d88567129415942b5856a128a3c1c1830f05138e1c884e29c3b19e465f4e19870e063a0e6c1cd04d1385630486829c2305242874e0d8c0618141784c138ac6157c6094afd8aca15842af8afc936f15842af89b69c130e7c830842686df162c1b74e018afe11426fec58108a108c60e482309bd3301c0694de5818a00b26f0c2b107860cb2159c2b31cf9377637582f0805300a42f444a38dc6128a6ecc6eb05ed374e26882ed099d373e1cd82f28fd70e6c3f54b058ac615942af8b048463072c1184dcb8f8a13a2570c387070a0e245704dc78b1a40840cd4dc38a3a27826dec51b0a3a2aa26d9c74305623c7a6d6c5870b5936a6506833f141d369628d851d182136860378071187d216676e885906fd367640785ae9b2714744fe4d8f83da0e2476b4d8b8b1a0eac3e6c5af0f9a06726c3c45f0339360e28e8a7a9aff146c5184d7b853e28226bbc58d075640b24aec2f30d8e31ec4ae4d73901e16c23f2c58709d9007e00f87e4935f22c475c8241077e26ba683cf6b1f561152152c3950f8a3af40ca82a5014e341a6b7cee10e9d21d643a8a6e9ad7182c37740e3806e038a0f9c60903e50af62be84d0804307c401085d90579214e1d088529acb01d478b4d618b423f7a454c3bf1a1514ee4548a5c850722c439f853b05051ffe1c4874e859f1ffc16746cb8c661b2a3c2c67b0f09201606a880495cb0efc10183b90b3211bc572832e86270ab41d38cf320e60c4a6aec3a306fd30ee3238c3a9ab315e426b4d078cb609aa186c3af06192ff61de83991a0d2fbe380880297d32ff45f7833f17d12ff61a0833d17f90b3e08f82ce9aab080c1df8b9c9aa30ab41684af9875a2be2188c2ad0621338e671876086230cec1884d4b9d7222c44d74d478b2a2a8a617c5910b2a30ba6a1c3831a6934f667c8ee70a55338e1ca88b51176338c3d64b51876e2d4269ac3ad1a630d041e74d2d902222c444d47638e021d8a454c34114fd20160a486f90d0a22a23b1c3b3067a0ab40bf8599097217443b188b701aa08ec4028e4f0525349e11d81f505252c761e18b1c9a4722d425c4c5f8c5217a21e0c3c118bd05661df8203068e348c3ea88b909723e5c37c868502b1348e1a383b90b3216f40cd8d1f81aa052468bc21506e611ba671c39519c5344e10682929a1f0adc1bf4d0b9d7222c413a8373135d341e1208ceb116a1f3c4d74d039db23b8444d4cfd890a1152645cc8b1db133e61c6856b02520632679c3a7079d33ae1ca85710f8a3af467549af877226ba379c3b10de533be452881a99d70654772874e8b8f15c42e38e6699cf1f140c64ce38f8a) (ReplayFast.packedGroup 6 0x17dc44580f51959149e3a387430c621a941488cdd08ca1ac46fd441b8e8e1d143a1863501661c6426d82030836186c3528e22859b10dc341407f8c2a0164011821d00fe1ec46c8407f859a01fa0fbceef03ed01fe30a88990836136c011807f1a423cb426ac7450e8618d4195872080ff136c3a287430a0a01fc6ea42cd80b23afa059c7450e8601fe31a871680470b3405980231ada050c78c900310fa3bec01180b300c231646b682cd066a36240fb84ad11063f2c03f4143828635e419a8d89080a1c8c6c644058e8a1d0c202414387c21d1c2ab837d0a9a15140e487291b1a1b2c305872f1b1101fe01b81a919ea013c1708143022a01fc68d40338e8e1d0c352402389aa21ec40c8061059a00cc059833518fa1c8c3978c8118da008c17d83211f863142011c7450e86008c7718c651fde31e226ac0610066318426a80b2880b18cc27d8716845737443978dc083ef17c42804033859a0cd4019881910f61014059406f886e1824132868280670b343a28741045602cc20281f700ae02cc4418fcb10f63d942e688910c2e391c17d80b504e6373466785271fb6348403780671b6a3a9426d8f3d010600cc67d45279b9a1d1c3a18f3b1ba910162f78404866b1d143a0822a84bb18f412e85dc84570b8c6b540b3866a0b34115806118e235f402b874706f60dc43a18dc5006e149c1498cdd0d4a183c059452781fa149a19ac2cd045601846388d7d00ae0cd2293c2cd045601846388d7d00ae149c19ace230b9a1fa47e583350105149e166822b00c237ec6be84cb0a4e01cc31780a31e1e10a4291862187aa3e72293c22b00c2377c310827b0a4d188611580610c5a149e7158ddf18e2371401b8620899735f43a3837b06e21d0c1498cdd0d4a1f843178dde88731d1c1bd83710e8618bc05182930d490cd601b8dc4863735f402b87db1c450b3603082cd046d09ee3a287430e2e1c6426d82fb04f50b3632082cc860b299419f8a74860717046fb42cd839218143a387450bd2192447a427b90ee3a92116c4ff0e2d07f63a3874507c2317a0fdc7470aae0df42a685451baa36d41f086ca83f31cd43988e1683ef015c41641a180ae0f843a387450e8607242f4860b034207e439084fb03ed07e63988e4483ef1d142a687430aa61c6428641a18e8a1d0c7158dc51c4e1c8401b808509f61e847058efb05d505c627d872081f7264c37f898e8133132c37640898e521cd46d740678e8e1d0c4234061845a019c04480611bbd0226033822d0342206410f8d7d1eca1d0c0328623001e1f0475285cd063609cc17d817109b63fa4711406180ce08b40d088190452367c10f8d7d00c234bc3a287430132337413d805d063607e4044860f05f621e47154099845a087c114806707c2068440c8d9f1afa1d1c2ab837d0a9a15140e482cd1c46041430e827d03f6026418286cb1c55026630486ba80c31d1c3a180611a9a0c0c2e6860f03f23ccc711406783423d9440c8229043e1d1c1b8874306ee3c5443e8efb01320cb407d8617112207f40fb87450a9a1d0c2a98d1d198234ac03383351a7610e4692850b00ca1c842e6862d1a6d10e63a3855706fa15342a281c907c218cc36586090c1634846998d391e6e34a420887bc866b34ac2a685530df20c1421c850d03f6349413e8eed1a6d07f6448861703fa347466083351a760c143e081fb1a4a09f420a80a31a6d0cd63a183351a4a01940078ea50b9a09cc26d8fe91a6d07f630b87470e8607de0308d4d1fb607f42e68da71b5e09cc79d40fb843e0ddc1b8822901320cb40d08f650e8a1d0c68d81f71e3235c4031850507fa3e046c684db0e4218b47868d851992118c07d8d7483ef026410f8d1b045235a41bb8371065a0dec2a6855303ee18cc3178d8d052a361418385271af214342704527882a2f2c1408ce483ef0f843a38745039217a43058f1e8133087c1148f1510fa3bec04c860f0c2e3cac78c4099834220643a2874303ee02644488e4705f605c4293863310f3141c39045279eca20642e68e4705f622442ab87450a9a15143a185530a4e1c8431680f91e71149e26d83fd01f2334a0b8c22902e203e466541718342206404480f919d902660fb821f045206847b2837106ee21e46b883fd09b6149c0b8832f013105c63a3837b06e21d0c31681710d49149e7868ce48133087c04c8cf51ae208a40d08f1510fa3bec7b28d8d1ffa35e40b980951ada17c40208f3f095a06d42934879843e08a46b48f1510fa3bec43c872b1b193cae1bb8371043e08a443c832f07c201243a387450a8a154c0e485e91ada182c0f08d89035233d404c811509fa3d2243cc3e10e8e155c1be854d0a8a072419a83f10d9635e420886090c1635b46ba8d811e6e36220fbc1f710f202541f848798342206479580f910f13cae10f8d7100be339607c8cc883ef087c0d0881903ee03e443c8d7100be332243cc89100ca334a0fbc0f903ed0b3604a80a283ef0b3410f837b06e20a4c0fb8095147d07de0fb8f2a859b0ddc1b8821f04520cbc00081a110321d1c1bd8743059a0a4c43c8f2b112209f44238ce49e571d1c3a18cc90502211c6c242cd87c20ddc1b8821f04520cbc0d08f1510fa3bec40c874706f61d140e482cd03f621e414a862f014617a42088d6d0c1235d47978d8090f302545e542cd843e1d1c3a18273059a)))) (q (q (ReplayFast.packedGroup 6 0x170e0f8830f028212b42e18dff0c2a008c16f8e050bf618f443e8efb0a02187c3cf8c688b87174c63481f783ee024a0a0c02303e20b7c18781eb07e61d042e18e0502821b4c65287e108461ee23f0c02305be38143a086b31bfe11145be86d716f11b4e01182df061e38142fd81eb0e8e0dec3a283710e82072406f8dff0da618143ed87e112b617a431586251aea0a54701827d16b11f863a387450c7e17a436b89588fb71d043dccb6f0f631b5c5ba46d387e60f6c3a08dfb084618545b7894f16ea2dac31e86d30cba3ac20a0c5c303e2013c01187b105c20a3c0a081708f630c3c3d0c5d300460b7c027837b06d21e846fd901f01fe09b23d0cd991bfe38142fd86151e3a21f477d861f0f3f03fc652461f807a2e6a2e9c02301be32942e986a91c05174e2db80f919ad170e01181f105be170c21f84410ba6187c35986dd8c0a008c3a38745039238cc36e85e90c5618946c088311c5d1b764a98959083a12d4707461f809e008c80f86050e8e1d140e485eb01be31d401b80f11c5e18942f4802b018e04fa2f5cc45196200dc35380f11969174e220843f00460b7c2e985eb00460b7c06f8da31e2e387a30dc02305be03fc2f5cc9919721cc465645d38046097c1708609051e32c40a0c0c70281170e011830f03d6284a0f8c30f03d6008c68085eb0b8607c45bc80230e822df419a86d71a21170e1878d010bd607ac01185450aa612b426b8c5b0ba6170c68245eb804610fc2208d0901be32222e9c74316d62dfc2908b7b0f5e1bfc68a45c38c2a170c44f8c888b8717c401180df1a1210fc73b900c83e30c3c0f58d010b861d143a086ed061e34041f980230e8e1d141b4874106ee072468882f3079a07c400e8049009a17a4626842319123dbc3128d0c8b87008c1b485450e820ddc2a986090c1631ec6848d1109ae10fc5bc8b7d0dba2d72007cf6510321d1c3a2874312a62ddc2f486350c5a35b46e687b90d1a003a27ace1704cb182c13243fd8e8a1d0c31a831f0e310f365ba8b6f0dba2d6a187c023091e2842175cd9f0df20fcc2a6837106ee154c6978513066213ac1838b64850f0cbc7b0425f809e097a132c0230e8a1d0416f8c5b0dd9088671f82df1a1908666ea800b088a32f2100c27d16a5062e1bd8369031507ae01185570a8a114c06f845083170404136417180460dec1b481eb03e2182413640858e561c8c6c883351ba1017602e818a80a3182c30485d50be20f643de904900a201dc03c806d18a231646368c7518fa312430b843918f2193c1438085080a3202042c1c30d7e0c3c2e98219040101fe011809680df072430281fc80c31d143a1863302e100ce26c894709e9008e03f8023044200cc0428ddf00c2376c03786b10232379a0fccfff19fd03f602a9030810b072401184d50c1618dc03f806100de0874110808501fa07e40118221043a01bc03081c909aa1824305807f0c6e021407e81dd0bd600dc3a08e271c3e34bc02a80830f423bec7b382eb086e382c206861a83f301e40fc8dab1a3a01544168fd70e5e369c1e68d9a83f31cc40438fcb11063f5c39a8e3f079a385a042c08501fb37ec6cc87311c0902163668085006e389c7058b951fc502160fc8dab0e5e366a03fc0330046087411081c91b6a36446e284d50c1603f2030c03300460724042860b09aa36d40e48023010a182c26a803300c2378c1108ddf00de1d1c3a0807f086e11043418265194101fe2f8803700fd0186011822100660724042860b09aa11e403087470aae1d142a2865b08a2108c6da843f13423dec35d408580de008c1108061039202141fe85c309aa17ac30f90511b8a34bc01b843f00aa221a30fc0790c6e3e1c30f47219b3e36446d5889719ed187e23c863700f240f230dca8f150a199451445c387fa196c042806f0066008c10e82211b2a170c6ef4527806e3cba1fec3fd010a01bc011821d0a4e18246d185c39d823c72293c3fd0066008c10e81c909aa36543988dea89ab1d1c3a283e11c6d0ff6019802304421d1c3a281c91bbe387c1f0863709a9021603780330046087411087470e8a0724307808507fa377c70f83e109ab18242f443fd8046088410e803300de183c0e480850e8e1d1430882cd0c1217a41f086a91bcd0b3678b8da2810b0214148cd911b8a03f63988dd0810b170c01b843f00ff2e547b3406f8066008c10e822100c21d1c3a281c918e2317463283e10c6e02142f4403380460884030807f18e21854630806f18d200cc4178883201a1adc63a403383921d143a3829100c2008c03f822118e231840378c69059a31441fe84d50bd200ac03a80fd02ea31241018661006631e226ac63118f2198426a43fd8c2a136c1fe805f09ab03f4624441b89fe1352166c0230442018403f8c710c2a018c28283fd1902136c059429180460884030807f18e2087462e80858c161cc463e406f80460884030807f18e217c430a827f113e21f443d8c451df63d940378c7905223c04042860918e90a4631887470e86119435282911891021630a87470e82224c780800118ea02147ae406f80460884030807f18e217c413f887b1eca21f477d8615113e31143a3874108c60384780800118ea01bc7ae408584ca0b3203fc023044201fc02c8dc5006e021402c879f1eca106c715861f1f02149c711866108c633746fd86b71c3e) (ReplayFast.packedGroup 6 0x2cc0a090150d2603dc2068c6d0a2212d462682df18f90506139827d05523162059cfd711063f2c04980870d0a008c01b80b282032db407bc6850d1a3f8414a8b5281670dec1b880f70bba020c14c805305523322043c02f0bda00146da888b19423f5c43e88831df63f2c0808c6503ae12b407e8d25016637ac0d481f8805f001401786b71bc500be01187470e8a07241f0806f005e371470f80df0c1232b426a85e9007a35f4307862f1c4609f442e810518e100be358802e80a33f8421c402f83d205040178e2f091602c2017cfd710fa220c77d8fcb005e014401b803d18ea04046584051805e008c04381ef0baa182c7198fe31c1e1034366805102ef03f469940878092021c63a402f80463e2c058802f02ed07a600281c91b921824042c08503f505061f087470aae0df42a68545039205047918fd70c1213543658f211c860cd43918e3e828321ec40c887d1df60f8401187470aae0df42a685450392050471780df0c1232d426a86cb007a36147218fdb1a6e1d5c70985111fc608820a0c87d1df617c41f080230e8e0dec2ab874506fa0da42a685450e8207240a086330d963a4c30581e704da38cc0808c750e5e140470784ad081a0f320a0c87b103205041f0802306f61d141b4854d06e2154c0e482a90c6e136403c84d51d2607a47f08f0f04da027c20681650a1905061bd83690d6e09b46c0810104fa02d463a4093800a376c0378dfb0282024c7024141800a376c0378dfb07c21d1c2ab837d0a9a15140e4860b0d960cd4703872b1b3102c63a387411c29024e391872f1c0e10146fb405f8c621a9200dc3b70ac60dba007cc1b1366174a002c30f004600146dc800f19f60b7c0a08dc50c2a17bc00d8c9d0c7a21ec7b2805f01ea333a02fc05f08ca224a00dc0a70282008c002800f19f60b7c027817105c20a42007c30f000a0fcc01181c9001e372406f8609193a006c04984230d5237342db80f9199d006e35480b11b71003e08f830f000a07ac01187470e8a1d043a181c90cb605046e286150bda18f443d801b12a62dd45b58665169a1aec0ff800f1ef637540f88d6c83ff008c2a287410aa6182c0f384d7079a374200dc0050282371430a830f07e6108c00d85d50c160a3c6ea81ff04f635b20ffcdd11b8a047c0ff87310e410a3e0028141010a371200dc141000a371400d825f810a37520f8cf6510320f6c0e187c11d4a1c143838781172219745bf401b800a05046e285ed061e36e43a38745039207c42f486350c5a35b400d8dcc83e30fcc1878141083e00146e285ed0c2a18f443d865b03d60f6c01187450e82256c45f89550cba1e0435d84c90a421b443768dd0828300141878023039218140498db90e8e1d144a985e90c4a02c66e6846316d9024e6dc87470e8a18fc2f486ad1b9a118c4ab4005861e07ac01187470e8a072400280930c0a187c0498605000a17dc0a08041023e0c3c01181c903e207dc2568c5b1e7e20744128f650f4e403c6348049083a3f240588d290a0a381a0fbc7450e821bb20f8c11f0e8e1d142a2855309ae38143ed84bf12b2174a049c0050282010408f830f03d6008c2a2855303e2182c26b81f70c2a024c44b8e0481273cbc777809283ef37ec713843f097e2de20f8c0050bee0504020830f0e8a1d040fb86150c7a227443e84ad097e3bec79781f083ef00142fb865b0282010418781eb07e6008c3a3837b0e8a0da46fd843f16d625547b384231042012444481ef049a3ef47118f7b04da03cc265400582820c3c3a28741000a37fc30486b31bf6185444e84ad097e07c63768e04800b00141328141023e001462d830f07e6008c0f8863b083e2dbc25b84bf1c2d07c60a0811f000a316c18781eb07e6008c0fb879f097e2dbc4ac8421083e097c36e400582820c3c0f58023000a02cc0f881f70f3e17ec25f8b6f12b2097c70f86dd0da5097e01187470e8a072406f86090ba632b20fbc02305e907c630a889f028200140598615112e1e7a059c7450e82182c37640058282047c18781eb004615142a984d703e20014290851f16d62dcc23d8b6c800b008c3a18005016607dc5b88525171611ec5c041f78e861bfc5bb8525171e11ec5c340b396fe1bfc5bd40058c16008c3a3874103ee037c341824d016638ac65e86a7000a390a059c7450e861ebc05987171afa18b44188e2283ef1d0c70f87af001507c625686151139050618781eb004615143a1855303e20b7c0a084ad099e170c0fb803d08822dac4aa8b7f07da148440e8b7b10321bfc147901304bd0a3e3a38745039218142e9425f8e8638ac059871b1d7635f20fbc5c3004607c416f85530a8a050426784ad061e07ac3a287430bd61d4c0fb865b087e2dac5bf83eb0a423bec5bd887d0dfe024c71584c90d7507de01182df0bd61d4c25687470e8607dc12f82e10baa18241478e1f049a09fc43e887f1df61fdc79f800101c238bc7b686a483ef008c16f879f0bd612b430d81f71b461cc470f41f78046037c62281f719591e7e0118e3301be32e23a9c5f10bf6389a2f5c4ad00460b7c3a9879f0bd61b4c06f85fb1c651e7e011841d14211b4e01185eb01be1b4c63a47538c0a008c3a387450392187e21f861e8b87008c0f882df028212b41878e050bf6170c6fd87530f4231a4369c059006e3e84280461f96d625542e9c63f0bd1)) (q (ReplayFast.packedGroup 6 0x29c4ce4081896a12dc09a407f8bf23b1a03ec06b100d01be02c80350b1d00960e585e9004a00747df406788820202030c5f304fd01460218f3e8067105c0448e1a805f0e5476b84908047379c72184dd1c25003e2df8620800b30846118bff17a22ce2000c00f0066008c26c82fb00f218dc037800100fa00bc23c837106ee00147f08f0f085213f427d85211a5e0cc434b8d05009e0b847418170800b0014000802f00a22e5429340518392003c01984d50c1601bc148800f0066008c26c831f04bd00ce002800f00de000401780330bda01846b6805700a213e413980671b99018601780050002003c03780330a4e3bec43e860102863c82019cdc51afa00dc2fb843f05823d9a002c00f00de00040028dc91c3e00dc2f880331b02014e30b825c806700140e487450e8e003c1f080331c5e18bc2f4860b1c6600046e4803700de387c01182a910d609cc670805301061e8c3fb82a70e460f2c0059039059900ce002800f00de00ca002c061001e01bc1f08001005e11e40f580230e8a072406f860901623a4c26a862f000a11046568cb5192a17c404e40058392003c304806f000a02146e24061801e00bc23c81eb00460dec1b881c900c2372403f86090d0a135414a8d6d04fa2d52030c00f00de0f84000802f08f207ac3a281c9006e018470f860901623a4c26a860f0c5e35f40598e2280c3000401b807d001e01bc0178479012610a40f580230e8617c47ae881d104a3bec40c87a710fa2dfc0308fcf010d0186007800101ee360430b80571c8e0bec3808061001503de0078001039213543058e330e46002c20d8176812700bc23c81eb00462daa007c00100fa00bc23c81eb000a008c6da800f0846024c6f180df194211045b54093800a36d4007802f08f2000403e842303d6008c01ec43f16d5003e00080051b6a00dc01786b31bc617dc21f8f6710422224007824d1f7a005e3568de6801f00146da802f0d66378c21f8001006e17dc7b3881d103218141ec80230e8e1d140e48179203e00742f486270c5603dc6f78d711bd6195c1718d94800300bc23c81eb000a1d1c1bd874506d20724000860500de36d463281090d66378c136843f0d5a379c00780f3007900060028001002e319201ec46919a5005e0028023005e36d46ef803d1bc6005c036c0ff1941005e2f8888b03a6005c6f3886b19a500f60028db5005e11e40f5802301be02c4650824d007a110443688211df61eac43e86bd19a6005c4358fd71bcd005e78c889e800300bc0118001002e01b463a8c6101be021c41e8c44810f0f8401780230e8e1d140e480df0c1217a4307862f113e32d203fc3e10e8e1d140e48dc91b9a182431785e880db01b41f0802f08f207ac3a281c904ca01fc39787291c66391405886331d2501fe1f087470aae0df42a685450392383c70b86090e461b2c70d406d80da01240118092802f00041f0802f08f207ac011874706f61d141b881c91c3e371406f8609195a13542f484411afa18bc711829504fa2902000c07f010e00046e280f919ba03fc0e98cac800301b402480230002373404981c90e8a1d1c1f0862f0bd2182c11540018092008c07e81c9000213543058023002e38fc4358ce903a603fc65c40178392000426a860b0aa61514267802f087e196c23c81eb0d76008c2ab854d0a8a154c4358017096a33640e980ff085d005e0118b78800300bc21f865b07c211e40f580230e8e1d142a2855303921aec31785e90c1600046c480171af2133c25a8b78802f362403685450aa610544038cf509ae3072000c6170c5e17b43a387430c7a21f477d8f2f00023ccc00b40fd80da024e20a8096810f01fc1f087470e8a07246388c790c5e17a43058c7d0e461cbc640840518d901fe32d80338d0a324c017c005012600bc32d8033010e03f46ef807f18e103f60378c6503160422043c0330126001404386b91bbd03de30786250c4e18ac6f38def1ae2193c35f81c30f0102d66ca837106ee189c3158def050e35c2043c06f0066021c7118dc5006e024c01785f700460dec1b8888b195a0c6c7f882a8816709f442e40878d62024a019c093010e00cc3588dcc8067021c0498033000a02cc03f86b118f100ce043809300660014059c6b11bcd00ce0438093005e17b40118033066a02cc71f8741016a3614300872f10fa384c77d840d0f62075a05ac4d9063e1c8c72140b38e8e1d0c31786a504e602d40a1805180ae005a019c087012602cc2068051081a18ec011837106ee369c07b86cd00660cb469b8d8516c60c1c0d040f78c663ca2059c3e101261d1c3a281c90166183c2f4860b01ee366c39884f481ef1cbc39a8daa816725a401740878126021c059807f809201b4208807e8167024c308802f0bda02cc8288c60816b008c2a685530c6e136403c8fd3063e3c94787840d0a1902ce049802f0bda222c04380231fae21f443d88831df620647e580f70166311401b80fd1eba323405a827304fa0aa464a40b5805e196c01181c9016a325426a83fb0eae182c10c8ca90e4a32e207bcfd710fe1fdc43d888d10fa3bec04980870c2200bc32785ed00460dec1b885450e821d0c2a983eb03ae22740a08c4d0d260b7c0d4901501ee103426741a997122dbc332848d05420f2c3be40b39fae21ec446887d1df6024c0438611005e193c011837b06e2) (q (ReplayFast.packedGroup 6 0xf8423684711bae3a3c25787fc803b0bd447d817b122605040f88511004a0f84015801d08f60c0c09f81bf1cca398c0d284711ca10c0e483817b12260bd44db858908f616bc0d681fb17461a1c43288b11d12186439f842d07c20f5c45e88c702fe35dc3fe80db01ae11c424c84971d423a3a0fdc17b0892244a0f8c5fb0bca18040f882f50aba0c0c0fd860111850c0e0bd89130b120c0a0fdc38705ea05ec489823f10ca219c45887c509f2063c470848d014e07ec1cf8f048c0305ec12f85ec8bf7144447644af895e241a22dc45b08f60eac6bb89bb0bdf11a471645ed922608fc2f5c5110ef917960bd85110bca06047ce8ece8bcb05ec28881bf03063b3c3a081f085bb0f1416e45dd8f360efc49983391a15174e6bb82811c590c0e18180fd81fa16ba2e1c487059916ee1c381a88b3b08fc4894505877614122c7c3431e8116061de8ee88aef031c133453991621232293c1d3062d14460dc877903e114161a1902689f333e448344f58dae393a265c81b0a361ed2246c91f12020de446d44458b161112220c931137613a44ba443d8002354c6a284b51ac510463c9874e86fb0dec20841c39dc23a9a012c025122605ee2df8178804b123422481c30d0a10f41be802502f606b425f417b837200963428449091a070c21e837d174605ec32883b9036600920bdc1c306361234224858b0d0a19442d783b9076e11040bd893912ee132607783c0887b1de4476848d0892070c342843d11f512fe5d18e31127112de4d2847b134112360e180fc88b724fc23d893c813302641774449847e247a222c589138d11061d683b3131505ee39f868510ca219c4588eff0ec21d6c1ac83ad132a266c4cc842d02f611ca21ec56117450f8e1d9865083870f8c0e186b10d5237f20e1c1f10d62070a21cc5f100861e92217cd6f1f2d0b361f182cc883b03d401d44179256258c274899481f703ec380870313951046000826887db0ee4716430386061d041be43e58722096c0c743cd80020dec1b48268859b160416643078afa336a181c55d0636060476742e187420c1a11fc76b07da0b8447d837d047e240215ec3c7057908fe1f681810e86104476787670e860604767859f060611ec2c483cd0b5e219475c884f047e250c4e48d8b0dca116c06a898513220a5c101895a847f162423d85af10ce3af421683e50e7a0e240f68b230e9e206c75386cf0da2197411f8941126e0a8e09c84d6847f16242d7886f0f363b2c4328eb9101e05fc1d58d8b03361b943fe80d702260a8c3fa8567047e0d7a208c3ed0afa11ec2c483cd0b5e219c75e891903da241a202c7d1079d0fce23d85ae87db1dac0f84025804a24821e6c77311d90df62b1856113710cd62c4858d127d00960128942863715942b0892e861f00047df4307818e3b6a181c74318ad0bd624581c38afe070a171ccf9109a1312169c3410db20e2440d82d3115e0d5c3d642e187c6160424582cd8192114a160c0c909450af63508298854f19e4333429b9d8a24ca148c5810192065a132c3ad04c90a3e1f282bc84ff0e940cb4221872e0882132c3831a5a34d212fc7410302160c767425d8536173a115ced5031907ae0f588c284430ac41a182f283d715ec0f5421985620d0c1dd832c83ff11ec42041fb91f602bc46a41f9876e38b20f8c8c303d7009448c41778a4a05da0f4c3ad06dd075e0a486f90a1d074e7a685a882f306ec47a81790c92248c47a81790c9200943bb895a83870f8c800409d830215dc04e417987c223d42e0841e82ef26ac012892c82e33b840f640f79ae622b206fc1af02dd02c62cf855a81130bb4135408181be3102032ce4109d100fe0e281c70fc5009601f89130b7e02242dc8025060603dc058402580ca0094040890681ef17046f940b18b6a3b3a032c8f500ca14940584065922600fe044857102ee00fc47d88f510ce1f1475e81950922029c32d8cfc807f009401f88670f8a3af40ca8445092100fe044857102ed00960448171072a15c41f18913031600940ca87c70f8a1f2c4198867115e16bc24885390b12196c22488fb125213944df4025814e062c04487490bb60f8c2f38025007e26cc7aa86ed01ee26fa01fc08902e2244c0c580a7004a15c42c485af10ce3af40bc8490804b02240b889130ae205dc05580af015a0e542b8886510ce3af4205849109ca206c368843d0cba3af4248840b0bea1f146208089031605c448988f50ae205f439e81d312ae0f847478db71b7217942ef85db07ae179c2c487fd021e00fc00180251d0e070c03286231d3100fe08781c1007e1f5c3bf83f70b75074e1f0896e83430f5471e418b891e23d20bbc1770b5d05c62e08db91b6e068207bc6d71d21022647a80890212074c07b818b10ce074c2df81708317148c48940f781ee022604484791d7a12443e2818b03290226433808903a614542b8891302ee16b20b8c1d30a2a15c448981710b59022623c808911f5074e23c83e1083e192446741a9875a0f3a044c575011106862da85b91d9d062e05381798cb6115447d41778b1224020b8c5890b0e270a0a1c51b1219050628e890682130e543e28ebd16ae065207ec8fb01ef11ec48040df9dce1242058c3e50ae602c426880b38d9e047c09a40b187ca3a8a04ec7430b3a3b3a049c11f0d9e135a044c3e320c6114c043c65b010b) (ReplayFast.packedGroup 6 0x3f5c21c887d086e3bec79a868300a2075430384ad1fce381201bc001000636e4021824d10863cd443e8fd68017002400580370d52014c07f804080a7014c308800100aa358c007872f1aa5015600087450e82181c37686ef095a0b9444e8cf080a718443a3874100ce10e4095843710fa3cd40a2824d0d06181c07f85f100863cd40ea8efb00a21b6c65c40418002357c0338cb4806f0024005803700821aa463c40418002315402185f10e8e1d043088fd7087221f421b8efb1e6a01440a281d5049a1a0c30386db18f900de00b8009001601040e585f10002155c2a685450aa600dc02986a91abe3f5c078887d110622cc77d8fcb0c6e135428080830c0e10f402a84091a31014e00b80410c9a1aa408c8fe11bcd0106000837b06e21d0c11a80411a7e31645bb864d0d5235c40808d84808317c4000837b06e21aa414a8b5304fa357c63c804300a5002e0008d450be6002c12a8c9d008235b402e8c61006a014a02ecd6d000235142f98f0b01e6333a020c0011a8a002c12a8c9d008203fc630404180023514326822c801700046a285f30016318401a80530c9a08b46b6400b86f60da4000800b04ce1aa46e680411ada03cc02e8cce8083007402283770aa6072c111807d00d63f2408e8e7a8017002c630837b06e22d3435482231b9a35b414a827d1725002e0008d45006a210c3548f351b9a21f4308812a8013005c000837b0aae0da42a287410e8609a4228800b1b7235146e28dc9038217e412b8bab175a2e944b38b4d0cba110c64e8041046a31841fe80351baa210c30986fb0011010611180f31ada3c2c667400b8a8a155c22880170002002c020860d04b608bc12f82250005097e00e822f00021d1c3a2843f044a267c35d8d630bd218b43918d66845f00041bd836904d208ba12dc01d0a8a155c228800106f60da413487470e8a183c2f4825b1aae37ec12b843f12d5096e0e586171aea10fc4cf4041802e002c2a2855708a200041bd836904d2096c02086130c2e097c21f8ba504ae359c1fe8d3e84bf381c1fe8d7484b700041bd836904d2005c117cd571bf6095c21f8ba4808317dc0008225000610fc00087410c7a1e9443e80411df633c41f582e5095a1bc2112c5f70086095c7ec400b80021d046ad8e1f008617fc112800b200621f477d8f3500a2075425682bf0de1002e309861700160ff46c04225803a387c00087470e8a183471982250c1e185c2f481cb1b0108960008d5b0bfe010c801887d1df63cd402886db03a9005e000837b06d2005c315822507fa1acc7e38269045e38cc005800f0e4a383a117c001045e358c6b3800f0e4a354a117c257169908b67f08db483f7096c648402396222ddc5a9814116d9005e00b86ad0c52003c01186b31f8e0dec1b8829500020da413481fb169a08b412b82011b0108b62a98545099e000469f843d04fa2f520fdc00106f60da4134822d1699008e000837b06d20dc411786b3052a09a40fd822d12ca008a0fdc00103f6316462a8c7504fa095c4af802283f700040fd8d811ab609f430e80571ef23aaa0fdc023000225944bc825704fa34fa011c64703f9005e00786ad03f6005c11f837b06e20a5400e85530a9a14243a387450e86190432385e9135226b44d189790d1a008a11fc5530a9a1424000837b06d20dc435686b30d720a54134823f1aea35e46c68d8508c61374610423f969a0804116c0011abe095c717401780020dec1b483711a9235c400b86ad0d660a546f382691bc609f412b8b4a802f00046a4822f18ca00d402b86b31bc617e412b8f5f0fae20642e6801683f715342a981d703e20c84007850a83e31d143a186270e2d07ae3a283710e860ddc197832d0c4e08b204cc0010e8a0da43a083770c06026466f41d78e8a1d0c5eb41a786e20ddc37c8286830f00741df824105620d2c4b9818706ce301c0168da11a2506961b9836505dd068e12a83288183007405d8de4816f007406080b683170d04505417b9b4a29fa0bcc01d0c12106201dc01d006200ea0bbc0191f71050e358810682830de475b86e481f70ce4454409d870e3b2a015c6ff1d1100962b284610fa216ea00ec01d013a06d4489859d088a06b40c1802b0e823b3c2d0814301f62194012853881f716b417a831a804b027400e818300561d0476781a7034a06d42ce85a10346244c22281ad10de1e6c43387c510ca22c401288370bbe179c38b851105ea105c2208299075a3a241b980fb06620ce41e785bb070a249200ec09d003a06b40f540fd81de0f1441b409d81fa050404e859c828303f400e8511037e05e43b6817681fb00742888025028203f428a85210a3e244c0df891f02f616c44328eb91162123446385bd062e03544739017119d05ee23c82cd096d03f648f88c70a2205e40df801d051e04e4489833502820f8447688f502f6204443285c301fa15846a1898882f73ae44588ead03ae3a220a0c141003a05ec489852511e905ee28885a7037e169412f85ea8283007428885db0bce05e40df85a5051e0c1c12f81390ddd0076480818b003a00ae0bd85ec803b144447682f503e205ec4898511003a06fc0d285a1005611ec47d402b9226050401283e1005614a474a84711d3900ae2948e5a803b00740bd891305ea16244db81410b5a219411f8511035a116c0fd84bf0e7e00ac6bb88c68057)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e03980790525002e1de8241004e3acc1cb800305b60dfc0188c4b03b20bb43ae854f0a8e15540c181cd030e012c4b98063032603d40de8103052604fc26c8075099e06dc29085130eca002c58841b789b214b43568422804f0ef40018241009625cc0e0400b96ee2dd45fe8acc80070e5c1bb800105de0ef4001874706f61d140de81b90366009c0db813b0266123c0e781d503ae002c0f58cab0d7618fc01141eb80021d1c3a2802d00b21ab4119894483af03d4031802d052507563a3837b0aae15143a086830d52018c22941cf80020dec1be826703831aa403141b7877a0e5c0de81b90366009c1bb800103ee0bc2013c37700020bbc08f82f100060dec2ab85450e821d0c70686eb0c0e0df424784510d76009c342800b146e06dc56e8abf15b62b7c56c855f077207020dbcf13036e352c1dc87c318822ef45e38bb3038311ec32841b7964a2f4c59040279bd2301c013405f8562061c3a2800106fa017c17841a788be066a0bcc573090614942a884d082df087c5d7415f849217120a2c6031df904f62c380de825712a40b1850c824b1c3c384802282330e2419241018482040208ac241106e04061498edb02f2099a079c387045616ea078c7c51d7a3104766874c81cb15ac09482e281c701cc79340e182220bf42b387bf02b5037e2af85ac816b22d445c87c50faa0674050cc41027a065204fc653014210d200ec01d0fd5026600e8e08812f00740e74083803a216203fc01d129101f600e8c8e80df0074072406d803a2202034c01d0fa5019e00e883e80c7007404f4031803a00c2030c01d0831017e00e812480bb00747494059803a195202bc01d20dd015600e866880a700748364051803a41e2021c01d20c1010600e8f10807b007473d4037803a057a01ac01d1f1d00b600e8f7a8053007436f4023803a17a200bc01d005900260048e5d08ca3a5a004c46308d23962001c003002d00162b1858b0821000e002863b001200040018239007a008c4b086310e862ddc5a98fe116da1a346f38d5f0c9a31e2011c0050c7600240008003047200f42a683710e860ddc01a80710356008a001c03d001200140148fe1006e010407f81050002000c6f38d5f196a014403040038002010c0018fd11949010e00085570a9a15142a98043116632442db80f91989010e2f98fd11942323403180e0808300f402040378082106c7f080f9006e010c721872b1b4d014643e8f3508fd010e000805110fa010c79a8d4908fe01b2028c0010256359c3958d408087000443e887b1e6a3d943308cc508fe03fc64240418e8e1d0c02f403d803a002400280290c76000401e8239039614543a3874506d21d043a1837716ea2ddc2df8b730ac6162c82f85ad16c6219c1078ebd0bd2206c5ad8ddd0a5d00f6014851500020dec1b483710e821d0c2df80ff1f3a099c07c81b305321a14354800b17522eac5d68b1b0ac60fb201bc6130c22390a01acf570662084a019c8b106f100a600b8005001200a43a2854d0e86154c42f803280533f8400bc0090002001431d82331421003619d8cf2800b003400480010e8e0dec2ab874506d215143a08005002e337c35c86b304d200a45ad8451006a000c6cc82c91c0900d601a874116ea2d3436c82571c6500d60008d45007a356a014c01d046230ea00bc01d00021d1c3a2836906ee0bc47068099002e07f42f4862b0c4e190411f80b4802f17843254005801a0dec1b88005002e18ac113896101f206da00bc01d000a002400b802906ee0dc419781f102d6189c3a3837b0e8a1d0c356829511e217a43238022805315342a981d700523e748238509036605ca014c7470e8a00a40da8fba805300740348097036a05bc32086470051005e034800106d215143a0874306ee154c2df80990efa14bc17884d7008e005c08a86f703d6037a002c0090a9a0dc42a283770aa600147fb85bf013214bc26b8017065a075c7c98512802f01ac1138806800b00242a6837106ee154c00281d703e20cb47f0850a800b00241b8837706620014007c62b044e2eba002c0f906e215340d585530a1a0ddc004833106f60dc414987430046191c00e837b06e20a4c3a387450e86001432085e9135a25e40a0893a801b00240068dc50002355c07f8105195a019c6fd400d8002355c6cf836906ee08e400682f11c4e0b245ad400d800208e46cf800d1fc235f400b81a71c5500360008d5718e200d411c8d9f1bbe01644a8800f1b8a17fc071800d1a0a32b401b8e2b174e0baa01bc01d0002355c01a87470e8a18d42f4860700fe387a007cd9f06f60dc46be81a71c5609ec316800e802f1d141b8874306ee0fc4319832d0e31003e14a82011c45002600483d50b823e72005c001001607ec6ad400b84ae09546584009802e00040058d571b8a17fc004824d001e31c42e4806f00ae377c7f08d7c801f0dec1b4800101fe099a004c017001637141ec80011aae17fc0218dfb00121d1c3a285450e82154c0078e0b0d52388c01b8683086e156440e8821104a209c3c881d5057e1bbc71384cf096a007415f80011aae07043a387450e821d0c4d386f5184a309c2f48e270daa183c3c0868708f900de00b8e0b0002355c2ff80430a8a1d042a9860720ee389c7f188250f223f9c0ea400b801200043a387410016000c6dc80430bfe1aa47018611006e) (ReplayFast.packedGroup 6 0x1f14620810108150dc61b888f285fb166c17e44118ae2104221ec11f044d10e631987bc86e306d41b8442382d61c4c6b0441b875a0dac48540e58db603921b5c3df07b6164437f8c87113502161b586cf0d5e150c32d80851ea9106619f8d8e882f029c7304411875a0e24079810103951026367874f0cb61aba1b8c371118910162d9802286e31ddc1b843f1871224ca1b8c3f10ee2245c1b88409123a10142b881bb118110260de88ea880b1cf40bf83df07ba1ff43f688a5116a2c8c39284b887fb0e2439e817f07be0f743fe8811114a24cc3998b2287e3165c47f437187e2242c48b877b11d60fac1b8890487d70f641ef86d70ad2229c0f643718b360fac2508371122e23ac1c484ef102224cc7658d430672239446f88cd0562192457288d9053e234c04a869087df1c0c1d8815507dd0fc61ed891707e20b1c1b8c77112390b1e1b882c71ce10fc60bf85930e7a0f7c1ed83dd0fda1fec4098851115a13b437f891d0eea23ac1f6c38907561ce21f5c17f0a2a148c292890b120a164c1f589170ad20fb21f5c59307be0f6c1f584ed1dea22dc3b68e7112390fae37f83ea87db0f641ef83dd0e7a1b5c22e880a87d71db448e43e18f9e1b921ebc5a110110e061cb8f7c84c3128c09c839d19460984177437d997e1ba4425437b856239d417b83451fc90a561208363056e09a476d804d002d084e1df8203052a084c1b9833915c908c675c88b104610dd61df8ffa86e314cc29886ff09d90dae2bc81350816047c4568bb11ca90da619f833d14a10d9e1df83471ff50cd61d683891ce6158c1e7872d0e6612f4712432f8d1a1942196c67b1de10ca61ea8002864b0ac46e7432181de0a5a18dc70703d10b3630386530045061e0c382cc80bf061c02f4125830e049205bc187016d03060c380c08133061c04c407f830e01fa03ec18700f901a60c3806880bb061c02e4059830e016202bc18700ad01560c3805480a7061c0294051830e0142021c187008501060c38040807b061c01e4037830e00da014c1870051008e0c38022802f061c00b431394c6289414f8a3a8623018c2a8879c861f166c7874187830e232a181c8b11d721664181819a860f12f473843039cde12e217ec4a10a3e143210bc3c504ad07760ee8666839301ac024860b061d00d60e48017048e00d4822821685cb042c02d877e85c7016c04d878685b70adc7d64263874a388208ac019002a05d202fc185007a0d9a018c3bf20e20904149820d05b600c441b805f022a1a14166821504c60d9c1bf839905c606d41728a1f139e28745078a0b14360bd61d6858b19c50bae2c4858717010b8e120821505c627ac1df907104820a4c106811505b6098c1b3837f070200c441b805f0d0a0b3410a83ab05ca0bac17a8b611296253456585990ec22b3c13a857111721f0c452818d0faa07b408585bd00b602d217ac3ab0db20d0449981cb102222a456b42eb96be2e4465d8d4285cb090415e42e3877e41c41208293041a045416d826306ce0dfc1cc8215141d098e1df824120e20a4c10682db006208544e78241042a0efc83882cd106e1a14149820d05b600c405380cb022a00f40c2837f07020e6415e82e304c6065415287c3116a0b9417585951152162c58a81b517050bae5c385970b122c5c0da8b8e85cb287c1df88a90eb61d8437c83ad0662058458742e396d22df456a8b91170a15bc0c783ad18790b6e1df8745106e1d1c1208293005a19d41e64115877e0d8c15b82b9007a0452166c3bf04820a4c106874107460b3401e81851a1d0b361d18741077e09041b38f450229017e1cd805e85930d0412f42a796461c9471242a18cee0a6e2458eb485130e0c14440638af2018a015c58b005504ae2d0812a804f0f1c013428f8776163a036c36d00d9027e226809e85130cec189428786d61f62141c383062101b61bd806c84ff0ae432c427b84821e1212fc4050b59096e065828884af1d046ae423f878e0dfa11ac3a10aed084e1098932846312ec2de422f8e020a0a116c56f18a508ae1d182a6817b0e0c05e4227870e15bc0c641018d9e0402112c2a50f9d002e1a2800a844702cc177421390223ae445881c084030cec0fec3890f6e1d320fdc8131d9507de2b486d70a3219ba0f8c56303d70e241a0829b1035075e2b181cd03ab3bdc73541cf8a36371a0e6c5631645072e63383ce83270e1c0c941c18b7a32cc7cb41b78b1216b20cfc51d01bd064e2c68565079e314c4088817014e3ae4407819d0b5e035423c8106830f072c0e488f1012a192411a413f8ac616b2080c11f1d0103361d68f071a6902f63e48d34812f160c13f40739162004413c876080e31a3406e819e80c71214228404b902616ea018c3bf04820a640c083a106fe0adc15c8101017a033400b40278d421da2005c2031e81000e00183bd072e0f2c139824d048225cc005804b0aaa0dd42a78367180e0bbc17980630392076401881870d5a009c7d18071037a032c07a8103052601d42898a1900e6025c3818b66812f284c23d8a1480e737e43958d9680e3001c7148ded0c2a40347b982a080c30a6403082928097012c1de8241072e1fc40018edd0d1e016407a8f988097000c1a583bd1d9209041cb8ed304ce0794025809701d21b12025d0430d523e640388580801709040018397077a002c42d836706fd)) (q (ReplayFast.packedGroup 6 0x15562a0904a866f0ac419b44c58dae13122a9c0011769153e2d3877c8a9b158c2b08a9a8a8f29cc19d8a608a8b0ea46c745438abe158454a453d894e1962006c383001914e628e8aae8a63147454f452d83b208aa288c67904c5142e2af8561167d14062c4847b1d5113e618b8a6c89e736f4558415b8682296a08dc11b0525004e0ad8faf002513b6401809c89bb0efc77542e58bea0b9226ac38d031d0b961728fbc896b12d425d44d38ac616bc77b8ea689a31f1471d44cf8ad21ffa261c7451e8912f60ec8eb285cb222425e409f813e0b92171c09f05c502d604f80b48143027c0504013813e004a25fc09f0f1d12f604f881e8977027c41144b7813e1d5225ac09f0f1512ce0a08aa0895f050460544a98cf633f224bc589154108861108c4088ff14b4269446b8aca2c22204c4090e99117e1588480887f0d0c21f429580ba0a520bac8130139046e08d81748883158c220445d89ca3bdc0cf417580ea05d222dc0590531116623d844d8d1a2e8a221c81110ca22941e7813f0e660732220cea71dee0fca185c3b90e7e05fc75c88b10616004221fc3970562108e240835887d70ac41a28ae4879b0e2418c87c91d950d2e12083bf06962e743f883cd041e01721f2c5710f8622941efc3e509210f762b783b9045a11ac70c43d986da09d21b8c09f0db2016c76c8135115a042c093879902b606546a787be86b31f3c45a84b919860d5637c81490a090d462bc80c11ca9027e1ee835907ba14541a8837106aa108c22f83d9013e159447f858907be16bc437879b087e23aa1efc45f11fe162423d835511f223cc0298441122d0d5622f835507bb117404f845f0aca05f41ef83dd07d6113445043eb88ba0f6404f845f0aca162422189c5132e0e541f589bd08b62634765833f074e204c40b85e303fa314c3e28ebd101e196c36780a7188216c408f8b5708b226c223ec1250919118e0538c5288bb1dac1a8445b86a20dc4389816b083626f2220c73d013e117c2b2817d07be0f7445085150881110e221845e88a31f0c43288a5032a2d5c2d74441813e0e5439e845f0aca05f41ef83dd0ffa11043e18865114a047c0ca85af08161d3c05384790d9e196c59544438b0e11721b8c37111890f661b881b311890dc604f845f0aca0dc41ec844d08b50f6622183d8889b1cf448b444388861cf42284443813e05f41ee83df08be15942c687fb115a113422186cf081611461b88916889b117c2c68371023e110448b44438a2a12ca1a8c35112390f661aa845e86e306641a8809f03120dc40df876f12390d661ac845e86a3027c22f856507be0f7439f817d0b16228428a844d0f9641ac43383551cd6242c25083d906a2063408f879d11fe0fcc47c43d9813e117c2b283df07ba1cfc0be858b114241ac4338e6b12160d542d785150f9e22d43b083d9088623fa226c09f08be15940be83df07ba1cfc2c5853c80070d0c0014441813e05f41ef83dd0881106e3ee84a10b46057423f850c88271c4c01343fd8e4a1d321edc3ab1b1d0dae1d080c7032d027e04f845e835f168402b81aa813f230404f81af06a90b1e2a18452835f0b1c48b809f058e0d6415184510a2a237c1b588c5035e23ac1d680bd07b323142c5875f062e1be447284631ac10dae479858b0e7e0f7c1ee817f00a623e42b087fd10ca0fcc47f43598a36242a1aac51d12090b1e163809e86a7100402042c786d6158c2c683fd037223aa04fc8c106a6117c04f85630e7e06b422d88c4813f0b1c48588c10372245c1a9845f1182027c475835506b211e41d2844d18dd0d661ac82a30b6221bc3cd8d4311bd0d662d8811f10ce212448283d907be157c261435591f2162c39f856106b20daa04fc8c1012e0d4c22f858b11d612bc04f82a3092e1b3c1aa8561130e11f41c18d4315f2205434287950e7618ec254435586a6117c2c5847d06a9027e1d680970b061d042c5873f03020dc41ec83df07b60f7420d88a11c5a36ec6d886850a5e13cc2068413013e1aea257c3a5052112a608187510d750a8e250857d0dd20a8a24bc5831e0512362cf84a10792015c3ee81ab1ac211fe289852101450d4e460835308a3114448b447d8682237a0ffc58903fd11c61d3825e86a7117c1a9836a88cb0f243898c6288c705ac462445f86e2244222ec5891381116e1ef83dd02fe163445043538b1a0d4a224c3891d95106e2af85611369039e07580e7002d0d4e0bf83dd07be1cf42b187ed10ce04fa163c8c106e224441a98563122e0b1c26d844908361142163c8c506e224441a98563122e0f6c16384518ed62472224c1af11d50dae0d688c486a70dc448883db07be0d4c3f28ef510d236b21a9c3711222161c26d8353122e0dac48e870311ca1dbc475837112220d5422483390682241446f82b119050d4e39e83711222161c1ef83dd08b61cf41b8891107be0f740d785ad114223ac433835308a23af4393874c86b30f7c1ee835888b723141acc17f11410d561ef83dd0b5a0d64432835506a61ff2228c56307120d620eac56303aa206a226c7511d690d6e340903a86b30f7c1ee825f06b20d6c45044498abe12b41b883d907be0f7406f852910ca36fc6dd87fc86d711241ac836a8443047c11044498e7e0f7c1ed83dd0b221bfc81544459f2e110e23485bc888331042b88ede887f027447241019d7a) (q (ReplayFast.packedGroup 6 0x60c1f38a43075206b44ef860f0ed60e8c33c8aa704b214c4250857b197e156c52b84b10682118c1364259804a417c1a08a69142a295c0b5825888fb3a9c513444d8c1611f21f3c0f7058b29dc23d8a7884f327a42748a3681ef03dc1628279089a0f9c2ef8a4b149a27bc2c58d9d0b5e219c4378ebd0f360fb21f3c60d0e7e182422684c7075616340bf82791482235c2b082d70b5e362c5d18d9d1472219443386190df60a8c75c882b109229140cd851d00b6290c21683e709321fb2044c0c70a2219e4044460d84f20b14526460981ee3d42263c27901ee27ba223c195092202b4055865d0cc612d21f3c56101ae1a1c1f38447106a196c0538263012e1b3c08f84c687d3031c25143e787d20f9c25a40898112025a27dc165016d09e622682c501ee13ec13c8561153a180e0a08a9284f303dc162844d09f6136c30182c5089a03dc27d86091b16037413c8a568c1316342d7860790de1e6c1d48d3084f30a7c6c580dd145a19e46c580dd04f1096633c82b1097a07641a2836d048a09641988715008509e61d48279142a031c57d44fb93f228142b0845913f50b1622684fb0ed60b142c685df0b5e21bc3cd88671d7a2904525838909a61d3451086cf07e20ce41c481f11d9628e451d86ab14110b163b584fb089a136c303854d058a2a6a303c76b089a13ec2b08d8b01ba136c55282c5875616342d788651d72066c437879b10ce3af46c580d902fe1cf41c4874d07e209dc40686c1058a0382301c3ab0b1a16bc4328eb9033621bc3cd88671d7a362c06c80dd02fe2a9439e83890e9a0fc40f88277101a1b4407045cd88922a9227dc0f713f203dc4f7844d01ee1dac14f89ed1406136c4fd85610b120fcc304850110ce27344fe8ebd018e3f5425189f08963090c122843485970e6c15282cb09a1113651e80f714ee29e44fa8561065f0ed42e642cb83b20d320edc29f1469043e53b8a8109a6289a07bc1db065e03dc0878a4115262a742a6844c821f03dc52080f7065e043c08cc29f1455043e07b81db0c162a4c2a68a9b0b1216bc4338ebd0c0e284c0d681d913ba3b6452a40f7865e076c0d680f7021e184c301410f81ee136c08c856113a6235c5218a4d149605f42c4842d0e7e2e8c6ce83f30d0e1a2c43288670ffa1f1475e86c31d5e1ffc591810f0cc612c4306426f8736134208cc3a90ac209bc5538279154a162c32d811884df0ea42b0858908b20fcc55d89e910ce21bc1c487c51d7a1e6c7578e190ffe2c8c1e7811f014e196c36782cb143e09bc53040f781ee13ec301ca2113a6019452544fb89b6183c14f8a350c12274207bc4fb13be2a94305856101ee2a7c20d8a69067e07f436c847d14ad16ce19c84d089f7136c27d855993a6182452544fb8ac216241f988651dfe180c437879b0ab20ea44338ebd0c16136c69884fb08fa16cc30489d489f713ec57d85f083b706b43b5832f03b629044ee8a93153a159422641db8ed60cbc0ed85610c26290c2c483f30c2f219c3e28615944213a44e946138c1e158422c8611853e28da0edc5610ed60cbc0ed85c3148619e413cc9df154e05f41c3873f0b162e8c2d7827910ca219c4378011142a1f143cd8eaf1c320f3c05382c315f6295a0edc3a30ac21dac197858907e62194433886f0f8a1e6c33c81db13a629340be83871d5e386439f83ad1b3a0f3c05386f9067209b411d801105860bfc51c8b971475076e33c85610b120fcc43387c5074611644f48eaf1c32047c053826b04da287c0ed837306da090c0d780571f5a039a307c29f145918362e584ba8c170f2406180b901ea06ba23ec39b0ab2181c13681e503ce090c122847c8c07168458e83c10d0a180a197c1ad14f229dc26d89d9065e2a04304c73d02fa10b42c4856101ee0fcc43288670ffa1f1475e81951882206c20580ad021e04b436887bb093d0cbe53b856114f228f43b58a83076e0cba303c55904d514060f68ef70a01181601e826c83a7074c1bc460381aa17da293c58b0a4d18063808a628bff1c046ce45fb80fe025a252c4a5031d0a56120829480430084362441b82d61c4c20d45f990ce134675e885509a117de2c487de8be729a418b8aa6852b083414a803b06fd0a5615c820f052902c63a180b08be3273c50e84c1142d17b629f8fea8bd7167c58e43ff8a420ffa2f4c9e915763b6453043ff80520ffc32184248bcf2cb47ea8b28894f3f5459742db95ce206c5714185894e061213fc67b08a905960b282da830b1c3413f41478f9e3ae43e28ebd10ca051a08bc185022d17960ec88731da5099e136860904cd17862c58a048bbf158c2b08bda8bb70e3c1c68af68b930e542e445cd81ba163a2e4c8b51dca22e2134c70f0e1201741cd81d90c9209a43f78245024917161cd871e8a131bac64b40778942142403b8fde8a6f14dc0cf45c3875a0ea45f045c18afe026227dc4fb0b650b5e2c582d71a8503de260851d01ed16de64d80b3195d104e2cf84128aef158c2b28af689f715dc59140a389f6028a10bc241042d16ce576809d17d516961c48387161908fe3a18241047d16761d58d308b1f16343e640a38fba028c0ae43698b1e0da4531458f86d216020b6c16d02ca005a2c0c341149d15de40d83890dae3b2c5f345738712162422e456790d60cda2acc66d0cea049435487dc8aaf0eb4432897f10dd) (ReplayFast.packedGroup 6 0xe962c683a503720ae20e1c47b154a163415c8ea70cca0e4c45280050386114429842b9889e11ec15c444f8ac216bc26988671b96279a1d2c3a509b628d422781b913a1113e46883bd0b1a0e541e88c471d72289466185bd11520dc41a18a22874b0ef42c682410372352c43283f313be2ff455242078d3e081a133c3bf1ef908461088296846b090411a405d877e06041d08241018e3b6c13384c300ba016455e4131826203a40768016852b0efc1d08241089e2e7411a80e900020a521bfc05501310dee3a08181074a0efc158837f048e13342c1820f041a026402185fb00fe19c41bd428789460acc05b820504220d341438ca2889f0efc0c083a10482031c17084c304ce018220ac05d05c110361df829720ca083402042e7889e0b9c11a434f818e0f9a0b2c8b109721be47cb86851d72330c0a485bd01aa07041df8451115208341018d4b20ca0d3c1b2807f02ca02dc0cb85410a7e1554289852f082a10340834451877e15f475c88b11a9607041b28247041a010427d8196822f352c1b08cea81731d041df824107460f9c0c380c3017203b400b811702c90f4e1f98aa687a30e542b08450868f352c67741c3945a2a940e185f2866311ec742432387261172084c1b913b9024e1cb81b906860ac42408ac28067024c52081090066024c3b98a9c821300cc0d980930c0627e2049c109012609f623d8a42821300cc263809308f62a94084847b04f904260dc81b308f627ec23d89df076e162c3ac847b09b6042445a87cf0ebe0c5c66185bd0be623f437c814906e2141430542db8a3a28ba15cc9df00ca2a92154c58910760fca138cea71459024e04984c700660aa413885c2855300cc263809304e215842d881b30ee62812138c27109b606e42ac8a4284e315842c685af10ca3ae437282db04e209f63b98aa684e3123c2c685610b5e219475c83b5033605242c780d50a2a1b9443387c5116212e47cb86f904fa0f441e983d50372143c13882a90572144216dc773066215841a381b90b1a16bc4328eb90dca219c0cc82db1d7a0c8a198c58d0ac216bc4328eb9076a066c0a4858f0dca22c422f84b91f2e0eec37c828503720f5428283308b8706cc4f745b1876e194434681b313f5156e7f08e10894f280c75389ec88bf1d641a340938ac200cc3b98093147e2a442c583b70b5e1944432868d06650d1e2d888651d721b94199c8b10be5024e01987730ac206cc0498515147e2a442c583b7060216bc37c886513ee3ae41db8cc30292143c7f083d50605024e01981b901250c8e5fa8fd51865024e04985b110ce1f1443288b1006606cc3b984c70666117c1cb8343068e0d0c1cb832288bf16c44338ebd03661dcc50184a7036616c4432835f91620de44fd4333812616c44338ebd10ca00cc0d98773098e158416d85e9036616c4432886705b60ed42c78eb90dca22c41dd8f97050a0f54198c73f02fe203c432827505560d7c5528395071e2baa16dceb90dca0eec3b9839706860b6a15cc33106660dcc15b82b90416082430243478ab62b242688b4886471f140d983790bbe2d142688ac485b70ac413a85c3090230ca049c03303661dcc2638347037200cc1ea85b110ce3af42638033149a117c2c685b110ce3af43e28865116200cc1dd84c70ac2169c1dc84b904ea0c0c37c82b106460aa416d850f20d214bc2a4853f149639f40498c40868f06e41a385b110ce3af42fb845f9582179c596839708bd17de1a385b110ce21941dd877307a618341dc827506060dcc15b82b9041608242fb860580ba1812306cebd17ca2ba47538fd5173213445e4427d850209f472b460b94ae1b944f84609811e041a2fbc6170b61177e58f84e91589176e57984e9173d170e58186e51591156e59384e91591154e02188628a23277c2748a2c8a1b0edc4f744fd954e29343728a04898f1de401944b18b120fca231c51d151111662b0845886fb0e7c1be43f38ac20fca1c0c47b0bed028e27e80a285cf0b9c2a9413d8a2e04f2130c37304c1087e1dd83808393087c0e4432386463592226c3830bb50f9e1d18f0484d3090410a400b877e002a117c3af045d072e1c381ca834f0eac0d34089870a0e0c1c38a3714c202244f440f78f920c5a019c0f700662a1207bc0f70066025e23d8a868067025c54983e70066025c13489f9075616245208a9b0dca0e24153ceb9088509662b1825884d3025c54982a704d10ffe06e9040854f025c52081410ed62a72134c097006627e212cc38904bd025e1f3803301ee11ec04b8561148627ec552829f145a0e242c68a430752110c0f8845d1d7222c452b8a9f1d5a052412c8aa709be0a9c73942598a4212842cf850d04d2285204bc3e701ee11ec019876b0b86158452189fb1ea2183c1d28aa70cf2031c288809704d609b416f8245012a0ffc29885d28067118c12c83e7089a2a4c2c484b114822a6c54e83890066110a226c2591526118c12c83e70b12290454d854d0712117454a841b14ce0cfc0fe86d914aa113408c446384b2118c54944b187520eb45ee44998aca0e1c12f44638b1206b41f38a4113ba0ea42b283870ed62a74346829f1c5a2be4515851d068219e454a8cbf14a909660d6825901ee0f9c23d8a43154a277c1d483890212204c69885cd066a0f3c52b8a69154e0ce423242598e82158407b847b0b42)))) (q (q (ReplayFast.packedGroup 6 0x204c55582cb07d22792176c1bf0162286a131c4150cf229fc13181be85ab15bc1d4834104ca350c11680f3102202b40558eb91162042a131c58306d6031c131811f04d61b3c0e882ed14ba0e0c1a08d431da20b5221aca7f08470a7c52444158ed62ae212bc11b04ad103e0da89cc881b0cec4eb44018ade3862085ccc30b7a12e408580d90e02004a1feca3d07f7050453c43f58e0213b20eec3a30cfe0772071c0e307e90fde4ec8a7b025229421fac62f1fc20a5a1f1ca69067e29e21e9c065078706e44f24041808229621d2c1bb13b10df608580a086e30ce41f843358db20d040e5423f83020e8411f432f836a280a193c1b513e90c5e0da89f885fb052417e42ff95660b5e55d8bd114e1019e1938066858b158c3ff4261894603d414b9017041a098405b831d05650ae61fa83f709690a8e158810f073604ca143c57b0dd23342126c345187d090e0b2814909e1079e2d180270d4203bc190832b02b9025e04b847283cb1a8407e416587ee0fd42234083856204e42518c83068a0df200ec10f003900f63a183c712e609041cd82bd1c9203a402f803d081e020a0a8c47b065d04ce75e87c51089043e0ec810e803b1d0c1cd878304860f0c1588183130604cc17b86e30dd60074034869d0fb904ce09d813300fa039c0ae410f8e860e6c3c1824307860ac40c1898303ce0794034807d0fba159c0ae410981ba302a058c0c7068a076476981a5048601fc04582091cf1025e1fb83f50936111a046c08d020d024e37f8c2e806700cc04b83c70b3e00c40498a7711ee169c209876b0d4202c4533854d153627e4126833f071216340f881a71b1e097c1f8844314aa05240a58151152a14544098eb90566202454287c5033a100424780d50142043c14b828713b9025e0188a9d00660ae4018809314ee025c1a78a2b070a0b140188033035a27e415c809314ee0eb42d38165021220447798d31152a0a8c52a40978062024c53b89dd070e025c162c0f714cd025e01984c9012d0ae6018809314ee153454d829587120eb42c58e73066a110c40988b11d7a0ff47124253875a0eac5a14197848e0d942be8197081a03b402040f781ee3b2a126c3a707562cc20f1c1651021042643285dd10dd025e7a880938062024c0d989f8812700c40848031152615940188773153a024c04b851d03c61de454d41e38772162c01888f709b6078c53385c71cce1c042e88ef901b6052c05a41e391ee0bec070843f14a904c615883430845038676c88a51d72330c1b885bc812f0ee42f79040812706cc3bc877300622a7401889f90772163454d854d006616bc18088670e023af45338fd514aa219c43283431152024c5a0403181c211ec23c803100660f140778c6b02d2058c0d681b307820b1404b8a6913be0e9c0878a2d067e138a087c241007a043c36240e1806200cc1e280ef18d605a40b181ad03660f042d380b10292158409881e3049a0e142b082530b120fcc433886f0f8a1e6c27480e084a72a9c2ff8a68849b15844e88a25146e28b40be8387074e0f8c39f858b1b3a0fcc342886710de0a643cd823b03520bfc3f141e3848220dc01e86c505261a1476981f5174629841418a72826315845418a6313b229e409883e307e61a1443388370f8a13a451340b18b42009c38787090d42104c3b9876b078a060c077829705ba05740d6906507f60dcc1b2824900da140c02b84350c8e078c04780b1047216141a4813b1bb1070e24987fc826f1aa404c41318b12162c607410f812a041a044c03d07cd00c60878031006604c44fa841313e60cfc1d3876b140602242f1866513d9043e01880330262043c502858b13ea15846ce85af0df2219443788b10f360c5c6a189f313e2002c4f541318ee61de40198031021e28142c58a030ac216bc269886713da06e41cc8ceb1399043e23d89fa817304dc098840c806300c4019876b08261dcc2c68089017211ec5528a2d1d4e22bc3cd810f0b9a29a2087c773058903864ec8ecb13ad02e62b085af021e21bc3cd80b909a60e147658a70817328d42248a24811300cc2cf80270e1e1c243b985a7082a06fa018c033074a163401880b915060f4c04483ab10ca21bc75c879b1d5a06744998ecb0292035419c8a731a2e287a05cc03100660e942c685610b4e02e423d845f01c222c40b285f281c3204443285ad058a14c46a182a314ad02e605c83b90e7e16340bf856109b6169c2d783010b1e2194433886f1d7222c4415879b1986016c0df81650c020e1449985570b020afc37d80e1002217cc1298251089502e605c8561038611ec51641c3944e0ee42d386510602163c16b86850e0203545118a25052e0dec0df40b981720d3c1f380a70ac216341dc81c308f6277c53c83dd14d1070e2d7830110ce18043e28e190e02275a018c3a50b1a00cc0e18a8307a62aec1d5886510ce21bc1c48eb91d7a1e6c4998ecb033a3a9c19c8a7301aa00c451b41c380660e942c68561052a093415c81c30b1a169c2d7844f02ca219214ac3a50ac2114423d8a2d08f60e94019858d08be0a545528a79079a29a222fc3a51ea111461dc858d006616bc180886510ce21bc75e879b089e26bc08783ed1469113e1dc858d0b5e21bc3cd88671d7a0c0430083ed0e0229c21d2c0330ef216341d283d31576219c75e8ea7146e0e640dc8ceb13d1) (ReplayFast.packedGroup 6 0xabe33e85c081e7047c07942a58d6e1ac404c824905b9094e3a88c7684630dcc1ec422d8682361a0e3c4950a3203920e2c1c5038e0042113c3b90a19089636c838f060d088e4e6815513ad064608f819083870e3c1ca89d482eb12542624171875a05c444d405f856225f4591405d80be1dec02e40b58dfe28c2057c6ff13c5021e37f8ab280bf017405780b5010e29dc3bb8a810ada1dc454181b5037627d44ec805f14c6399c2e388b50596294202fc241077e0d1c5ce8a51041a0e6c02f834a822f16640bf873f038613ba085cf311419021e12087710eee06d40dd810b02ea0eb408b89cd066a27c404389ea822f1ddc3b881b50376042c0ba8599022e088c1e68a0c84470efc4d78b9d102208341f8805f03160e6c1a541178b320eb41208d550446021c1b483f11022045c409408784a6021c25e4175940a27a41d5833514c20e6c0ba8b4f143d042e55d8a030216355450e4223879a275a0bac9e914e633ac0ba410b9576279c1fa8a70816b017405780b514ee2a4c0dd89dd0eee2a6c520831707520cd452a86e5044a076450940b580ba02d4085410d87f62a0a085c3270ee203ee1fe8a8281e30e5407840b580ba02bc0dd8777016a043407d81b513d503ee50e8223141216641e683890ada137c088874d044e1b3c08f80fb0672062c1928a0c81f704440ca80a70ada07ac1d6810b01f62372111c9d3039705044ef40fb87360cd40be83890e7a363c01781cb045a0f3c32d86d1015a204c13687c5059608ec11382fb01f504363b88a1e81f71f8c08682af0f1a04b205ac0fb0eee02d419783890ada0eb41118335054a029c200899d045a1f2c32d8339115e1d34367825d04610a963bb80b5065e0eb411183350462094e57d80b30cb60ce401740b383b23b4c2f280b3034908c60da89f0844706ec20740b583761ddc118856d0376094c05a80a708021f0c3e287cb1162204c45783ed097102d62cc83cd0ada07ac05a8a3b14720d14158839b03b2088c2f240b58ada07ac1c484df02221d343a781ed044e1b3c32d811f15f6237452c80b51d02296a129c599079a07ac1c489d313aa275c26f8345056225f43a64231949624544f382d514be0e6c0ec810b06720cfc53882b105de047c113811184621f0a085c56f075a08b405680ab0b7603cc4088eb911622eec08540fb83761ddc3b88a4d157627a41d48335071229841cd81d9054a204c04e83cf14e60ce415882230b9d02be02e8111015e28ac3b88a9d036a27e42cc8a7704a61ddc54d83cd14ce0bb454b859b01f62a54250851f037613bc1f289dc81f707b46c780fb11490bb62cc83cd14ce099452a83eb142502be0578a270eee2a0403283a4815f06d43b880af146e27b40dd89d10ade1ddc1768a3481c7038c20142ed8b3207ac1e68a23144a0fac50340af837602ba142c4e90f860eb407d84e2815f0a141c281b50eee02bc2b680651d4e27344c081eb13ae273c1f589d4815f0eb44f38a0309d202bc27183dd0f860ce44548a70850b1dc44f484e90f9622bc3bb8ea715750a0639f84950956226a088c2ed00ba0a140da87710222288403281bb13a504462b68399144e234451b89ed09be07ac0f68b23145e06ec4e880b51462104408087271a4502d626f81ed02fe16641c483a90e7a1bfc44d85d1116a036414082770fc602d40888ace87330a7c4fa8a831d4e08c4452433d853e281a142c28500b90bb653b8a2b053e2902142c77704c72a0451a829f149508be75c86e514f1017602e8285045e1de455b81b903662794500877317fa2ae2117c05d0366292454c8263156e0174142822f140229741768a6f121e1dcc55c8e670e0222d445c85d10f8a3af43ea80d91986052c0dc89e509820282176c399068606e43b989e5157213441ac422f949228041c7856d05da29bc156833d0ee62ae41178cee85db1b641c7856d121e0bec3b98ab9060e03841e1428580ba2a641318a3307a62ada131c77900b908ce142830a80bb017454c41e19a8e3a22034cab917de350a02eca7f04c601a412081e1156e15b402e80ef03ca2ae41d6843f042a286a02eca7f156e28041d5843f00ba06fa0f0c06904c629fc1a783e713ca029c20087c30f8a3ae440981e114021dac0778ab9030e24d42dd41e1869e27941c381e11d9629ba0f0c1870ed603542de8ab880d3098c53f8a33070a0bb455b856d0cca0194753800713ca2294457879b1d9629bc1df81ad140207ac1f88a5d0672286c1ce800b056222a410184cd157201a40f0864704650bb653f8a3304c610d43b580ef15720eb421e893509c60bb221ec1ad0782279455884e90d32226a21aca7f14660e1450083ab086a29bc49a876b1572166465b44359402098c0df81e38ed62ae40f18a5d07d6286a0f1ca7f04ca350c0f18ab084c729fc52483a904c610d4519843d156e15b41c4843f035a11244f28ab9066a29741cd8aa30d1a0de42ca8af90b6622d221fca7f14de24d421f81fd0db22972224ca7f071206b44f2833514ba0a8c1cd82b1003a043c4098aab079e2f4c19c8bd8887b29fc131843514661dac55c81ad13ca0e1c33c8a49088e2974551868d06f2165457c88b50672286c3e2843d0b89111e53f8d4316a22042176c1ad13c9098e53f8a490752280421a8a3304c62adc2b681eb14ba0bb421fca7f071229bc49a8ecb1b1e)) (q (ReplayFast.packedGroup 6 0x3ac2c4856503662a04541839506f222d445c87c51d7a203c260874f0e9a29ec32d86cf14ea018c0b2c03314ee059453e40638af2018c67e85510322135a0b2c47b0a3616a2096c4c114d504662728a2e81d700740d98a78815b1de454140ab8b1615942d688671d7a38b439f817d072a00143a6803f05c9024e28b8aae803b024c00e8a38813f0cfc0fb4093803a046404983a9003a05f42b283870462162446e80eb0066295452d847b085a12c428d886510ce12643b5884f0f8a3af452f818f1d5e073439e8501015a02ac39386d10ffa127409681650f6611d404f84f081d71dac245838707520f2c52f845d14b2090c52d83d308761264433829f06d21f1451180eb1d5e19ec17d811f056e058471a4243870e117452c85b714a5024e00e8119003a1594121803314b6298428d809284870e1c2b283a9003a08c42c4832514c21a3457c8e2d0a3614747618a5b00a62962118c01d14ad04660d689d4803b00741218119031200cc08e8a47148210ec432886710de22c43e2879b0056185404e8a4d14760a8c3b58a4a823306b408c89d2836f0e7c19740eb81d6335208cc2310ed6046208ec51b148d046608c811d1b7a06dc4338ebd149607b4522411d8462122c08c83870aca04740db88670f8a063c05382eb04961f74354845485d721bc3cd809d147508c608c8327148d0466118876b14960bac28e81ed1d7a0462175c2310916292c522857900ee145408c87c51d7a3abc08f81cd0d9e3c0a118c48b04fe293424585650b160eb414a8a4b0e820e7c33b857f197e08c4522851d06b9090e0d689d2836f15942d6843b0b122f7a08ec11d090e28fa08ec515010a292a08cc56510ce06dc521410f8a36278a057c4e9146100761d480af0ed6043c08c81ad13be16244f389e30ac60e2422e851b04be278414f833f13a200744eb41198ed60ea4019848b023200cc08e858905b606b44f389d7067e096208ec1ad0a2a147403b89e0823306b44ef410f815e1dac1d48565070e0464175835107c60db412f85ad06720cfc43387c51d5e047c08e839b09a229c40878f68823b15942d688670f8a3abc08f8ebd10ca213c1c383a904be0ce414f817d015e168c1e481db06ba28c419e88d114561cf422e81cd056210b451786cf0e4e1b4445082f909261274121811c86db1dac17583e306a20f2c28d8dbd07ba2acc54b801d06da0fca1f1c351070e15941d48f71154a183c12f85ad07360f6619c85f885d70e1c2b2876b0752122c175858907a6097c2d6829f067e219c3e28ebd031e3abc053811f07b219ec12d8afb021e28321ecc5a7146a11740e682c5145e1b3c32d8cfd08fe3d0a1e9c5150a3636f41d2c08515650bae1d48f710c1e19ec12d80cb15f6043c1a582eb09310d2e1e583e2823302bc019848b05020e941a5870f0e1204621d2c0af05b600cc1d483a4823300cc16d8a6900a2122c08c434b815e00cc140848b05b60ea43ee86a906960e962c4835d0a2a147403b829f145d0d762b283870796097c19f831286970b6c5348033023315941d4833f18a6029c22a40af87a602bc0d68e1d023200cc57e8dbd06ba0d2c4f4435d9c3a00cc6de81ad15fa0ea41a58ab50b0e126419f8a1f018629ca1a5cc2f0dfe0d2a08cc0af03b20f4a057c3d9074a0d741ec83a500660d2c28d80af0ac20462057cc2f035a02ba1d2c03307ba0e9430843dd80660a7c6bf43a58aca0e921ecc3d3091606b433b834707a632fc2bf839f0e8218442b283d9046236f41d2c29f07490f662b283cb0256417c18943d38796153a1e1c2951566021c28d8c2e874b02d46174399890e0212165c2a305950db6165886686a3161c24b42db87920f042f584650e2605ac19b834510d504ae14f82da80ef168c3a1818305d210cc21884a10a1204942468077025604ec1a8435d835a27a21a5c033152e11645504347853e2742198c51501090cbe3748c6e864f146c21d8865116200ac52641f78e0607da192ca5f14c20c5e2b18294860f1bfc1b743039d7a1022176c33109d10b561c28a348503122c13fc0cb04fd09361ae827484971c44385820b80a211520f1c48b1a0d078632d897a83b31a04245903a823b047407381aa818719e425e824506da387433c8afb03b20d1406185c510e63d64021820b049901f603e81aa805300a433c805d0196078457d8a1a83c300a402e867901960e8c76d877905d9071e15081be805328cc3bc8a7f038e06b420a838513ca05f41d68029073e01742bf8677197e122c3a08aab0ad6078c558823114de1c04765881111620782118c783078203d4077824a84133ae411883030b7a082406a80c11192005a0f1c591050210ac70041c7838e06243bc81be838f1de453f8415070a071c5378a010e02200c76541c78ef227940f182d480d303a483240298ef228cc52e8a7f038e01a401489e514de0ab41d3817d07161dac55c873f1a861c042118811051203bc1e28d270021071e0df806994ba00a40d68a7f14de28043b5806880531de450d8a7f060e2c4c17682030a7600a418b80ef06420f04342869515f100a618382ed04061dac5fc8b0b062e03bc1908207042a0f0434d83651872071c61b857b00521aa42134317837e0c1e17681e3835a078c50042fb81821152176c41514ba111c52442d5884628ca091c095090e041a009c1230025) (q (ReplayFast.packedGroup 6 0xea40b28dc702aa29cc14f8a37143e02c4061413f8032039c018827100be04fc12e80d98712158c39e84ad02fe0ea42c3851b03ae39ac12c8d771b8e1b3c4338339053e09dc06c814d0f8a00fc3f180a10556228c4e885cf139d097609f876b00be146c16581758aca153416089e6827f017c0bf83a90b0e136c6de876b05b61cf42b18389027e09646bb886706720a7c13b88491d7a04643f187ff16460e6c155865b0d9e0bcc12e811f02ea285a16dc4db1b7a2ab42af82cb834235da02fc3a900be28140b285650ac2157c4e689f9058227f202fc5870a360b2c1d48563027e09644338339067e0a7c75e89f313d6017c4f642cb8ed6280a138c0e7003227d41388030856f1a640544271876a090c54085630a3609c2153ca6317a22a0a121c24314f61dac0db8a8314ee0a6e2b081648487157c0b2876b150507e61ce829082570a8c59b408594ce2f4454e403180620064073808503f206e43bc82b713fe04ac44a822104862a5a110c0cb095107e60738019010a00c411089ff0ef21dcc14d81f9152e08ce1198a3083f302ac0fc429b806208844f1423380ca2aca110c1b9010902ae2d3851509e6225424383a4806302ac21b803084372aec55784c113d102ae0738085015600cc0dc87730ef2086c250857903f2145417285630442277c2db8a868443050437289e901e21f3a0fcc3b50b1a0b942b181f884371de410d82f9076a16340fcd0410b5a0374432886705ca2a9c4ef822103f20e541198a6884430e5c1dd82b1068609d42408b02843714c40a085388343037455240ab810a039c00c80aa828f00cc28a8d93043627da055c773037200cc3bc8a030156364c4fb85b7139902ae019877905b6280c2f085ad10ca219c458814703420edc61781f906f21bf437d868901562b120d0cb27159219ec0d041478bc216b44338ebd0f8a21944588e4f0d9e281482f8379158a0884599401d93da280c4fe801d140902160a380e7003202144ff827f8ac2090e0a88aa0810b051c0428a96844f0e542c690411b8e16b441d80a8828f0214019412b876a410406e8aa082130e540a3408582560b2c073810905d60bb411382ed056e122c13f83890486145404283030f9d021628a86e5010a2c02121c2b7076a16348208259053e037419c8bb904862c0213fc48b053e09fc5e24227856e0ed42c682fb0712089c14d82a70dc9089e15b82fb05d219ec0658afb044e2b4217dc3b5186a30c428e83fe85db0ed42c685a7058213cc17690410b5a03744338ebd185607b461842ed8ac6157c61a42eb836e0a843b581d905f20bb417d829a821304ac16580e7091616340848af50aca0bac60b839508ba304460583b501ba1b9482087cf0a2a0c0a175c76b095e3062084c3b5058230446d2855f02124102172caa502822aea095c0e7059604ac17242e98b1a2c146bb85ad053e03744338bbd0ff22eda095c2eb050204ac250857905820c9417483270dca183a193c5150f9e0a7c4e880f114690c962b1856513cd04ae09583078ac6157c55642fb82820a7c28e8bc285f315942af8b0702822bfa176c29f1aee03741da85d3177d0bae0db82a103b20bac095c12b05d10bae2b2855f13c10ba66bb80dd0c1d0b9616580e705ca153c1da81b705d2157c28e827085d330240a08c1485cb0b2c073876b05ca0b042bb857909420ba428a8a790dca1f3c54080f113b10ba61da827085cb1dac1408c13076a163417280dd1b064102172cc0d18120c8c5d042cb8032039c4fa828105950b6e2b18565158d0b362428c9b0dc6417408e42cb853e27b215bc56308d50a8e16081be853714746154271a082037453c4243873617e409f422787360eac2c685630b5a0f6424c40a980b60df40c6401387223934054818d0072004a073c0e71471082632d829a838f0ee410440e78032039c4f7858d0372274c2b281c7149a089c0b28a4700661de42458a4b072a1174522833120be371c1b783551475071e3b980e7803228f40e38033148e27bc520858701ce0eac2b085ad02ca219c5268ebd0ed6292c0eb8259058a3a9c36783391412196c12e8a20838f28f424581c713de292c121858d0582274c1988077027d071e2d381c6848727bc5258a450b1a0e2422e421b8af2128464d905d0a121b8c08ec0510809039e26d811c803306cc00c401d872603aa00cc019003a28f200cc1b30032007452840a38ac6059200dc51b0dfe006a031c86702790066031801d036606b44ec856514f2162400c80e714fa146c0518a7708f616ac433876b05962a02051c1b314f200640738589035a27643b580a3072a2a02073c281006500662c481b3035a27642b28a27003229f428d80e705da29da073ca2707221624051ca7d0aca1dac2458a8108ba39ac53d807780ae219a00cc1b3035a276451383910b120b6c10d80330ed60064540845d14f5015e2bc87c51d7a31040ca840b0922047c05386cf0cb6115c2a88d588033122c2d183c90e86060c1748077086610c429080a300ae006400a80c502760bec72986730dc60b340928bf30d3a18e202bc05702ba0acc0734105820a1152118c8671d7a17c20fbca8114f613d451341658a360c1a031c01d00c606cc0b2419184e22a4a0b2c1ad13b103ae2c5845c80c7159400e80eb00c616240d98a8306f222e44078165036e360c2d64063803a) (ReplayFast.packedGroup 6 0x2aec48d80a113d102d64718a71044e275a051c5a7003a06dc00480a3140a1dcc15140a3801227b450183930ac6162c82f812b0b5a27cc1cb886705620d0c75e80d9124e1d3200ec0a3060e030c15f801b04e6002400283510b5a219c75e801d010e07dc6bb80d510de1e6c350816f202e02d40fc80bf00fe083414b40b5860e08c42d6408780120afc00d82730ee6001200eca0313da31cc4fe4005860e00745a3817f0b5a05d4433873f07723af4716836f1b8e410430c8087016a0e4c002874d007e197c2fa86bf097612dc447869308da228408984e709ca172a061c0a3060e002415f801b01861dcc20981610b1a16b4433886f1d7a1e6c0c8c1f702df1634075833f1d960fc416a416193ea280c4fe857313f5030e26d80a3060e002415f801b003a16342d6886510ce3ae44588ebd02ea330c2de84b90292035437c80c303ee05bc0fc80bf00fe0584183905f01d505be183858d0b5a219475c8cc30b7a016c1dc88670f8a2b8412f8557067222a40b740c38372030a0bacabb146e0c8c55740eb94e229ac1918a2481871dcc0518009064a03ac2c685ad10ce3af410d80a3064a00243b980eb0b1a16b443387c510ca22c475c84db198616f425c8f970292016c37c8505018611a4293816f93ae29ac4718013144903ae50189cd13fa28141ca80ea829b00244fa8a7d04860ee454140a3857e006c0a680a303f105363bc814c82cf00240df4161877e083419b412b8ac6162c2d688671d7a00242d38e7316320e4c272812a8147029405180ed00fd051e4fb8485028d04561dc8114810b00cc0428a9682a70a9c53e414d80123d420a1ca67144a3a9c538413d894e27e209bc3ab0762298a096c0d300662d1c2d6886510ce3ae445887c501d202bc7ca80850de612e42ed40af80662a5c05789e281d327e44e684e913d90236243808c817703b420e40a5848e03a421980bb0149046e0bb8c9e80c30f1c3b2870900c104561d88a7281c717542eb82ae81170ac4133800105e101ee045820500f5034e2b2856113b902666738866811f121c20f405f8066017a03ac16f020d018603687f2806303bc1e28c6b02d2058c0d780c1006101261b98365199900b67068860803f06445524009835a002415882bf003603bc00f813d068a11ba00fc2bf003600240d985a70092136c03a877d01de061c0a98587005a018418e82970d5232fc00f406183060f14158839f099a03bc0d585490a7e018418f82970d3e04da030c337041e154c1bf402d857e006c00481b30b4e012426d80750efa03bc0c382b102a6161c143801f9b7a2bf42d68867002b1f140a64009802a002402484db057e006c2d381b301de01d4103877d0e3632fc15a8054802b0afc00d80ef0012012426d82bf00360f142d381b3069a01d43be871b197e15ec70e82b50ce21adc359809900c100260d6802d0366012426d8dbd0b4e14a40a98587057e006c1e28afd0b5a03bc03a886f040e1df438d879b025a002400a801f0356030c29f847b085a0a9474f8e6d1be237d427388a0803f14b41cf80ef040e0f140c1811b003e3d6426680d300860bdc10e822902860a5a00ac04909b60afc00d80750e3603bc6de85a70a520f1400a81150356030c787853f08f60a9474f8e6d09d63a52004c2bf0036012426d80750e3603bc1038dbd0b4e14a41e28009011e06ac061853f08f60a94071412d93ba299c04e8a76811f0e7c1e2811b1eb204b2004c04909b60afc00d80750e3603bc1038dbd0b4e14a400a8115011e077c11c80c31e1e1ab435c800901c500b60d6802c82af1a7c108402d8366012426d8dbd0b4e054c2c382bf00360f140c18afd0b5a03bc03a88670efa1f141cf814d04821a3c07e82930fe21a6c0164099873e0dcc124825301321a7c35d4153857e006c077804909b6169c15f801b014601d40d9877c81c7136c7458e6d1d3e13ac74a80e30c921cac74d414d939e284c2748a06827f0d1468b413d840608540b3834502c2091c00b81df198e0692096c3c50306133402182f282370dcc08d404983660122061c33310c9012615f801b009200cc54b807514fa2ad4061847b1541030e2b083ad01de0c045d187010d0a29b480b8a1880930afc00d80ef0b4e122c02480a30efa01d607785a303ce0af4350802702ba0dcc1b2829705b218d403a8fb105ee055c17940a389160e7c33b8c6f0dce1b8402c815f052e1aec3158042809303bc1e28c6b078205a40b180c10062041c0d7808f0092011c1a681a50d89017e54b823313c500c612388c88037017c018858701ce006405183bb05620d0c09e87790372006c19283b5018612b4735886510ce3ae413a87c503361e2448d89e91576054c0a680a08187030c432886704ea3af410d401b9406006c50240d9940612044e640a380be00c40738019027a1de405183b505ae158c0dc80d9095a04b40aa81ce814727cc5018a05075e028a09ec77300bd04b64718a7113ae146c2b1822681b3136c6de80c3160a371c433822302aa3af40968a70818704f42c384db1b7a16b42b18aac80bf039c01882710032017c09f81d709b603640618abb02ea0f0a061c51b03ae030c0db85650ac2021404189dc83af0ea42c384db1b7a075c2b183890ba6117455741d789b6075c5568abb0abe0f0a0ebc4db1b7a030c2b285610abe27841508a948187))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac540414d8066052c0698133027a11ec0a1838d025629e2099c03306a2034c2d7886f0f36052c0998a7d1a862ad2099c0d302662a0c4f483870255052e5238a3d04ca2932098c03306a204fc098413381a604ca0a3c241030e095a0a1c033154211ec082413f84fa290209ec9dd08f6277a099c51b076e00cc1a885a910ca22c40e98f530ebd04c60198a4b0996291a096c01b003227c2039c2c300e5038e42b80e282330eac08c412b8752030a094c38d0aca030a08cc3410325036e2c683ab0459035e06b82e280930e5402440d788da036c06b87fd097e139c361849e822b0ea4089cd311d8a3f52039c3b70e7e01ca087c67b04b6043c065904281db00cc53e407b81da01ea082c033152d01160228104821f0a040f140b7875602da075c183042d03a62a6805c80370afc00d402186e60082072c57d20cd038e1c4844281c3171c07040d9871a157c09480998b1a02642d640bf8b1602fa061c5870a360b2205fc3ad04bd02de1dc83b5179d02d67cb8685042502ae3e187c5014638e2043c56502fa16bc433886f0f8a1e6c75780871c31028e75c88b1088902862b0815081270aa4274408d878e3d2c14e86f903ea0a22043c38b0e7e0eb443881a8810b33e43e288670a3a14dc072408387f21f24006407f8a3629f2030c8a5115a3ae43cc819b00bf3ae439e817f033a071405440358a3600d202cc2b108dd01561dc8164807b167c01386a10079012677c85d1056e12e2021c4b91986070437c855a807b1ea435d864500c100d61d8815507de14cc6e3401f82aa069a00ec58d0bc100262d18026800b001415f801b0012169c00e8003037e0efc120818105cd0076002839b057e006c1208009003a00d43cb803d006615345a3804907d20b8432d801f026e054c17f85e307121d3c45288ad1d7222c44078ead0b5a138425c8058803f00cc4ff89f50086007a024c5a7003a059a01ac01d000a0afc00d8009069e3d4200fca05063627ca00ec005057e0ca400d4005803a01543b5807f003a001402a876b0a9a00cc15f801b06a21a8400485ad003e2194433886f05621dcc75c87c51d7a1e6c09e805f01060fc40e68ead1aee0ce4367814901aa0af468b8ca71bc20acc43980490069020e23e8a7680bf1dac350805f03020e741308db280ff146c01980871565017e54d8a3509d2279a02ac07f0a36020c02a8005003a00cc00482bf003627fc02f8ab50126028c452408380fe146c00e80550a9a00cc00489ff00be2ad455981b9052a054a02ac01d006601fc6bf800500120afc00d8779029a0154041851b006627fc54b89e3050a2ad202ac01d000a1de40198009057e006c2d3871b02e60ad41598055037d01fe00e803300122d1c00284ad057e006c042807f0a9a16b4432886711623af409e80b5011a024c05080a3153a3a9c51b40a391623ae41df8d4b03820a3413040a19ce22aea049ca9715663a9c518408d80be39c4051407f810a0014041807e810b00740198009168e001415f801b025a1c6c0b982b5056601542a685ad10ca219c75c8ebd027a050c08a86f3010a2ad202ac4a3197e015405b80f502ad021e0198351152e28c42208aa0803f00cc1a885ad10ca219c75c8ebd027a007c0a186f30141001600e8033057e006c00283510d42150c0048dbd0b5a219c75e808d010e024c3b581f71aee035480b8a1d07120b1408c8665142502860198a97156607fc5184093810e002400e8005011a00cc1a885431b7a16b4437879b10ce3af43b58190810f00740198dbd0ef2021a046c03306a2150c6de85ad10ce3af43b5813c800b00740198009168e150c15f801b04e636f4002808d029a16b44328eb90126281455a83ab1aee371c37980d5029229cc09f8a1e8127007415f801b04e600240198dbd000a02340a6807f168e150c1d68093010a0dec716836f208220146e34085806602142b085ad06de21947ca88b109f1024e01989ff0a160592046c01d006636f415f801b04e600243bc800480ff00740198009168e034c2d688670f8a02bc0748779029a0eac0b28279153901660498ab4808727f428b89fe803b007402181b70582016444a848507a6043a02cc043003a145415f801b09420234284805915221a842cf8f4b0e121c3c092806d0cd5016600e8515008602340db805905820c9453a8295151d01663b98043036e007428d8059015606e44f140598012007428d807f057e006c1de8397008606dc2bc8515094202345488a8f14520e4c02c8a6505620fac1a183591ba6328c09989da80b3158c47784ad057e006c02c8c4713b6229409c8970811b12842848579059901fe0a389fe80870074021800908c60afc00d85a7037e02940fc80c900fe03b40464043803a010c0048d930ee614e40dc82bf00360ef41cb83070b1a14746e18903155a016409880ea80b30e543808c471df217443e180a88087118c24282bf00360e7c637867701c61b8402c815f189e010a00ec5a7003a002415187730b4e007400480a10545028e1928abb1506246c4f483ab044d0286051801d036e028405ac2bf00360ac41a180b50ac60c9455d8159194502d61a182b1057e006c1cb858d0b5a219443388a91d7a2aec51b8e4f09021b3c45189e8814306dc05081b9064902860db84ad057e06e42c685ad10ce1f1408a8dc72082016c05a905f0296) (ReplayFast.packedGroup 6 0x1b1404a8a8e80d71dcc54083a91a62204c3e2806b002a00ac0d68ab3064a279c04480219cbe047c6578a8e801301ec2b180090ee6075436c808303d608040d6809b13fe008420989f2810701ec7ea88ab100222bc45286d903aa00241c7873d057e1dcc5138a7d010606b420989f506d2298c09b817f055a3544127880c81071dcc04181ad13e9020e1178a3c80f700240d6877315020d041c18009140605fc2c683ab0b3a036c0d38813102e03540a4880f002a01ac52580a500f614d40158ab30b3e104c53882ad0fc608ec350808c80f7067c556877315020d041c180c304be2acc28a8a8f0b3e20241a980e480d71dcc0498a8080131dcc192806b0142276403d89e70106278c36c834100121c4c0fe89d6814301ac13983250ee6113405080090df202bc00a809d0db23f541a08335115622b41ab88010f2a1e64168873703461292057c06b0ee6028400486f9089a2a0401580ef156605741e0814914e20c548398eca813b34f453d81d514fa16dc53a406b8ee601ac4ec89d3022a279a035c0a10ee6113401580af016a1cf40be8fd5114a22bc3cd809d00d6289a04ec09d062502d669e8773016a0cd41d4813f0836291205aca7b083629f2057c77304c502863b98f5080d728f40358a628107020c4ec409b93da07c4513408993ce0214556407b83aa279a03bc7c509a901ae11e830c8083032c34083a31db500ae00a848b000a00ac0dc8779064a01044ea8a5f038600142c3807700290106015877303aa00ac3bc8abb005606e43bc832502ca0ee40d98a028057001400a848b0b0e00ac528807b14c20224064876b035a297c4f883890136035404b80e7014a1a8415e8107052e0d94035845d00820a4204dc5630a3635da04bc0dd14ad0226015800500f6298452880150916161c4ea8565070e1dac52f807788ba39ac03b8a5880f700140158a5100f601f418b8a5e80fb0a8400a407b800a00ac52883ad13aa15940b2403581f627d2015c07b0ed6053426d802b00f61dac04b813f03aa1a8400a808901920e0c2c38a030a3600d41a080db075601f412f80d5060e065c15e4097805601ec3b581d501270e0c50181a101b5022604181d5010f280c1d58128810727340f889e680f7169c3be80150542169c0df802b805603bc03d876b0d42079c0ae8321029207d403e8283029901f60ea8a7080f700542d3807b0cee1df203dc015005603bc05283c5035a01f44ec8a830a36159482f8a6300f629d203ec0ef002a02941e2826500aa0e9c5398a9100f7122c67e80c50bda01f203ac0ef078a122c07e82410196096c08782690d3e01d4149402b835a00ac3b5844d09b604fc0a6876b064a04aa01cc22114e900ae0d684db029601ec01c829f005501ee4ec8a830a361bfc2b28c2e80ab04a44f4403985020052015c039144d00864f7829f13e9005600a877300410056010801500aa00ac0198ab5037200cc0028a5b1566242407089e280ab001401580e9002a01ec015801501d20154026407b80aa2982026c1d5157500ae3bc8021800a008452880ed009a0532010c005002a00cc03d8a5b004200d45274021804200ac03d8005009a297c00a858d0d4200cc52d80e90756146c820825901aa405c0c5407b8706013407480150756030c01981f1156500ae00a8033010601340748015075600140158a550706030a015c015000a00ac03d80e68057005402680e9070600aa041ca4704fe041203dc0a114ad01363b5802180422a0c00a8033156a00145308383153a1584015c3ab018500860108015077229dc2b0816501d90086010800514aa00cc1328a96804300840028033009a00ac52d404d802a00cc1c1802b154212c44328557143222c405a8a6c805700541dc829a804300540108a9d149a02845534021802a00cc01084b3148d008600a80210c062902010c015016e0a6a00ac021000a27c401989ff00561de400a40218366005600a800513e200cc4ff8021140a1dac015c1d51405008600a800513e227d4019826513fd00560d685a7037e034c00280330262005452889d514aa296c0108a2300ca13a452f87c30ed622c40158a608043001407e81e514ae1a14530847b174500560778021002a1a840f3876b02ba0c84099814903ea0a0c51289d714ce019453840158042024c0778014807300e45184015802a050c0268265153901360a1847b04ca2a9a00ac01500660d4406985af10ce1f14057803909d2021c54e403984ca28da00ac03313ba278c4ef89e9009a12c4041868510ce275c80b80148043001401980fd03ca0d443428021089a00e453b88e901da27645418a79150211ec258842d07a2219c8358eff0f8a3af424e80968073034c026803900f611ec54e82f5153501ee55382f5154900e601983510b5e2e8c4328867153a2ad448d8abb154e3bfc3e28ebd085a0e040c7818d0e9e102c239809b0072048432e86630daa0ae2026c0d313d204f45d14021878a03bc12082931052060c115818701d6051c1f3804d0042077403d845b05760222098c131025904ce53b8a2713b20194540409394ee289c4ec809314f104c60998130827f291c0ea8a4a82631134069813102a604fa098c03306a2034c2d7813102a2181c53e415181a611340a8414d83aa2a02099c76b0266050c0a68a9d04ca29da099c76b0265054e0a1815183aa)) (q (ReplayFast.packedGroup 6 0x2ac4098a03099206cc538800d150100ce00d8088804b004400e8055071e158c00a8515003600ac4f189df004a1d3429586cf13c2128464b40258012006c4f4858b0032229445688af101e1e6c2d780a3007227344ec84c900e900763bc801d00660e0c00a803d00220da40d488130f8a00ac0128cf901ee29ac532805314d900ce00880151b0600cc03f403d809a010401e801d002a0064008801b0b4e00ac33b80930aca145444a815b01e60c42026c011003600642d380931b79010600880410a3600540198a7c8083006c00c85a7012605ea01ec011005600960128015003601ac4f140258036370a00ec0110056002455a80150012020c29c401180320074026803d0e7e162c020817d0aca0e342d6886510ce3af4012807700e60ecc1568e2d00221a1411d82dd013901de2c585650b5a219c75e881b00f900963bc802480e706cc4f940258082159401e801d20be298c1b480248083013401c801d009a00f4020858b00ee0ecc00d89e700e6276203bc58b00362bc457783ad00e7103412c4041802a0064020801b13ae00e44e889d9071603da01ec01d009a00f41c68565001229cc5028aa703661624541854708e1013600e804d00e601ec03983b90b1a006c00c89d7064a279c2d68e2d20820e3c43285570d0a035418589d90476101a039c58d02fe00641398565071a036404c85ad024e0484432886700e601da03dc04d003a005400c80410036275c4e8838b00f627641de876280f7006c5e889e30032005402089d1071616342ab808501be2782026c58d003a006c02680870aca16b44338ebd00f501362c68009007a15942d6886f14e61e6c00680ac803b026c00c8273003a162c026817d0aca0e342d6886510ce1f1426a8cf91cbe049c09080731d7a025c0d9809d9036280a04dc779012f0064139801d0b1601340be8565071a16b443288670f8a135467c8e5f024e0484039886f0f36025c01584c914fa056c01240979a8627d2039c8b11d721cfc1dc85bd19863e5c25c81c501ad00e600d8038809b00740268072812713240df408d80363d42026c01b009a278401589e3010b006c00a806b80a6276a026c01d0036157c026877913b100e60d989cc803b00f400e8039002a002455d802b00d500e601c803c803b00ac01e80190aca002455a84c9140a00742d6886f0f3616740564039803200e40048aaf156a03642648a0480fb2a04538833b004901ce2c580550ac601ca03ac01b081a06a2039c5ad09ee219a02ac01b13cd01361d68383003600640f480bf1c5a1be419c89cf0d0a0dd201cc009007100f600d8086807300e4557403380a629d200dc07d0372169c004877c803300ac0268a47006600f44e98a3f0032291402985b714950066026803d13a6006c0428018809b01340d9801a809b00f4026801b003201cc00a805505020d1c17a868d0c1d015600d8019009a00f403980150b1601d401580970aca01542d7809b03b6162c1c180930119026e23c822106b62a3a04bc38313be024e34680cc80eb006c00c804d007a01cc03a8565009a162c00d801900aa118405e83790a6101d601e804d076e27844ef855f0d1a370c7164073876e0afc53c89d90d1a0de400a85650ca238b445a84790a2a1f1472f84d5023e105c1fb405582fa0e0c1db886510ce21bc3e2879b1cbe01cc1e7404d8012015400a803d13d2002400d80191a7a2abc3a4804d00d7024c55a4055807a002400a8abb00d601d454183a900122a0c00d801900aa2ad4041c053152101d60048779157501ae004803d13d2006c00c8085155d00e601c8cf8807b06b400dc03d13de01ac01e801b002a01d40418a03012e273404d85b713ed026e01589fe812f00f4035801b00ea020c501856303720a544fa4083802a00ac4ff805313ed01d64f889fd00ea280c295835f114901d64fe89f100fa273467c835f0f8501ae035803d80ea00f404b85630b1a005404d89d30106290c0558c410056047c5238caf147d026e2b181b9052a28f204bc03d00ea039c2c68015149601f44e98565148602ac26a8677014e33f451f40838aca039c2c68a4519f202ac521403d807a01d603a8083012e050400d8a5711fa00ac0704097810601d40a085630036005400489df14ae06e41c7810d09be08243a7408380ea006c0158083002a00245308ab51a7a2abc049c5b71521020e03a801b001227a453081b903e22a0a03ac08300ea00ac0a0801500120b94046caa100a62a1a03ac0750106006c0a08a9f14ae044467c408380122aec00a80090ef2020c0ec861080eb023403a81ca811b01d4043c00913d101d600a82a100e9020e0048a8280c7018c4f8407b80122aec7ea8a6080eb0024172406b8012281201eca4d0013001400a802b00d6122c0048a5b0b3e104c013870f0e12014401e8a5280d70024073812d00d601d42c683a90012025c07140758ed6002452f406b8ee6002452840639a7a27f201cc7c500c500263b5806b0ac6002403a83a1002a0a4408f82d3002a1dcc01c407580d601d40048015071e1b647ea8113068222ac1ab880105a2074412d4075802a1dcc04e89d880d700243b98a8107060d040358a4b002a01d4501807b0b3a08fc11a885310260aac0e882ce80eb01d400a407b8012279c0358a4b04820f1c3b98a810706280c04380db02322acc06a8c4b0826) (q (ReplayFast.packedGroup 6 0x2a0c1d583e5066a3ae453083450049022e04080791506022c14f8a4c81172a9c2cb8aaf157601e454181ed114a22bc75c879b00b301e454183ab07e2066c0a4805881031ddc026405980f22a0c19c8341067e298450f805914e501e63bd804c80e719ec00a406f8d6600e2036c7cf1d7209bc408837080c3285c50c8a1f13d6287418489ce803f018400f4069853e018a00cc59f0031019e0bf824c80cb0e54054405f8ae203c2023c1850e1a1b24827843302d9010e31b8079061d01063bb8028807310a400840338d661152018c3c501de06d40198c6b02d2058c00a848b018200c430480388067002c019403b80521df2019c1b3036a00a401981e70ef900ce0d981b5005206b4046402d8af215c41ca87c51d7a03c40c784910aa2078200dc16b07820f5c21c8d608023004453a877b008500460218771152200443bb8042802300cc0168043151e06ec021801513b6006c544828107ea005c0f68a2914ca0ce400888a5115235ea016c043036a06ec01689da8067010c0da89f6805b00cc59e802d167500ce0198c2916e2004400b4033875a226c1328a53151e00cc508402d93ee0e241d683cb113622ec3cd802d079e06c401b402d875a226c45d879b116a3af43e288b113b612446818a110cb600b45294033802a22ec3cd88b107120f3c1f2833900ce28a2016c9db0ae20e241d683cf07ca063419c8a29023e1712015c36306c217f2012c6b51a3e1e2200bc389075a0f3c4088599034e204c3e28d8f0ae20cd402f401187960c1476183eb147e0504543400b89160052000c3d50001000e0dc8048800306f40dc80490ee606f402681b3037a00a4000807b1152229476c8044800306f402d8003072e0d0c0dc81bd0052000408f8011051e002c0158011051e083c01285048023000408f81bd005206e41a182b1072e000c1df802d041a0cac0198069002201044e881350d9e333400b8073056600f2019c02d0406000408f81bd005206e41a18397000600ae14680330d9e00aa019c203041a0ac41788477011500b600081bd03660d0c158839700060efc61f8033007600b473f8f0902ee0bc43b286ad0e2e08dc2ec81ee805b0efc61f850709fe1ab401680f9008e0a4c123816c80770ac41a181b300020094019c62d0e2a329c7d2400183660d0c1cb8003077e00cc000862d0c6a0a5c07c8627007500061cb82b100660d0c17986c718f600040de8029077e01bc036809b0176344a01dc2b10e2a18d461f8237023500ce1cb83431ed200041478505041a083c01d821f051a00960de802905620d0c6538397000600cc0008f6905e6026c01d828f06ce087c0e48c7f0516041c2478024806706f401482b10686329c0d981b9072e0efc034811f1f4a05b409d8ccd008e1b3c0328367005700cc09a802a80cb0cac28384ff028a00b62128092802306f401482b10686329c0dc839700060864282846f041e025c04d8049023e019404081350cb61b3c01686bb091e122c008409b85620efc0008f6905e631ec4ae803b0dc601ba04bc1bd00ff00a4022400186ee000417740738dae0102030c06101ba01ca01bc029067201fc01c801500ba01141a0805b012e0604058839d035a033c16081f900ee01ec035812f18e60a7c4528075038e00dc02640978072017419c834100b6012403f81bf002a00a4022806700ee0f94458809701330a7c03a4097812e079c264804d1136015204bc3a9075a01d40f3804c80cf032c059403785621a84101846f0016104c0338297006e31ea049c2370049023600a80450092015402e8053013e0e24765806b0113015c40940878ae20892002c005110900a60028028810b001443a4083800a2fa203fc005126901f6002883880f700145004077800a28ca03ac005149101ce0028bcc80d700145554063800a2f8a030c005166901760028a7e80b7001452e4055800a2ac2029c00514dd01360028ab8809300144f24045800a2ada021c005151901060028bc6807b00145e04039800a286a019c005171900ae0028ad2804b00145b94021800a30b200fc005180100760028aa280370ee42cc8101116a1f3c25c819b0df20bf200cc70f0d450056002805c80270d847d94011800a307a006c33f003d00266028005800a00240d980110b16006c01083950aca003446e89f10772004c0308049044e1c942054013801a27c4008858b0036159400c80150056295c0558009003a288c46e8021072a0ef42e48109088a16f466185af00b621946238012804300243bc800d14bd00260048021003202340778015091600ac0068a5114b60eb401884c9018a1824083810b004900260108019011a03bc00a848b005600340048bf717e200c426480c517da151c08383a7004b178c32d80448043002400c800d002a00ac04680210036294452d8387099203dc527402181de122c5fd8bf70cee00c40628045020d0076065832c8037003400d89d480230024530800d8022009400e80210066005428a83990af200642b28039094203c445a87cf1026010c4fb84c9036629940068a748073005428a839900562a2a019c01d002a0094008851500420e640048a9080430024012801d1a7a2abc2b28021052a29ea010c009004a007469e8aaf120600ac0d980e100c50076012801d002a00ac2b28ab3154a00cc01080091576162c2b280190f8a) (ReplayFast.packedGroup 5 0x1b4000807f00060024024805b003a322c0294009837200ea001c03b0006000401d807f072a009403b8019116a1f3c0098f97097216f40e083bd0d0a1be400480d5053208ec1b98249001e196c24888a50616014a007c07f0ae20e541cb800b0d76003c315810707aa029c706819500461f2c29e88af12d900662b887c51d7a0f7a009c599116a1f3c2de83190062007a000c001000b1dcc0024001800a01e4018807b000201c2002c05d0052011400a83cb00e6013402c80050032002c1e58073009a004c01b803100520324160827b0056009c125817306921c747258fa900ee115412a8e6903e6013c729402780e60134002800b002603242bc80270a96114a015c00b00260b0406486a100620524042824b0172065c14884dd005500161c4800b079601cc0268013006e00c400283cf1026005402b803d00910066039804d00d6006400a803d801601a401e40198b3e002c00c80270e120054064820a80d70f2c035407387961d6401d407180ea050400e406d806201ea035c1bf006306cc018803a80d319ec068845480c70e9c20c403d813201da012c2810029008608180ff0071004e01080130049008603f8031006e017403583db00f5004e03f8773006e01f40418031000a00f41c4801300e2119c010403d9b1e018a010cd8f0041004e018806d0ee60204024807d0106004c0028389006e0f3c4098ebd0e9a15a4034803c8027001401b8073018e1f9c1c4839d0b3e2bec135826d00260dcc12281250ed20f3c34e881300463af429e86cf05be2c8c2ae836a81071dcc02e407d8ee601743b98413006201ac03e80371b1d02063b9818900b101c636b89fc80db1dcc038805900da17ac3548eb5002901c6018808300f6017403581371b1d00c60148030806700cc01c406d8d6217aa02cc029037e00c602c806d00d600c403a81b3006e151402e406d80b200540d68049072a00c403a848b036600dc02e83a901120f3a02cc771008900963bd802480ab15ac556402580da014c02a801d0ee6013402c805300aa00c4012406d8ef2011400e806d072e0d0c15881b9000206cc024807500f612041f0406d80da1dcc006406d8ef2011402d801d00da0de4000807480db1b6445a8ebd0816000a02cc07500e206cc03d402597a201ea006c00d140a06d4026400d80f22a0c026801503320eac0068a37008206ec0658abb13d219ec19a8a6100da410c27e400d943e01e40068a4d053e2a0a006c08b00f22a0c1c28059156a164c012800d14e5016602680150912020455d851f011a27a41f2802d154e3ae4409859700b102360dd804c804b013401281bb13d100960408abb00f2)))) (q (q (ReplayFast.packedGroup 4 0x1aec324800f207633f400e80ff01ea031400d8001052e00d2010c0110d5a000c0108cfc8083065402a818e807f22c4746403b800600ce020800f13ea280c01d8005007e27f40f688ad0f3205c4008800b139a27fc4f58195012a029c0198106807f001400880150732273201dc023001900ce01280f901ea002c019801480030064000882909b2053c023402d804e023a00fc00d0076291a00ec63f0032191408e401b8842004200bc0170082008c0048005154227ec5528aa7007a277a00bc0110036005c250803f0026000c0118041002a27ec5528aa70b6e1e7427789df027220446a18a568037005c020801f003600544ef85b71549006e0058003003e007400b84a1007e008c020801b0696010c00a89df154a00b40254043986616945818c0300be07ea00bc009007e008c020800513f62a7c4ef8aa5154e0fd40f6801714d2229426f83391152290a01fc00f14f100f62b883950e7a164c0bf86ff0772021c1848e710ba222d445c87c5007e1f54032819a806b00d46bd8a06807705044ff403781f20a5a000c043000100c60bc80008057120c00040298b360002013c52500010096291800080471dc4000401f8362000200ec5b9000100662ba8000802716d4000400f837a0002004c1b5000100160dd8000800716fc000c005009a) (ReplayFast.packedGroup 3 0x275c45284df007200c44e980951e3622a2003c011004e0064005801d058d000e00086770046000432d80070032003c00480110016003400986b3000600cc00e801b003e0254048802b20ba154402884ef008e20446d485ba803f002c01c401d8006000400580ff00dd006e00180010d661aa4008800b003a00b401c8829006e006a00ec009000600cc008800d000a007462180d50246018200ec0010cb6003400e8009000600cc1d6873f0cf60e1c5548ab31462018c01783e504a229b400d8339077e019a00ec387008226743e1803f1565006e004803b001a005c0a0801f007a292a000c0090016008400180110046)) (q (ReplayFast.packedGroup 2 0x10bc08b85bd08da005a005c003001e00244fa40078cee0002002c003001e00144ec40038002196c00180230cee001c0028009001a27344f389e1075a16641e684cf1b1e275c45284df067222a44e94007800219dc00880230006196c00780050012002c0138033000e1b3c00689e70b320f343a586b3003a) (q (ReplayFast.packedGroup 1 0x3c00489f50002000c00780071502001453e8023007a0032000c0050006003c0038a81072a15c4000865b002200a40128491114a3ae40058023001a) (ReplayFast.packedGroup 0 0x150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34108 : (runProg 6 (evenMask 217) (s34108,get4 s34108 0) p34108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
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
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h36 h60 h64 h72 h76 h80 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s34108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,(R (R Z4932 u12 12) u76 76),Z962,Z962⟩,⟨Z1800,(R Z5682 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2549 113),Z6614,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3797,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1158 24),(R (R Z5010 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z6024,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨Z2780,Z7543,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z392 72),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1366,(R Z5166 u103 103),Z1366,Z1366⟩,⟨Z2229,Z6204,Z2229,Z2229⟩,(R u60 Z3006 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4390 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R (R Z5391 u20 20) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z6432,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z4952 u12 12) u76 76),Z1019,Z1019⟩,⟨(R Z1866 u98 98),(R (R Z5762 u36 36) u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2590 49),Z6658,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R (R Z5030 u12 12) u76 76) u103 103),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u109 Z2110 109),Z6068,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2822 120),Z7810,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z465,Z4124,Z465,Z465⟩,⟨Z1396,Z5215,Z1396,Z1396⟩,⟨Z2270,(R Z6256 u98 98),Z2270,Z2270⟩,Z3051⟩,⟨⟨(R u80 Z755 80),(R Z4556 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),(R Z5456 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6514,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z5935,Z1937,Z1937⟩,⟨(R u120 Z2661 120),Z6694,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4051 u12 12) u76 76),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1309,Z5059,Z1309,Z1309⟩,⟨Z2157,Z6108,Z2157,Z2157⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z508 u76 76),Z4228,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u60 Z1426 60),Z5283,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6360,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4627 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5489,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6544 u98 98),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1127,(R (R Z4990 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1982,(R Z5992 u98 98),Z1982,Z1982⟩,⟨Z2744,Z7207,Z2744,Z2744⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4072 u12 12) u76 76),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨Z2199,Z6152,Z2199,Z2199⟩,Z2979⟩,⟨⟨Z550,Z4316,Z550,Z550⟩,⟨(R u93 Z1484 93),(R Z5351 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6390,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z924,(R (R Z4914 u12 12) u76 76),Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5565 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6582,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,(R (R (R Z4938 u12 12) u20 20) u76 76),Z970,Z970⟩,⟨Z1815,(R Z5725 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6630,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3813,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1174,(R (R (R Z5014 u12 12) u36 36) u76 76),Z1174,Z1174⟩,⟨(R u120 Z2070 120),Z6036,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2802,Z7625,Z2802,Z2802⟩⟩,⟨⟨Z406,(R (R Z4097 u12 12) u76 76),Z406,Z406⟩,⟨Z1374,Z5181,Z1374,Z1374⟩,⟨Z2236,Z6216,Z2236,Z2236⟩,Z3037⟩,⟨⟨Z671,Z4436,Z671,Z671⟩,⟨(R u29 Z1504 29),(R Z5401 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),Z6440,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1029,(R (R (R Z4956 u12 12) u36 36) u76 76),Z1029,Z1029⟩,⟨(R Z1870 u98 98),(R Z5777 u36 36),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2604 113),Z6666,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z3875,Z255,Z255⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R Z5036 u12 12) u76 76),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2122 109),Z6076,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7846,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,⟨Z1404,Z5222,Z1404,Z1404⟩,⟨(R (R Z2291 u76 76) u124 124),Z6264,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u60 Z3060 60)⟩,⟨⟨Z767,(R Z4566 u36 36),Z767,Z767⟩,⟨(R u29 Z1555 29),(R Z5468 u36 36),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),Z6522,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z5960,Z1946,Z1946⟩,⟨(R u120 Z2673 120),Z6876,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u72 Z288 72),(R (R (R Z4057 u12 12) u20 20) u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1322,Z5072,Z1322,Z1322⟩,⟨Z2175,Z6120,Z2175,Z2175⟩,(R u113 Z2927 113)⟩,⟨⟨Z512,(R Z4258 u20 20),Z512,Z512⟩,⟨(R (R Z1462 u76 76) u124 124),Z5312,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2318 109),Z6368,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4688,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),Z5520,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),(R Z6552 u98 98),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z4994 u12 12) u76 76) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,Z6000,Z1987,Z1987⟩,⟨(R u120 Z2762 120),Z7309,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4077 u12 12) u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1351,Z5114,Z1351,Z1351⟩,⟨Z2207,Z6160,Z2207,Z2207⟩,Z2991⟩,⟨⟨Z556,(R Z4332 u36 36),Z556,Z556⟩,⟨(R u93 Z1488 93),(R Z5371 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6408,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩,⟨⟨Z928,(R (R Z4920 u12 12) u76 76),Z928,Z928⟩,⟨Z1730,Z5593,Z1730,Z1730⟩,⟨(R u113 Z2521 113),Z6590,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z981,(R (R (R (R Z4942 u12 12) u20 20) u36 36) u76 76),Z981,Z981⟩,⟨Z1851,Z5732,Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z6638,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3823,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1193,(R (R (R Z5020 u12 12) u36 36) u76 76),Z1193,Z1193⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6048,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R Z2809 u56 56),(R Z7745 u98 98),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4103 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1381,(R (R Z5198 u20 20) u36 36),Z1381,Z1381⟩,⟨Z2240,Z6224,Z2240,Z2240⟩,Z3043⟩,⟨⟨Z696,Z4508,Z696,Z696⟩,⟨(R u29 Z1508 29),(R Z5417 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),(R Z6496 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),(R (R Z4960 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5826 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6678,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3880,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,Z6084,Z2146,Z2146⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z492,Z4188,Z492,Z492⟩,⟨Z1409,Z5249,Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z6274,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u80 Z807 80),(R Z4591 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1565 29),Z5476,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6533 u98 98),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3718,Z88,Z88⟩,⟨(R u24 Z1098 24),(R (R Z4980 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1971 u98 98),Z5968,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2708 113),Z7045,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,(R (R Z4061 u12 12) u76 76),Z293,Z293⟩,⟨Z1329,(R Z5082 u20 20),Z1329,Z1329⟩,⟨(R Z2184 u98 98),Z6134,(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u60 Z2947 60)⟩,⟨⟨Z529,(R (R Z4274 u20 20) u36 36),Z529,Z529⟩,⟨(R u29 Z1468 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6372,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z883,(R (R Z4906 u12 12) u76 76),Z883,Z883⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5542 u36 36),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2498 49),(R Z6560 u98 98),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),(R (R Z5000 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,Z6008,Z1996,Z1996⟩,⟨(R u120 Z2771 120),Z7493,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4082 u12 12) u36 36) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,Z5136,Z1355,Z1355⟩,⟨Z2214,Z6180,Z2214,Z2214⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z560 u76 76),(R Z4340 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5376 u20 20) u36 36),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6416,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z933,(R (R Z4924 u12 12) u76 76),Z933,Z933⟩,⟨(R Z1736 u36 36),Z5607,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2525 49),Z6601,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R (R (R Z4946 u12 12) u20 20) u76 76),Z986,Z986⟩,⟨Z1861,Z5742,Z1861,Z1861⟩,⟨(R u49 Z2586 49),Z6646,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z194,Z3837,Z194,Z194⟩,⟨(R Z1198 u88 88),(R (R Z5024 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2090 45),Z6060,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2815 120),Z7789,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4116 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z5211,Z1391,Z1391⟩,⟨(R u60 Z2245 60),Z6240,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R Z3047 u124 124)⟩,⟨⟨Z724,(R Z4524 u103 103),Z724,Z724⟩,⟨(R u93 Z1528 93),Z5430,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6504,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),(R (R Z4966 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1930,Z5856,Z1930,Z1930⟩,⟨Z2626,Z6683,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z276 72),Z3885,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1293 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6092,Z2152,Z2152⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z504,Z4212,Z504,Z504⟩,⟨Z1413,(R (R Z5269 u36 36) u103 103),Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z6284,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4616,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1569 29),(R Z5482 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6540 u98 98),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1109 24),(R (R Z4984 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z1975 u98 98),Z5980,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2731,Z7138,Z2731,Z2731⟩⟩,⟨⟨Z317,(R (R Z4067 u12 12) u76 76),Z317,Z317⟩,⟨Z1337,Z5093,Z1337,Z1337⟩,⟨(R Z2188 u98 98),Z6144,(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z534 u12 12),(R Z4288 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1475 29),(R Z5338 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩,⟨⟨Z920,(R (R Z4910 u12 12) u76 76),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6570,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1152 24),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2030,Z6016,Z2030,Z2030⟩,⟨(R u120 Z2775 120),Z7539,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4087 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1359,(R Z5148 u36 36),Z1359,Z1359⟩,⟨Z2222,(R Z6194 u98 98),Z2222,Z2222⟩,Z2999⟩,⟨⟨Z564,(R Z4382 u36 36),Z564,Z564⟩,⟨(R u93 Z1496 93),(R Z5383 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6424,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R Z957 u20 20),(R (R Z4928 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1787 u36 36),Z5646,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2529 49),Z6606,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,(R (R Z4935 u12 12) u76 76),Z967,Z967⟩,⟨(R Z1812 u103 103),(R Z5686 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),Z6616,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3799,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1161,(R (R Z5011 u12 12) u76 76),Z1161,Z1161⟩,⟨Z2067,Z6030,Z2067,Z2067⟩,⟨Z2785,Z7544,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4093 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1368,(R Z5171 u103 103),Z1368,Z1368⟩,⟨Z2231,Z6210,Z2231,Z2231⟩,(R u60 Z3009 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4392 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z6434,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4953 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1867 u98 98),(R (R Z5767 u36 36) u103 103),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2591 49),Z6660,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R (R Z5031 u12 12) u76 76) u103 103),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2115 109),Z6070,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z7825,Z2831,Z2831⟩⟩,⟨⟨Z466,(R Z4128 u20 20),Z466,Z466⟩,⟨Z1400,Z5216,Z1400,Z1400⟩,⟨Z2273,Z6258,Z2273,Z2273⟩,(R u60 Z3054 60)⟩,⟨⟨(R u80 Z757 80),(R (R Z4558 u36 36) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),Z5462,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),Z6516,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z5954,Z1940,Z1940⟩,⟨Z2664,Z6696,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4052 u12 12) u76 76),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1310,Z5064,Z1310,Z1310⟩,⟨Z2158,Z6114,Z2158,Z2158⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z509 u76 76),Z4248,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1440,Z5284,Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R Z6362 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4628 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5493,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),(R Z6546 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1138,(R (R Z4991 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1983,Z5994,Z1983,Z1983⟩,⟨Z2751,Z7257,Z2751,Z2751⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4073 u12 12) u76 76),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1348,Z5102,Z1348,Z1348⟩,⟨Z2203,Z6154,Z2203,Z2203⟩,Z2982⟩,⟨⟨Z551,Z4328,Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z5353 u20 20) u36 36),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6392,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3237⟩,⟨⟨Z925,(R (R Z4915 u12 12) u76 76),Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5567,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6584,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R (R (R Z4939 u12 12) u20 20) u76 76),Z971,Z971⟩,⟨(R Z1817 u103 103),(R Z5726 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z6632,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3816,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1186,(R (R (R Z5015 u12 12) u36 36) u76 76),Z1186,Z1186⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6038,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z2804,Z7705,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4099 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z5186,Z1376,Z1376⟩,⟨Z2237,Z6218,Z2237,Z2237⟩,Z3038⟩,⟨⟨Z689,Z4472,Z689,Z689⟩,⟨(R u29 Z1505 29),(R Z5403 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z6442,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,(R (R Z4957 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1871,(R Z5817 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z3876,Z256,Z256⟩,⟨Z1254,(R (R Z5037 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2133,Z6078,Z2133,Z2133⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z480 u12 12),Z4148,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨(R (R Z2292 u76 76) u124 124),Z6268,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u60 Z3061 60)⟩,⟨⟨Z776,(R Z4584 u36 36),Z776,Z776⟩,⟨(R u29 Z1556 29),(R Z5471 u36 36),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),Z6524,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,(R (R Z4977 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1948,Z5962,Z1948,Z1948⟩,⟨(R Z2678 u124 124),Z6921,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1323,(R Z5075 u20 20),Z1323,Z1323⟩,⟨Z2178,Z6128,Z2178,Z2178⟩,(R u113 Z2933 113)⟩,⟨⟨Z524,(R Z4261 u20 20),Z524,Z524⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5313 u20 20),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z6369,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4692,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z5522 u36 36),Z1606,Z1606⟩,⟨(R u49 Z2494 49),(R Z6554 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),(R (R Z4995 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1990,Z6002,Z1990,Z1990⟩,⟨(R u120 Z2763 120),Z7312,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4079 u12 12) u76 76),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1352,(R Z5119 u103 103),Z1352,Z1352⟩,⟨Z2209,Z6162,Z2209,Z2209⟩,Z2992⟩,⟨⟨Z557,Z4334,Z557,Z557⟩,⟨(R u93 Z1489 93),(R (R Z5373 u20 20) u36 36),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R Z6410 u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z930,(R (R (R Z4921 u12 12) u20 20) u76 76),Z930,Z930⟩,⟨(R Z1733 u36 36),Z5596,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2522,Z6592,Z2522,Z2522⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,(R (R (R Z4943 u12 12) u20 20) u76 76),Z983,Z983⟩,⟨Z1852,Z5736,Z1852,Z1852⟩,⟨(R u49 Z2577 49),Z6640,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z183,Z3825,Z183,Z183⟩,⟨(R Z1195 u88 88),(R (R (R Z5021 u12 12) u76 76) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨(R Z2810 u56 56),(R Z7761 u98 98),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4104 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1382,(R Z5199 u20 20),Z1382,Z1382⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,Z3044⟩,⟨⟨(R u80 Z708 80),Z4512,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1509 29),(R Z5421 u36 36),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6498,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),(R (R Z4961 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5837 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z6680,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3881,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2147,Z6086,Z2147,Z2147⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z495,Z4194,Z495,Z495⟩,⟨Z1410,(R Z5250 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z6276,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4592 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1566 29),Z5479,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6534 u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1099 24),(R (R (R Z4981 u12 12) u36 36) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1972 u98 98),Z5974,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2713 113),Z7082,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,(R (R Z4063 u12 12) u76 76),Z298,Z298⟩,⟨Z1330,(R Z5083 u20 20),Z1330,Z1330⟩,⟨Z2185,Z6136,Z2185,Z2185⟩,Z2952⟩,⟨⟨Z530,(R (R Z4276 u20 20) u36 36),Z530,Z530⟩,⟨(R u29 Z1471 29),(R (R Z5330 u20 20) u36 36),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z6376,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z906 u20 20),(R (R Z4907 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5543 u36 36) u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2505 49),(R Z6562 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R (R Z5001 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1998,Z6010,Z1998,Z1998⟩,⟨(R u120 Z2772 120),Z7514,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4083 u12 12) u36 36) u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1356,Z5137,Z1356,Z1356⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z561 u76 76),Z4352,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5377 u20 20) u36 36),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6418,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z934,(R (R Z4925 u12 12) u76 76),Z934,Z934⟩,⟨Z1765,(R Z5608 u36 36),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6602,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,(R (R (R Z4947 u12 12) u20 20) u76 76),Z988,Z988⟩,⟨Z1862,(R (R Z5753 u36 36) u103 103),Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z6648,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R (R Z5027 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2095 45),(R Z6062 u98 98),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2817 120),Z7797,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4117 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R Z5212 u36 36),Z1392,Z1392⟩,⟨(R u60 Z2248 60),Z6244,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z747 u16 16),Z4532,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6508,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R (R Z4967 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1931,Z5875,Z1931,Z1931⟩,⟨Z2628,Z6684,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z277 72),Z3886,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1299 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2154,Z6094,Z2154,Z2154⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z505,(R Z4214 u36 36),Z505,Z505⟩,⟨Z1414,(R Z5271 u36 36),Z1414,Z1414⟩,⟨(R u45 Z2305 45),Z6288,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4620,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1580 93),(R Z5483 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 Z2478 128),(R Z6541 u98 98),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1111 24),(R (R Z4985 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1976 u98 98),Z5986,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2734,Z7145,Z2734,Z2734⟩⟩,⟨⟨Z318,(R (R Z4068 u12 12) u76 76),Z318,Z318⟩,⟨Z1341,(R Z5094 u103 103),Z1341,Z1341⟩,⟨Z2189,Z6146,Z2189,Z2189⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z536 u12 12),(R Z4308 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1476 29),(R (R Z5342 u20 20) u36 36),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z6384,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z921,(R (R (R Z4911 u12 12) u36 36) u76 76),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5557,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6572,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨(R u24 Z1154 24),(R (R Z5005 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2032,Z6018,Z2032,Z2032⟩,⟨(R u120 Z2776 120),Z7540,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4088 u12 12) u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1360,(R Z5150 u36 36),Z1360,Z1360⟩,⟨Z2223,(R Z6196 u98 98),Z2223,Z2223⟩,(R u60 Z3000 60)⟩,⟨⟨Z618,(R Z4384 u36 36),Z618,Z618⟩,⟨(R u93 Z1497 93),(R Z5384 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z6426,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1788 u36 36),Z5652,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2530 49),Z6608,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z968,(R (R Z4936 u12 12) u76 76),Z968,Z968⟩,⟨(R Z1813 u103 103),Z5693,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),Z6620,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3800,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1164,(R (R (R Z5012 u12 12) u36 36) u76 76),Z1164,Z1164⟩,⟨(R u120 Z2068 120),Z6032,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2787,Z7559,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4095 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1369,Z5176,Z1369,Z1369⟩,⟨Z2232,Z6212,Z2232,Z2232⟩,Z3015⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4416,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5395 u20 20) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2381,Z6436,Z2381,Z2381⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1024,(R (R Z4954 u12 12) u76 76),Z1024,Z1024⟩,⟨(R Z1868 u98 98),(R Z5772 u36 36),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2602 113),Z6662,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R (R Z5034 u12 12) u76 76) u103 103),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u109 Z2116 109),Z6072,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2839 u103 103),Z7835,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z469,Z4132,Z469,Z469⟩,⟨Z1401,Z5220,Z1401,Z1401⟩,⟨Z2279,Z6260,Z2279,Z2279⟩,(R u60 Z3055 60)⟩,⟨⟨(R u80 Z759 80),(R (R Z4560 u36 36) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1536 93),(R Z5464 u36 36),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2433 u103 103),Z6518,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z5956,Z1943,Z1943⟩,⟨(R u120 Z2666 120),Z6704,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4055 u12 12) u76 76),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1311,(R Z5065 u103 103),Z1311,Z1311⟩,⟨Z2159,Z6116,Z2159,Z2159⟩,Z2916⟩,⟨⟨Z510,(R Z4254 u20 20),Z510,Z510⟩,⟨Z1441,(R Z5290 u103 103),Z1441,Z1441⟩,⟨(R u109 Z2316 109),(R Z6364 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4643 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5497,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),(R Z6548 u98 98),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,(R (R (R Z4992 u12 12) u36 36) u76 76),Z1140,Z1140⟩,⟨Z1984,Z5996,Z1984,Z1984⟩,⟨Z2754,Z7268,Z2754,Z2754⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4075 u12 12) u76 76),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1349,(R Z5107 u103 103),Z1349,Z1349⟩,⟨Z2204,Z6156,Z2204,Z2204⟩,Z2989⟩,⟨⟨Z554,(R Z4330 u36 36),Z554,Z554⟩,⟨(R u93 Z1486 93),(R Z5357 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6394,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3242 128)⟩,⟨⟨Z926,(R (R Z4916 u12 12) u76 76),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6586,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z979,(R (R (R Z4940 u12 12) u20 20) u76 76),Z979,Z979⟩,⟨Z1849,(R Z5730 u103 103),Z1849,Z1849⟩,⟨(R Z2574 u98 98),Z6634,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u72 Z174 72),Z3818,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1187,(R (R (R Z5016 u12 12) u36 36) u76 76),Z1187,Z1187⟩,⟨(R u120 Z2073 120),Z6040,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2807,Z7725,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4100 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1377,Z5192,Z1377,Z1377⟩,⟨Z2238,Z6220,Z2238,Z2238⟩,Z3041⟩,⟨⟨(R Z694 u16 16),(R Z4483 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5410 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6444,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1031,Z1031⟩,⟨(R u45 Z1873 45),(R Z5818 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),Z6674,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3878,Z265,Z265⟩,⟨(R u29 Z1255 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R Z483 u12 12),(R Z4152 u36 36),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,Z5233,Z1407,Z1407⟩,⟨(R (R Z2293 u76 76) u124 124),Z6270,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4586 u36 36),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1557 29),(R Z5472 u36 36),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6526,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z4978 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1960,Z5964,Z1960,Z1960⟩,⟨Z2681,Z6951,Z2681,Z2681⟩⟩,⟨⟨Z290,(R (R (R Z4059 u12 12) u20 20) u76 76),Z290,Z290⟩,⟨Z1327,(R (R Z5078 u20 20) u36 36),Z1327,Z1327⟩,⟨Z2181,(R Z6130 u98 98),Z2181,Z2181⟩,Z2942⟩,⟨⟨Z525,(R Z4263 u20 20),Z525,Z525⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5317 u20 20) u36 36),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),Z6370,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4904 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 Z1611 24),Z5527,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2495 49),(R Z6556 u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),(R (R Z4996 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1993,Z6004,Z1993,Z1993⟩,⟨(R u120 Z2764 120),Z7370,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4080 u12 12) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1353,Z5125,Z1353,Z1353⟩,⟨Z2210,Z6164,Z2210,Z2210⟩,(R Z2993 u124 124)⟩,⟨⟨Z558,Z4336,Z558,Z558⟩,⟨(R u93 Z1490 93),(R (R (R Z5374 u20 20) u36 36) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6412 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3293 128)⟩,⟨⟨Z931,(R (R Z4922 u12 12) u76 76),Z931,Z931⟩,⟨(R Z1734 u36 36),Z5597,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2523 49),Z6594,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),Z984,Z984⟩,⟨Z1853,Z5737,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6642,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3830,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1196 u88 88),(R (R Z5022 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z6052,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2811 u56 56),Z7769,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4113 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z5200 u20 20) u103 103),Z1383,Z1383⟩,⟨Z2242,Z6228,Z2242,Z2242⟩,Z3045⟩,⟨⟨Z715,Z4520,Z715,Z715⟩,⟨(R u29 Z1510 29),Z5422,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2396 45),Z6500,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),(R (R Z4964 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1920 u103 103),Z5841,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),Z6681,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3882,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z6088,Z2150,Z2150⟩,(R u120 Z2878 120)⟩,⟨⟨Z502,Z4196,Z502,Z502⟩,⟨Z1411,Z5253,Z1411,Z1411⟩,⟨(R u45 Z2300 45),Z6278,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4595,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1567 29),Z5480,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6536 u98 98),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1107 24),(R (R Z4982 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1973 u98 98),Z5976,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2719 113),Z7087,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R (R Z4064 u12 12) u76 76),Z300,Z300⟩,⟨Z1333,(R Z5086 u20 20),Z1333,Z1333⟩,⟨(R Z2186 u98 98),Z6138,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z2953⟩,⟨⟨Z531,(R Z4280 u20 20),Z531,Z531⟩,⟨(R u29 Z1472 29),(R Z5331 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z6378,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z907 u20 20),(R (R Z4908 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5544 u36 36),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2506 113),(R Z6564 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z5002 u12 12) u36 36) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1999,Z6012,Z1999,Z1999⟩,⟨(R u120 Z2773 120),(R Z7523 u98 98),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z4084 u12 12) u36 36) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1357,Z5142,Z1357,Z1357⟩,⟨Z2219,Z6184,Z2219,Z2219⟩,Z2997⟩,⟨⟨(R Z562 u76 76),Z4368,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5380 u20 20) u36 36),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6420,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3300 128)⟩,⟨⟨Z936,(R (R Z4926 u12 12) u76 76),Z936,Z936⟩,⟨Z1782,(R Z5631 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z6603,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1017,(R (R (R Z4950 u12 12) u20 20) u76 76),Z1017,Z1017⟩,⟨Z1864,(R Z5754 u36 36),Z1864,Z1864⟩,⟨(R u49 Z2588 49),Z6654,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1200,(R (R Z5028 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u45 Z2096 45),(R Z6064 u98 98),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2818 120),Z7799,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z455,(R (R Z4119 u12 12) u76 76),Z455,Z455⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨(R u60 Z2254 60),Z6252,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z748 u16 16),(R Z4553 u36 36),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z5445,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z6510,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1934,Z5879,Z1934,Z1934⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6690,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z281,(R (R Z3898 u12 12) u76 76),Z281,Z281⟩,⟨Z1304,(R Z5057 u20 20),Z1304,Z1304⟩,⟨Z2155,Z6096,Z2155,Z2155⟩,Z2893⟩,⟨⟨(R Z506 u76 76),Z4220,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 Z1417 60),(R Z5275 u36 36),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4623 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1581 93),(R Z5486 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2479 80),(R Z6542 u98 98),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R (R Z4986 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1978,Z5988,Z1978,Z1978⟩,⟨Z2742,Z7154,Z2742,Z2742⟩⟩,⟨⟨Z320,(R (R Z4069 u12 12) u76 76),Z320,Z320⟩,⟨Z1342,Z5095,Z1342,Z1342⟩,⟨Z2197,Z6148,Z2197,Z2197⟩,Z2965⟩,⟨⟨(R Z537 u12 12),Z4313,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1477 29),(R Z5343 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6386,Z2329,Z2329⟩,(R Z3233 u64 64)⟩,⟨⟨Z922,(R (R Z4912 u12 12) u76 76),Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5558,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6578,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u24 Z1155 24),(R (R Z5006 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z6020,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨Z2777,Z7541,Z2777,Z2777⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1363,Z5158,Z1363,Z1363⟩,⟨Z2224,Z6198,Z2224,Z2224⟩,(R u60 Z3004 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4386,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5388 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z6428,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z959 u20 20),(R (R Z4930 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1789 u36 36),Z5658,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2531 49),Z6610,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R (R Z4937 u12 12) u20 20) u76 76),Z969,Z969⟩,⟨(R Z1814 u103 103),Z5701,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),Z6624,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3811,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1167,(R (R (R (R Z5013 u12 12) u36 36) u76 76) u103 103),Z1167,Z1167⟩,⟨(R u72 Z2069 72),Z6034,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2801,(R Z7589 u98 98),Z2801,Z2801⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4096 u12 12) u76 76),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1370,Z5177,Z1370,Z1370⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,Z3018⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4435,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5396 u20 20) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z6438,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z4955 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1869,(R Z5773 u36 36),Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R (R Z5035 u12 12) u76 76) u103 103),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2121 109),Z6074,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2867 120),Z7844,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z476,Z4134,Z476,Z476⟩,⟨Z1402,Z5221,Z1402,Z1402⟩,⟨(R Z2290 u76 76),Z6262,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u80 Z760 80),(R Z4562 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1554 29),(R Z5466 u36 36),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6520,Z2435,Z2435⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z5958,Z1945,Z1945⟩,⟨(R u120 Z2667 120),Z6798,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4056 u12 12) u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1321,Z5071,Z1321,Z1321⟩,⟨Z2162,Z6118,Z2162,Z2162⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z511 u76 76),(R Z4256 u20 20),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1444,Z5302,Z1444,Z1444⟩,⟨(R u109 Z2317 109),Z6366,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4648 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z5501,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),(R Z6550 u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),(R (R Z4993 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1985,Z5998,Z1985,Z1985⟩,⟨(R Z2757 u56 56),Z7285,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4076 u12 12) u76 76),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1350,Z5113,Z1350,Z1350⟩,⟨Z2205,Z6158,Z2205,Z2205⟩,Z2990⟩,⟨⟨Z555,(R Z4331 u36 36),Z555,Z555⟩,⟨(R u93 Z1487 93),(R Z5358 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6396,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3245 128)⟩,⟨⟨Z927,(R (R Z4919 u12 12) u76 76),Z927,Z927⟩,⟨Z1729,Z5591,Z1729,Z1729⟩,⟨(R u113 Z2518 113),Z6588,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,(R (R (R Z4941 u12 12) u20 20) u76 76),Z980,Z980⟩,⟨Z1850,(R Z5731 u103 103),Z1850,Z1850⟩,⟨Z2575,Z6636,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z179 72),Z3820,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1192,(R (R (R Z5019 u12 12) u36 36) u76 76),Z1192,Z1192⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6046,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R Z2808 u56 56),(R Z7733 u98 98),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4101 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1380,(R Z5197 u20 20),Z1380,Z1380⟩,⟨Z2239,Z6222,Z2239,Z2239⟩,Z3042⟩,⟨⟨(R Z695 u16 16),Z4492,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5411 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),(R Z6494 u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3327⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z1035,(R (R Z4959 u12 12) u76 76),Z1035,Z1035⟩,⟨(R u45 Z1886 45),(R Z5823 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z1278,(R (R Z5041 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,(R u120 Z2872 120)⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,⟨Z1408,Z5246,Z1408,Z1408⟩,⟨(R (R Z2294 u76 76) u124 124),Z6272,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u80 Z806 80),(R Z4590 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1564 29),(R Z5473 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6528,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1096 24),(R (R Z4979 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1966,Z5966,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z7029,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z291,(R (R (R Z4060 u12 12) u20 20) u76 76),Z291,Z291⟩,⟨Z1328,(R Z5079 u20 20),Z1328,Z1328⟩,⟨(R Z2183 u98 98),(R Z6132 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z2946⟩,⟨⟨Z528,(R (R Z4273 u20 20) u36 36),Z528,Z528⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5318 u20 20),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z6371,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4905 u12 12) u20 20) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5541,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R Z6558 u98 98),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,(R (R Z4997 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1995,Z6006,Z1995,Z1995⟩,⟨Z2768,Z7390,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z334 72),(R (R (R Z4081 u12 12) u36 36) u76 76),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1354,Z5127,Z1354,Z1354⟩,⟨Z2212,Z6178,Z2212,Z2212⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z559 u76 76),(R Z4338 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5375 u20 20) u36 36),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6414,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3294 128)⟩,⟨⟨Z932,(R (R Z4923 u12 12) u76 76),Z932,Z932⟩,⟨(R Z1735 u36 36),Z5603,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2524 49),Z6596,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,(R (R (R Z4945 u12 12) u20 20) u76 76),Z985,Z985⟩,⟨Z1854,Z5741,Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6644,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3835,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1197 u88 88),(R (R Z5023 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2089 45),Z6058,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2812 u56 56),Z7778,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4115 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5207 u20 20),Z1388,Z1388⟩,⟨Z2243,Z6238,Z2243,Z2243⟩,(R Z3046 u124 124)⟩,⟨⟨Z722,(R Z4523 u103 103),Z722,Z722⟩,⟨(R u93 Z1527 93),(R Z5423 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2397 45),Z6502,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),(R (R Z4965 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1924,Z5846,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6682,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3883,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1292 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z6090,Z2151,Z2151⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z503,Z4204,Z503,Z503⟩,⟨Z1412,Z5261,Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z6280,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u80 Z813 80),Z4596,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1568 29),(R Z5481 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2474 80),(R Z6538 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1974,Z5978,Z1974,Z1974⟩,⟨(R u113 Z2726 113),Z7099,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z315,(R (R Z4065 u12 12) u76 76),Z315,Z315⟩,⟨Z1335,(R Z5087 u20 20),Z1335,Z1335⟩,⟨(R Z2187 u98 98),Z6140,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z533 u12 12),(R (R Z4284 u20 20) u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z5332 u20 20) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6380,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3209⟩,⟨⟨Z908,(R (R Z4909 u12 12) u76 76),Z908,Z908⟩,⟨Z1659,(R Z5545 u36 36),Z1659,Z1659⟩,⟨(R u113 Z2507 113),Z6569,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1151 24),(R (R Z5003 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2001,Z6014,Z2001,Z2001⟩,⟨(R u120 Z2774 120),Z7531,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4085 u12 12) u76 76),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1358,Z5146,Z1358,Z1358⟩,⟨Z2220,Z6192,Z2220,Z2220⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z563 u76 76),Z4380,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5381 u20 20) u36 36),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6422,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z953,(R (R (R Z4927 u12 12) u36 36) u76 76),Z953,Z953⟩,⟨Z1783,Z5642,Z1783,Z1783⟩,⟨(R u49 Z2528 49),Z6604,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R (R Z4951 u12 12) u20 20) u76 76),Z1018,Z1018⟩,⟨(R Z1865 u98 98),(R Z5756 u36 36),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2107,Z6066,Z2107,Z2107⟩,⟨(R u120 Z2820 120),Z7801,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z459,(R (R Z4120 u12 12) u76 76),Z459,Z459⟩,⟨Z1395,(R Z5214 u103 103),Z1395,Z1395⟩,⟨Z2269,(R Z6254 u98 98),Z2269,Z2269⟩,(R Z3050 u124 124)⟩,⟨⟨Z750,(R Z4554 u36 36),Z750,Z750⟩,⟨(R u93 Z1533 93),Z5453,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z6512,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R (R (R Z4969 u12 12) u36 36) u76 76),Z1065,Z1065⟩,⟨Z1936,Z5931,Z1936,Z1936⟩,⟨(R u120 Z2660 120),Z6692,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z282,(R Z3910 u20 20),Z282,Z282⟩,⟨Z1307,Z5058,Z1307,Z1307⟩,⟨Z2156,Z6106,Z2156,Z2156⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z507 u76 76),(R Z4224 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u60 Z1420 60),Z5278,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),Z6352,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4624 u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5487 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6543 u98 98),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1120,(R (R Z4989 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1980,(R Z5990 u98 98),Z1980,Z1980⟩,⟨Z2743,Z7165,Z2743,Z2743⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4071 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1344,Z5097,Z1344,Z1344⟩,⟨Z2198,Z6150,Z2198,Z2198⟩,Z2978⟩,⟨⟨Z538,Z4314,Z538,Z538⟩,⟨(R u29 Z1483 29),(R Z5350 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6388,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z923,(R (R (R Z4913 u12 12) u76 76) u103 103),Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6580,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3795,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1157 24),(R (R Z5007 u12 12) u76 76),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),Z6022,(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨Z2778,Z7542,Z2778,Z2778⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1364,(R Z5165 u103 103),Z1364,Z1364⟩,⟨Z2225,Z6200,Z2225,Z2225⟩,(R u60 Z3005 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4388,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5389 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z6430,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3317⟩,⟨⟨(R Z960 u20 20),(R (R Z4931 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1799,(R (R Z5664 u36 36) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z6612,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34108 ok34108)
